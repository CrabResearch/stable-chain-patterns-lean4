import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stable consecutive patterns and chain clusters, §§1–4

Adapted from the accompanying StableChain proofs by Alex Chengyu Li.
Positions, letters and pattern values are zero-based. Start sets use physical
natural-number offsets. Formal series have coefficients in ℚ[t] or ℚ[u].

The final theorem `sc_a1_main` collects the manuscript statements. The intermediate
results retain the names used by the proofs about mixed clusters and finite tests.
-/

namespace Proofs.StableChainPatterns.SC_A1

/-! ## Words, occurrences and stability -/

section

/-- A host word of a fixed physical length on the ordered alphabet `[d]`. -/
abbrev Word (n d : ℕ) := Fin n → Fin d

/-- Distinct-letter consecutive pattern, with paper values shifted from
`1..m` to `0..m-1` without changing their strict order. -/
abbrev Pattern (m : ℕ) := Equiv.Perm (Fin m)

/-- Equation (1): every pair of positions in the contiguous window has the
same strict-order comparison as the pattern. The `h` witness makes every
indexed word position physical, with no out-of-range default value. -/
def OccurrenceAt {m n d : ℕ} (σ : Pattern m) (w : Word n d) (i : ℕ) : Prop :=
  ∃ h : i + m ≤ n,
    ∀ a b : Fin m,
      (w ⟨i + a.val, by omega⟩ < w ⟨i + b.val, by omega⟩) ↔ σ a < σ b

/-- All possible physical starts, empty when `n<m`. Keeping the bound
inside the filter avoids the truncated-subtraction `n-m+1=1` bug. -/
def availableStarts (n m : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun i => i + m ≤ n

/-- Every admissible start is a genuine bounded contiguous window. -/
theorem mem_availableStarts_iff {n m i : ℕ} :
    i ∈ availableStarts n m ↔ i + m ≤ n := by
  constructor
  · intro hi
    exact (Finset.mem_filter.mp hi).2
  · intro hi
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · exact hi

/-- The actual set of all occurrences, not just the number of occurrences. -/
noncomputable def occurrenceStarts {m n d : ℕ} (σ : Pattern m) (w : Word n d) : Finset ℕ := by
  classical
  exact (availableStarts n m).filter fun i => OccurrenceAt σ w i

/-- The occurrence finset preserves *all* starts; the available-start
filter adds no hidden restriction beyond `OccurrenceAt`'s own bound. -/
theorem mem_occurrenceStarts_iff {m n d i : ℕ}
    (σ : Pattern m) (w : Word n d) :
    i ∈ occurrenceStarts σ w ↔ OccurrenceAt σ w i := by
  classical
  constructor
  · intro hi
    exact (Finset.mem_filter.mp hi).2
  · intro hi
    apply Finset.mem_filter.mpr
    exact ⟨mem_availableStarts_iff.mpr hi.choose, hi⟩

/-- An occurrence's window has distinct letter values, while the rest of
the host word is allowed to repeat. -/
theorem occurrenceAt_window_distinct {m n d i : ℕ}
    (σ : Pattern m) (w : Word n d) (ho : OccurrenceAt σ w i)
    (a b : Fin m) (hab : a ≠ b) :
    ∀ h : i + m ≤ n,
      (w ⟨i + a.val, by omega⟩) ≠ w ⟨i + b.val, by omega⟩ := by
  intro h
  rcases ho with ⟨h', hcmp⟩
  have hp : σ a ≠ σ b := fun heq => hab (σ.injective heq)
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact ne_of_lt ((hcmp a b).mpr hlt)
  · exact (ne_of_lt ((hcmp b a).mpr hgt)).symm

/-- Every occurrence is counted separately by its physical start. -/
noncomputable def occurrenceCount {m n d : ℕ} (σ : Pattern m) (w : Word n d) : ℕ :=
  (occurrenceStarts σ w).card

/-- The exact content vector: multiplicity of each ordered alphabet letter. -/
def content {n d : ℕ} (w : Word n d) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin n => w i = j).card

/-- The finite set of words with prescribed nonnegative integer content. -/
def wordsWithContent (n d : ℕ) (k : Fin d → ℕ) : Finset (Word n d) :=
  Finset.univ.filter fun w => ∀ j, content w j = k j

/-- The manuscript's stability statement is equality of counts for every
alphabet, content, occurrence total, and permutation of content coordinates.
`n` is quantified explicitly and must equal the sum of content for a
nonempty counted class; inconsistent contents contribute zero on both sides. -/
def IsStable {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ (d n s : ℕ), 1 ≤ d →
    ∀ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)),
      ((wordsWithContent n d k).filter
        fun w => occurrenceCount σ w = s).card =
      ((wordsWithContent n d (fun j => k (π.symm j))).filter
        fun w => occurrenceCount σ w = s).card

/-- Physical available starts vanish when the word is shorter than the
pattern; this is the paper's explicit `n<m` boundary. -/
theorem availableStarts_eq_empty_of_short {n m : ℕ} (h : n < m) :
    availableStarts n m = ∅ := by
  ext i
  constructor
  · intro hi
    have hb := (Finset.mem_filter.mp hi).2
    have : False := by omega
    exact this.elim
  · intro hi
    simp at hi

/-- Consequently no occurrence can be recorded on a shorter word. -/
theorem occurrenceStarts_eq_empty_of_short {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) (h : n < m) :
    occurrenceStarts σ w = ∅ := by
  simp [occurrenceStarts, availableStarts_eq_empty_of_short h]

end

/-! ## Clusters and order constraints -/

section

/-- Word with selected physical starts, all actual occurrences. -/
structure MarkedWord (m n d : ℕ) where
  pattern : Pattern m
  word : Word n d
  selected : Finset ℕ
  selected_occurs : selected ⊆ occurrenceStarts pattern word

/-- Exactly all selected subsets of the *actual* occurrence finset. -/
noncomputable def markedSelections {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) : Finset (Finset ℕ) :=
  (occurrenceStarts σ w).powerset

theorem mem_markedSelections_iff {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) (S : Finset ℕ) :
    S ∈ markedSelections σ w ↔ S ⊆ occurrenceStarts σ w := by
  classical
  exact Finset.mem_powerset

/-- The paper's exact finite marking substitution at a fixed word:
each physical occurrence is selected or not, even when windows overlap. -/
theorem marking_binomial {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) (t : ℕ) :
    (1 + t) ^ occurrenceCount σ w =
      ∑ S ∈ markedSelections σ w, t ^ S.card := by
  classical
  let A := occurrenceStarts σ w
  have h := Finset.prod_add (fun _ : ℕ => t) (fun _ => (1 : ℕ)) A
  rw [add_comm 1 t]
  simpa [A, occurrenceCount, markedSelections, Finset.prod_const] using h

def InWindow (m i p : ℕ) : Prop := i ≤ p ∧ p < i + m
def SelectedCover (m : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ i ∈ S, InWindow m i p
def WindowsOverlap (m i j : ℕ) : Prop :=
  ∃ p, InWindow m i p ∧ InWindow m j p

/-- Increasing starts overlap exactly when the strict gap is below m. -/
theorem windowsOverlap_iff_gap {m i j : ℕ} (hij : i ≤ j) :
    WindowsOverlap m i j ↔ j < i + m := by
  constructor
  · rintro ⟨p, ⟨hip, hpi⟩, ⟨hjp, hpj⟩⟩
    omega
  · intro hj
    exact ⟨j, ⟨hij, hj⟩, ⟨le_refl j, by omega⟩⟩

/-- The intersection of consecutive increasing equal-length windows is
literally the old suffix and the new prefix, with physical endpoints. -/
theorem shared_window_iff_suffix_prefix {m i j p : ℕ} (hij : i ≤ j) :
    (InWindow m i p ∧ InWindow m j p) ↔ j ≤ p ∧ p < i + m := by
  constructor
  · rintro ⟨⟨_, hpi⟩, ⟨hjp, _⟩⟩
    exact ⟨hjp, hpi⟩
  · rintro ⟨hjp, hpi⟩
    exact ⟨⟨by omega, hpi⟩, ⟨hjp, by omega⟩⟩

theorem marked_selected_is_occurrence {m n d i : ℕ}
    (M : MarkedWord m n d) (hi : i ∈ M.selected) :
    OccurrenceAt M.pattern M.word i := by
  exact (mem_occurrenceStarts_iff M.pattern M.word).mp (M.selected_occurs hi)

theorem marked_selected_bound {m n d i : ℕ}
    (M : MarkedWord m n d) (hi : i ∈ M.selected) : i + m ≤ n :=
  (marked_selected_is_occurrence M hi).choose

theorem selectedCover_bound {m n d p : ℕ}
    (M : MarkedWord m n d) (hp : SelectedCover m M.selected p) : p < n := by
  rcases hp with ⟨i, hi, _, hpi⟩
  have hb := marked_selected_bound M hi
  omega

/-- Necessary compatibility of two overlapping selected chains. This
retains their literal physical positions, rather than replacing a window
by an abstract overlap type: every pair of shared positions gets the
same strict comparison from both copies of the pattern. -/
theorem marked_shared_order_agrees {m n d i j : ℕ}
    (M : MarkedWord m n d) (hi : i ∈ M.selected) (hj : j ∈ M.selected)
    (a b c e : Fin m)
    (hac : i + a.val = j + c.val) (hbe : i + b.val = j + e.val) :
    (M.pattern a < M.pattern b ↔ M.pattern c < M.pattern e) := by
  rcases marked_selected_is_occurrence M hi with ⟨hbi, hcmpi⟩
  rcases marked_selected_is_occurrence M hj with ⟨hbj, hcmpj⟩
  have hea : (⟨i + a.val, by omega⟩ : Fin n) = ⟨j + c.val, by omega⟩ :=
    Fin.ext hac
  have heb : (⟨i + b.val, by omega⟩ : Fin n) = ⟨j + e.val, by omega⟩ :=
    Fin.ext hbe
  calc
    M.pattern a < M.pattern b ↔
        M.word ⟨i + a.val, by omega⟩ < M.word ⟨i + b.val, by omega⟩ :=
      (hcmpi a b).symm
    _ ↔ M.word ⟨j + c.val, by omega⟩ < M.word ⟨j + e.val, by omega⟩ := by
      rw [hea, heb]
    _ ↔ M.pattern c < M.pattern e := hcmpj c e

/-- Actual selected start set, not a poset-isomorphism class. The
consecutive-start condition is the equation in the paper shifted to zero. -/
def ClusterStarts (m N : ℕ) (S : Finset ℕ) : Prop :=
  m ≤ N ∧ 0 ∈ S ∧ N - m ∈ S ∧
    (∀ i ∈ S, i + m ≤ N) ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j →
      (∀ k ∈ S, ¬ (i < k ∧ k < j)) → j < i + m

/-- At cluster length exactly m the only possible physical mark is 0.
This is the start-set part of the manuscript's one-mark coefficient C1. -/
theorem clusterStarts_at_pattern_length_iff {m : ℕ} {S : Finset ℕ} :
    ClusterStarts m m S ↔ S = {0} := by
  constructor
  · intro hS
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hb := hS.2.2.2.1 i hi
      have : i = 0 := by omega
      simp [this]
    · intro hi
      have hi0 : i = 0 := by simpa using hi
      subst i
      exact hS.2.1
  · intro hS
    subst S
    refine ⟨le_refl m, by simp, by simp, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by simpa using hi
      omega
    · intro i hi j hj hij _
      have : i = 0 := by simpa using hi
      have : j = 0 := by simpa using hj
      omega

theorem cluster_consecutive_overlap {m N i j : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i < j) (hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j)) :
    WindowsOverlap m i j := by
  exact (windowsOverlap_iff_gap (Nat.le_of_lt hij)).mpr
    (hS.2.2.2.2 i hi j hj hij hadj)

/-- The paper's start invariant really covers every position of its
cluster interval. This is not a mere cover-component convention: a gap
between successive chosen starts would violate their strict overlap. -/
theorem clusterStarts_covers_positions {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (p : ℕ) (hpN : p < N) :
    SelectedCover m S p := by
  classical
  let T := S.filter fun x => x ≤ p
  have hT : T.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ?_⟩
    exact ⟨hS.2.1, Nat.zero_le p⟩
  let i := T.max' hT
  have hiT : i ∈ T := T.max'_mem hT
  have hiS : i ∈ S := (Finset.mem_filter.mp hiT).1
  have hip : i ≤ p := (Finset.mem_filter.mp hiT).2
  by_contra hcover
  have hpi : i + m ≤ p := by
    have hnot : ¬p < i + m := by
      intro hlt
      exact hcover ⟨i, hiS, hip, hlt⟩
    omega
  have hlast : p < N - m := by
    by_contra hlast
    have ht : N - m ≤ p := by omega
    have hN : N - m + m = N := by omega
    exact hcover ⟨N - m, hS.2.2.1, ht, by omega⟩
  have hit : i < N - m := by omega
  let U := S.filter fun x => i < x
  have hU : U.Nonempty := by
    refine ⟨N - m, Finset.mem_filter.mpr ?_⟩
    exact ⟨hS.2.2.1, hit⟩
  let j := U.min' hU
  have hjU : j ∈ U := U.min'_mem hU
  have hjS : j ∈ S := (Finset.mem_filter.mp hjU).1
  have hij : i < j := (Finset.mem_filter.mp hjU).2
  have hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
    intro k hk ⟨hik, hkj⟩
    have hkU : k ∈ U := Finset.mem_filter.mpr ⟨hk, hik⟩
    have hjk : j ≤ k := U.min'_le k hkU
    omega
  have hgap : j < i + m := hS.2.2.2.2 i hiS j hjS hij hadj
  have hjp : j ≤ p := by omega
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hjS, hjp⟩
  have hji : j ≤ i := T.le_max' j hjT
  omega

/-- Actual selected-window overlap link, restricted to the chosen starts.
Touching windows with gap exactly m are NOT linked. -/
def SelectedOverlapLink (m : ℕ) (S : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ S ∧ j ∈ S ∧ WindowsOverlap m i j

/-- Connectedness is graph reachability on the actual marked start set. -/
def SelectedStartConnected (m : ℕ) (S : Finset ℕ) (i j : ℕ) : Prop :=
  Relation.ReflTransGen (SelectedOverlapLink m S) i j

theorem selectedOverlapLink_symm {m i j : ℕ} {S : Finset ℕ}
    (hij : SelectedOverlapLink m S i j) : SelectedOverlapLink m S j i := by
  rcases hij with ⟨hi, hj, p, hpi, hpj⟩
  exact ⟨hj, hi, p, hpj, hpi⟩

theorem selectedStartConnected_symm {m i j : ℕ} {S : Finset ℕ}
    (hij : SelectedStartConnected m S i j) :
    SelectedStartConnected m S j i := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hlast ih => exact ih.head (selectedOverlapLink_symm hlast)

/-- The manuscript's strict successive-overlap invariant makes every
selected physical start reachable from its first start, without removing
any start or identifying overlapping occurrences. -/
theorem clusterStarts_connected_from_first {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (j : ℕ) (hj : j ∈ S) :
    SelectedStartConnected m S 0 j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj0 : j = 0
    · subst j
      exact Relation.ReflTransGen.refl
    · have h0j : 0 < j := by omega
      let T := S.filter fun i => i < j
      have hT : T.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ?_⟩
        exact ⟨hS.2.1, h0j⟩
      let i := T.max' hT
      have hiT : i ∈ T := T.max'_mem hT
      have hiS : i ∈ S := (Finset.mem_filter.mp hiT).1
      have hij : i < j := (Finset.mem_filter.mp hiT).2
      have hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
        intro k hk ⟨hik, hkj⟩
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, hkj⟩
        have hki : k ≤ i := T.le_max' k hkT
        omega
      have hlink : SelectedOverlapLink m S i j :=
        ⟨hiS, hj, cluster_consecutive_overlap hS hiS hj hij hadj⟩
      exact Relation.ReflTransGen.tail (ih i hij hiS) hlink

/-- Any two selected starts of a cluster lie in the same true overlap
component. The proof traverses marked physical starts, not interval union
components (which would incorrectly merge merely touching windows). -/
theorem clusterStarts_pairwise_connected {m N i j : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (hi : i ∈ S) (hj : j ∈ S) :
    SelectedStartConnected m S i j := by
  exact Relation.ReflTransGen.trans
    (selectedStartConnected_symm (clusterStarts_connected_from_first hS i hi))
    (clusterStarts_connected_from_first hS j hj)

/-- An overlap path cannot cross a gap of size at least m between
consecutive chosen starts. The cut is by marked starts, not by interval
union: lo is on the left and hi is on the right of the alleged gap. -/
theorem connected_starts_consecutive_gap_generic
    {m i j lo hi : ℕ} {S : Finset ℕ}
    (hlo : lo ≤ i) (hhi : j ≤ hi)
    (hconnected : SelectedStartConnected m S lo hi)
    (hij : i < j)
    (hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j)) : j < i + m := by
  by_contra hgap
  have hgap' : i + m ≤ j := by omega
  have hcut : ∀ {x y : ℕ}, SelectedOverlapLink m S x y → x ≤ i → y ≤ i := by
    intro x y hlink hxi
    by_contra hyi
    have hiy : i < y := by omega
    have hyS : y ∈ S := hlink.2.1
    have hjy : j ≤ y := by
      by_contra hjy
      have hyj : y < j := by omega
      exact hadj y hyS ⟨hiy, hyj⟩
    have hxy : x ≤ y := by omega
    have hover : y < x + m :=
      (windowsOverlap_iff_gap hxy).mp hlink.2.2
    omega
  have hpath : ∀ {x y : ℕ}, SelectedStartConnected m S x y → x ≤ i → y ≤ i := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | tail _ hlink ih =>
      intro hxi
      exact hcut hlink (ih hxi)
  have ht_le : hi ≤ i := hpath hconnected hlo
  omega

/-- Specialized to a physically bounded cluster with first/final starts. -/
theorem connected_starts_consecutive_gap {m N i j : ℕ} {S : Finset ℕ}
    (hN : m ≤ N)
    (hbounded : ∀ x ∈ S, x + m ≤ N)
    (hconnected : SelectedStartConnected m S 0 (N - m))
    (hj : j ∈ S) (hij : i < j)
    (hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j)) : j < i + m := by
  have hjend : j ≤ N - m := by
    have hb := hbounded j hj
    omega
  exact connected_starts_consecutive_gap_generic (Nat.zero_le i)
    hjend hconnected hij hadj

/-- Exact paper cluster-start predicate is equivalent to reachability
between the first and final chosen occurrences, when its true endpoints
and physical window bounds are retained. -/
theorem clusterStarts_iff_connected_endpoints {m N : ℕ} {S : Finset ℕ}
    (hN : m ≤ N) (hfirst : 0 ∈ S) (hlast : N - m ∈ S)
    (hbounded : ∀ i ∈ S, i + m ≤ N) :
    ClusterStarts m N S ↔ SelectedStartConnected m S 0 (N - m) := by
  constructor
  · intro hS
    exact clusterStarts_connected_from_first hS (N - m) hlast
  · intro hconnected
    refine ⟨hN, hfirst, hlast, hbounded, ?_⟩
    intro i hi j hj hij hadj
    exact connected_starts_consecutive_gap hN hbounded
      hconnected hj hij hadj

/-- The unique overlap component containing one physical selected start. -/
noncomputable def startComponent (m : ℕ) (S : Finset ℕ)
    (i : ℕ) : Finset ℕ := by
  classical
  exact S.filter fun j => SelectedStartConnected m S i j

theorem mem_startComponent_iff {m i j : ℕ} {S : Finset ℕ} :
    j ∈ startComponent m S i ↔
      j ∈ S ∧ SelectedStartConnected m S i j := by
  classical
  exact Finset.mem_filter

theorem mem_own_startComponent {m i : ℕ} {S : Finset ℕ}
    (hi : i ∈ S) : i ∈ startComponent m S i := by
  exact mem_startComponent_iff.mpr ⟨hi, Relation.ReflTransGen.refl⟩

/-- Two physical starts index the same component exactly when they are
connected. This keeps component identity canonical, not by poset isomorphism. -/
theorem startComponent_eq_iff_connected {m i j : ℕ} {S : Finset ℕ}
    (hj : j ∈ S) :
    startComponent m S i = startComponent m S j ↔
      SelectedStartConnected m S i j := by
  constructor
  · intro heq
    have hjj := mem_own_startComponent (m := m) hj
    have hji : j ∈ startComponent m S i := heq ▸ hjj
    exact (mem_startComponent_iff.mp hji).2
  · intro hconn
    ext k
    constructor
    · intro hk
      rcases mem_startComponent_iff.mp hk with ⟨hkS, hik⟩
      exact mem_startComponent_iff.mpr ⟨hkS,
        Relation.ReflTransGen.trans (selectedStartConnected_symm hconn) hik⟩
    · intro hk
      rcases mem_startComponent_iff.mp hk with ⟨hkS, hjk⟩
      exact mem_startComponent_iff.mpr ⟨hkS,
        Relation.ReflTransGen.trans hconn hjk⟩

/-- One entry for every distinct overlap component; duplicate indexes
have the same finset and are counted once as *components*, while all
physical occurrence starts inside each component remain distinct. -/
noncomputable def selectedComponents (m : ℕ) (S : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact S.image (startComponent m S)

theorem mem_selectedComponents_iff {m : ℕ} {S C : Finset ℕ} :
    C ∈ selectedComponents m S ↔
      ∃ i ∈ S, C = startComponent m S i := by
  classical
  simp [selectedComponents, Finset.mem_image, eq_comm]

/-- Every selected physical start belongs to one actual component. -/
theorem selectedComponents_cover {m j : ℕ} {S : Finset ℕ}
    (hj : j ∈ S) :
    ∃ C ∈ selectedComponents m S, j ∈ C := by
  exact ⟨startComponent m S j,
    mem_selectedComponents_iff.mpr ⟨j, hj, rfl⟩,
    mem_own_startComponent hj⟩

/-- Distinct overlap components cannot share a selected start. -/
theorem distinct_components_no_common {m : ℕ} {S C D : Finset ℕ}
    (hC : C ∈ selectedComponents m S)
    (hD : D ∈ selectedComponents m S) (hne : C ≠ D) :
    ∀ j, j ∈ C → j ∈ D → False := by
  rcases mem_selectedComponents_iff.mp hC with ⟨i, hi, rfl⟩
  rcases mem_selectedComponents_iff.mp hD with ⟨k, hk, rfl⟩
  intro j hji hjk
  have hij := (mem_startComponent_iff.mp hji).2
  have hkj := (mem_startComponent_iff.mp hjk).2
  have hik : SelectedStartConnected m S i k :=
    Relation.ReflTransGen.trans hij (selectedStartConnected_symm hkj)
  exact hne ((startComponent_eq_iff_connected hk).mpr hik)

/-- The overlap components cover exactly the chosen physical starts,
including every overlapping occurrence start with its own identity. -/
theorem selectedComponents_union_eq (m : ℕ) (S : Finset ℕ) :
    (selectedComponents m S).biUnion id = S := by
  classical
  ext j
  constructor
  · intro hj
    rcases Finset.mem_biUnion.mp hj with ⟨C, hC, hjC⟩
    rcases mem_selectedComponents_iff.mp hC with ⟨i, hi, rfl⟩
    exact (mem_startComponent_iff.mp hjC).1
  · intro hj
    rcases selectedComponents_cover (m := m) hj with ⟨C, hC, hjC⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC, hjC⟩

/-- An overlap edge cannot leave its component. -/
theorem startComponent_closed_under_link {m i j k : ℕ} {S : Finset ℕ}
    (hj : j ∈ startComponent m S i)
    (hjk : SelectedOverlapLink m S j k) :
    k ∈ startComponent m S i := by
  rcases mem_startComponent_iff.mp hj with ⟨_, hij⟩
  exact mem_startComponent_iff.mpr
    ⟨hjk.2.1, Relation.ReflTransGen.tail hij hjk⟩

/-- A path beginning in a component stays inside it, and its every edge
can be regarded as an edge of that *component's own* selected start set. -/
theorem startComponent_path_restrict {m i a b : ℕ} {S : Finset ℕ}
    (ha : a ∈ startComponent m S i)
    (hab : SelectedStartConnected m S a b) :
    b ∈ startComponent m S i ∧
      SelectedStartConnected m (startComponent m S i) a b := by
  induction hab with
  | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
  | tail _ hlink ih =>
    rcases ih with ⟨hc, hpath⟩
    have hb := startComponent_closed_under_link hc hlink
    exact ⟨hb, Relation.ReflTransGen.tail hpath
      ⟨hc, hb, hlink.2.2⟩⟩

/-- A component is genuinely connected using only its own starts; a
global path cannot sneak through a start from another component. -/
theorem startComponent_pairwise_connected {m i a b : ℕ} {S : Finset ℕ}
    (ha : a ∈ startComponent m S i)
    (hb : b ∈ startComponent m S i) :
    SelectedStartConnected m (startComponent m S i) a b := by
  have hia := (mem_startComponent_iff.mp ha).2
  have hib := (mem_startComponent_iff.mp hb).2
  have hab : SelectedStartConnected m S a b :=
    Relation.ReflTransGen.trans (selectedStartConnected_symm hia) hib
  exact (startComponent_path_restrict ha hab).2

theorem selectedComponent_nonempty {m : ℕ} {S C : Finset ℕ}
    (hC : C ∈ selectedComponents m S) : C.Nonempty := by
  rcases mem_selectedComponents_iff.mp hC with ⟨i, hi, rfl⟩
  exact ⟨i, mem_own_startComponent hi⟩

/-- Consecutive physical starts within *any* selected component strictly
overlap. Its min-to-max path uses no starts from another component. -/
theorem component_consecutive_overlap_gap {m i j : ℕ}
    {S C : Finset ℕ} (hC : C ∈ selectedComponents m S)
    (hi : i ∈ C) (hj : j ∈ C) (hij : i < j)
    (hadj : ∀ k ∈ C, ¬ (i < k ∧ k < j)) : j < i + m := by
  have hne : C.Nonempty := selectedComponent_nonempty hC
  have hmin : C.min' hne ≤ i := C.min'_le i hi
  have hmax : j ≤ C.max' hne := C.le_max' j hj
  have hconn : SelectedStartConnected m C (C.min' hne) (C.max' hne) := by
    rcases mem_selectedComponents_iff.mp hC with ⟨r, hr, hCr⟩
    subst C
    exact startComponent_pairwise_connected
      (Finset.min'_mem _ _) (Finset.max'_mem _ _)
  exact connected_starts_consecutive_gap_generic hmin hmax
    hconn hij hadj

/-- The covered positions of a connected selected component are exactly
the physical interval from its first start through its final window end.
This fails for mere touching-window union components, hence the strict gap. -/
theorem selectedComponent_cover_iff_interval {m p : ℕ}
    {S C : Finset ℕ} (hC : C ∈ selectedComponents m S) :
    SelectedCover m C p ↔
      C.min' (selectedComponent_nonempty hC) ≤ p ∧
      p < C.max' (selectedComponent_nonempty hC) + m := by
  classical
  let hne := selectedComponent_nonempty hC
  constructor
  · rintro ⟨i, hi, hip, hpi⟩
    have hmin : C.min' hne ≤ i := C.min'_le i hi
    have hmax : i ≤ C.max' hne := C.le_max' i hi
    exact ⟨by omega, by omega⟩
  · rintro ⟨hminp, hpmax⟩
    let T := C.filter fun x => x ≤ p
    have hT : T.Nonempty := by
      refine ⟨C.min' hne, Finset.mem_filter.mpr ?_⟩
      exact ⟨C.min'_mem hne, hminp⟩
    let i := T.max' hT
    have hiT : i ∈ T := T.max'_mem hT
    have hiC : i ∈ C := (Finset.mem_filter.mp hiT).1
    have hip : i ≤ p := (Finset.mem_filter.mp hiT).2
    by_contra hcover
    have hpi : i + m ≤ p := by
      have hnot : ¬p < i + m := by
        intro hlt
        exact hcover ⟨i, hiC, hip, hlt⟩
      omega
    have hpfirst : p < C.max' hne := by
      by_contra hfirst
      have hmaxp : C.max' hne ≤ p := by omega
      exact hcover ⟨C.max' hne, C.max'_mem hne, hmaxp, hpmax⟩
    have hilast : i < C.max' hne := by omega
    let U := C.filter fun x => i < x
    have hU : U.Nonempty := by
      refine ⟨C.max' hne, Finset.mem_filter.mpr ?_⟩
      exact ⟨C.max'_mem hne, hilast⟩
    let j := U.min' hU
    have hjU : j ∈ U := U.min'_mem hU
    have hjC : j ∈ C := (Finset.mem_filter.mp hjU).1
    have hij : i < j := (Finset.mem_filter.mp hjU).2
    have hadj : ∀ k ∈ C, ¬ (i < k ∧ k < j) := by
      intro k hk ⟨hik, hkj⟩
      have hkU : k ∈ U := Finset.mem_filter.mpr ⟨hk, hik⟩
      have hjk : j ≤ k := U.min'_le k hkU
      omega
    have hgap : j < i + m :=
      component_consecutive_overlap_gap hC hiC hjC hij hadj
    have hjp : j ≤ p := by omega
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hjC, hjp⟩
    have hji : j ≤ i := T.le_max' j hjT
    omega

/-- Selected windows in distinct components cannot overlap.
Unselected occurrences may still cross the boundary. -/
theorem distinct_components_no_overlap_link {m i j : ℕ}
    {S C D : Finset ℕ}
    (hC : C ∈ selectedComponents m S)
    (hD : D ∈ selectedComponents m S) (hne : C ≠ D)
    (hi : i ∈ C) (hj : j ∈ D) :
    ¬ SelectedOverlapLink m S i j := by
  intro hlink
  rcases mem_selectedComponents_iff.mp hC with ⟨k, hk, hCk⟩
  have hiK : i ∈ startComponent m S k := hCk ▸ hi
  have hjK : j ∈ startComponent m S k :=
    startComponent_closed_under_link hiK hlink
  have hjC : j ∈ C := hCk.symm ▸ hjK
  exact distinct_components_no_common hC hD hne j hjC hj

/-- A physical position is covered by a selected mark exactly when some
canonical connected component covers it. -/
theorem selectedCover_iff_componentCover {m p : ℕ} {S : Finset ℕ} :
    SelectedCover m S p ↔
      ∃ C ∈ selectedComponents m S, SelectedCover m C p := by
  constructor
  · rintro ⟨i, hi, hip, hpi⟩
    refine ⟨startComponent m S i,
      mem_selectedComponents_iff.mpr ⟨i, hi, rfl⟩, ?_⟩
    exact ⟨i, mem_own_startComponent hi, hip, hpi⟩
  · rintro ⟨C, hC, i, hiC, hip, hpi⟩
    rcases mem_selectedComponents_iff.mp hC with ⟨j, hj, rfl⟩
    exact ⟨i, (mem_startComponent_iff.mp hiC).1, hip, hpi⟩

/-- Two distinct connected selected components have disjoint *covered
physical positions*. Adjacent components may touch at an endpoint, but
the endpoint belongs only to the component starting there. -/
theorem distinct_components_no_shared_cover {m p : ℕ} {S C D : Finset ℕ}
    (hC : C ∈ selectedComponents m S)
    (hD : D ∈ selectedComponents m S) (hne : C ≠ D) :
    ¬ (SelectedCover m C p ∧ SelectedCover m D p) := by
  rintro ⟨⟨i, hiC, hip, hpi⟩, ⟨j, hjD, hjp, hpj⟩⟩
  have hiS : i ∈ S := by
    rcases mem_selectedComponents_iff.mp hC with ⟨r, hr, hCr⟩
    subst C
    exact (mem_startComponent_iff.mp hiC).1
  have hjS : j ∈ S := by
    rcases mem_selectedComponents_iff.mp hD with ⟨r, hr, hDr⟩
    subst D
    exact (mem_startComponent_iff.mp hjD).1
  have hlink : SelectedOverlapLink m S i j :=
    ⟨hiS, hjS, p, ⟨hip, hpi⟩, ⟨hjp, hpj⟩⟩
  exact distinct_components_no_overlap_link hC hD hne hiC hjD hlink

/-- Actual host positions outside all selected windows are the paper's
uncovered singleton positions. Their letters may repeat freely. -/
noncomputable def uncoveredPositions (n m : ℕ) (S : Finset ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun p => ¬ SelectedCover m S p.val

theorem mem_uncoveredPositions_iff {n m : ℕ} {S : Finset ℕ} {p : Fin n} :
    p ∈ uncoveredPositions n m S ↔ ¬ SelectedCover m S p.val := by
  classical
  simp [uncoveredPositions]

/-- Every actual physical host position is either an uncovered singleton
or covered by one and only one selected component; no condition is imposed
on unselected occurrences across these cases. -/
theorem position_singleton_or_unique_component {n m : ℕ}
    (S : Finset ℕ) (p : Fin n) :
    p ∈ uncoveredPositions n m S ∨
      ∃ C ∈ selectedComponents m S,
        SelectedCover m C p.val ∧
        (∀ D ∈ selectedComponents m S,
          SelectedCover m D p.val → D = C) := by
  classical
  by_cases hp : SelectedCover m S p.val
  · right
    rcases selectedCover_iff_componentCover.mp hp with ⟨C, hC, hpC⟩
    refine ⟨C, hC, hpC, ?_⟩
    intro D hD hpD
    by_contra hne
    exact distinct_components_no_shared_cover hD hC hne ⟨hpD, hpC⟩
  · left
    exact mem_uncoveredPositions_iff.mpr hp

theorem selectedCover_empty (m p : ℕ) :
    ¬ SelectedCover m (∅ : Finset ℕ) p := by
  simp [SelectedCover]

/-- No extra constraint on any crossing unselected occurrence. -/
theorem actual_start_selected_or_unselected {m n d i : ℕ}
    (M : MarkedWord m n d) (hi : OccurrenceAt M.pattern M.word i) :
    i ∈ M.selected ∨ (i ∈ occurrenceStarts M.pattern M.word ∧ i ∉ M.selected) := by
  classical
  by_cases hs : i ∈ M.selected
  · exact Or.inl hs
  · exact Or.inr ⟨(mem_occurrenceStarts_iff M.pattern M.word).mpr hi, hs⟩

end

/-! ### Posets -/

section

/-- Strict relations imposed by the selected windows, at real positions. -/
def WindowChainLess {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (p q : Fin n) : Prop :=
  ∃ i ∈ S, ∃ a b : Fin m,
    p.val = i + a.val ∧ q.val = i + b.val ∧ σ a < σ b

/-- The strict relation generated by the selected windows. Acyclicity is the
compatibility condition used in `IsChainPattern`. -/
def WindowPosetLess {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (p q : Fin n) : Prop :=
  Relation.TransGen (WindowChainLess σ S) p q

/-- Actual strict labels of every transitive selected-window comparison. -/
def IsStrictWindowLabeling {m n d : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (w : Word n d) : Prop :=
  ∀ p q : Fin n, WindowPosetLess σ S p q → w p < w q

/-- Every selected occurrence produces each of its strict chain relations. -/
theorem selected_occurrences_strict_on_generators {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hocc : ∀ i ∈ S, OccurrenceAt σ w i) :
    ∀ p q : Fin n, WindowChainLess σ S p q → w p < w q := by
  intro p q hpq
  rcases hpq with ⟨i, hi, a, b, hpa, hqb, hab⟩
  rcases hocc i hi with ⟨hb, hcmp⟩
  have hp : p = ⟨i + a.val, by omega⟩ := Fin.ext hpa
  have hq : q = ⟨i + b.val, by omega⟩ := Fin.ext hqb
  have hpw := congrArg w hp
  have hqw := congrArg w hq
  calc
    w p = w ⟨i + a.val, by omega⟩ := hpw
    _ < w ⟨i + b.val, by omega⟩ := (hcmp a b).mpr hab
    _ = w q := hqw.symm

/-- The actual selected occurrence constraints imply strict labeling of
their full transitive closure, not merely independent windows. -/
theorem selected_occurrences_strict_labeling {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hocc : ∀ i ∈ S, OccurrenceAt σ w i) :
    IsStrictWindowLabeling σ S w := by
  intro p q hpq
  have hgen := selected_occurrences_strict_on_generators σ S w hocc
  induction hpq with
  | single h => exact hgen _ _ h
  | tail _ hlast ih => exact lt_trans ih (hgen _ _ hlast)

/-- Conversely a strict labeling supplies exactly the paper's all-pairs
strict-order equivalence at every selected physical window. -/
theorem strict_labeling_selected_occurrences {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    (hlabel : IsStrictWindowLabeling σ S w) :
    ∀ i ∈ S, OccurrenceAt σ w i := by
  intro i hi
  have hb := hbound i hi
  refine ⟨hb, ?_⟩
  intro a b
  constructor
  · intro hw
    rcases lt_trichotomy (σ a) (σ b) with hab | heq | hba
    · exact hab
    · have hae : a = b := σ.injective heq
      subst b
      exact (lt_irrefl (w ⟨i + a.val, by omega⟩) hw).elim
    · have hrel : WindowPosetLess (n := n) σ S
          ⟨i + b.val, by omega⟩ ⟨i + a.val, by omega⟩ :=
        Relation.TransGen.single ⟨i, hi, b, a, rfl, rfl, hba⟩
      have hreverse := hlabel _ _ hrel
      exact (lt_asymm hw hreverse).elim
  · intro hab
    exact hlabel _ _ (Relation.TransGen.single
      ⟨i, hi, a, b, rfl, rfl, hab⟩)

/-- Exact carrier-level strict labeling correspondence: inconsistent
start systems have zero labeling words, while compatible ones produce
exactly the selected occurrence words. No unselected occurrence is tested. -/
theorem selected_occurrences_iff_strict_labeling {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hbound : ∀ i ∈ S, i + m ≤ n) :
    (∀ i ∈ S, OccurrenceAt σ w i) ↔ IsStrictWindowLabeling σ S w := by
  exact ⟨selected_occurrences_strict_labeling σ S w,
    strict_labeling_selected_occurrences σ S w hbound⟩

/-- At a fixed finite alphabet, all words satisfying exactly the selected
constraints. Other actual occurrences are not excluded. -/
noncomputable def selectedConstraintWords {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter fun w => ∀ i ∈ S, OccurrenceAt σ w i

/-- The finite strict-label words of the literal selected-window relation. -/
noncomputable def strictWindowLabelWords {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter fun w => IsStrictWindowLabeling σ S w

/-- Paper K_P's degreewise coefficient at prescribed exact content. This
counts all strict label maps on the physical positions, not isomorphic posets. -/
noncomputable def strictWindowLabelContentCount {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ((strictWindowLabelWords σ S n d).filter fun w =>
    ∀ j, content w j = k j).card

/-- The same coefficient before transporting to the strict poset. -/
noncomputable def selectedConstraintContentCount {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ((selectedConstraintWords σ S n d).filter fun w =>
    ∀ j, content w j = k j).card

/-- Degreewise bijective equality of the *actual word sets*, including
inconsistent systems (both sides empty). -/
theorem selectedConstraintWords_eq_strictWindowLabelWords {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n) :
    selectedConstraintWords σ S n d = strictWindowLabelWords σ S n d := by
  classical
  ext w
  simp only [selectedConstraintWords, strictWindowLabelWords, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact selected_occurrences_iff_strict_labeling σ S w hbound

/-- Every content coefficient in the paper's strict labeling polynomial
equals the corresponding selected-occurrence word count. -/
theorem selectedConstraintContentCount_eq_strictWindowLabelContentCount
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (k : Fin d → ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n) :
    selectedConstraintContentCount σ S n d k =
      strictWindowLabelContentCount σ S n d k := by
  simp only [selectedConstraintContentCount, strictWindowLabelContentCount,
    selectedConstraintWords_eq_strictWindowLabelWords σ S hbound]

/-- A compatible selected-window system admits no directed cycle, since
its actual strict labeling maps any alleged cycle to a strict self-inequality. -/
theorem windowPosetLess_irrefl_of_labeling {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hlabel : IsStrictWindowLabeling σ S w) (p : Fin n) :
    ¬ WindowPosetLess σ S p p := by
  intro hpp
  exact (lt_irrefl (w p) (hlabel p p hpp))

/-- A directed cycle in the literal selected-window constraints forces
zero prescribed cluster words on every alphabet; this is the manuscript's
zero contribution for an inconsistent start system in one direction. -/
theorem selectedConstraintWords_eq_empty_of_cycle {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    (p : Fin n) (hpp : WindowPosetLess σ S p p) :
    selectedConstraintWords σ S n d = ∅ := by
  classical
  ext w
  constructor
  · intro hw
    have hconstraints : ∀ i ∈ S, OccurrenceAt σ w i := by
      simpa [selectedConstraintWords] using hw
    have hlabel := (selected_occurrences_iff_strict_labeling σ S w hbound).mp hconstraints
    exact (windowPosetLess_irrefl_of_labeling σ S w hlabel p hpp).elim
  · intro hw
    simp at hw

/-- In particular all exact-content coefficients of such an inconsistent
system are zero; no negative cancellation or poset isomorphism is involved. -/
theorem selectedConstraintContentCount_eq_zero_of_cycle {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (k : Fin d → ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    (p : Fin n) (hpp : WindowPosetLess σ S p p) :
    selectedConstraintContentCount σ S n d k = 0 := by
  simp [selectedConstraintContentCount,
    selectedConstraintWords_eq_empty_of_cycle σ S hbound p hpp]

/-- If two selected overlapping chains order a shared physical pair in
opposite directions, their constraints contain an actual directed 2-cycle.
This is the zero-compatibility branch in the manuscript's overlap induction. -/
theorem disagreeing_shared_pair_cycle {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    (a b c e : Fin m)
    (hac : i + a.val = j + c.val) (hbe : i + b.val = j + e.val)
    (hab : σ a < σ b) (hrev : σ e < σ c) :
    WindowPosetLess (n := n) σ S
      ⟨i + a.val, by have := hbound i hi; omega⟩
      ⟨i + a.val, by have := hbound i hi; omega⟩ := by
  have hbi := hbound i hi
  let p : Fin n := ⟨i + a.val, by omega⟩
  let q : Fin n := ⟨i + b.val, by omega⟩
  have hforward : WindowPosetLess σ S p q :=
    Relation.TransGen.single ⟨i, hi, a, b, rfl, rfl, hab⟩
  have hbackward : WindowPosetLess σ S q p :=
    Relation.TransGen.single ⟨j, hj, e, c, by simpa [q] using hbe,
      by simpa [p] using hac, hrev⟩
  have hcycle : WindowPosetLess σ S p p :=
    Relation.TransGen.trans hforward hbackward
  exact hcycle

end

/-! ### Pieces -/

section

/-- Paper local cluster length: last window end minus first start. -/
def componentLength (m : ℕ) (C : Finset ℕ) (hne : C.Nonempty) : ℕ :=
  C.max' hne - C.min' hne + m

/-- Transport *all* physical selected starts by the actual first start. -/
def localComponentStarts (C : Finset ℕ) (hne : C.Nonempty) : Finset ℕ :=
  C.image fun i => i - C.min' hne

theorem mem_localComponentStarts_iff {C : Finset ℕ} (hne : C.Nonempty) (i : ℕ) :
    i ∈ localComponentStarts C hne ↔
      ∃ j ∈ C, i = j - C.min' hne := by
  classical
  simp [localComponentStarts, Finset.mem_image, eq_comm]

/-- Translation preserves the number of *physical chosen starts*, even
if distinct starts yield isomorphic overlap posets. -/
theorem localComponentStarts_card (C : Finset ℕ) (hne : C.Nonempty) :
    (localComponentStarts C hne).card = C.card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hlox : C.min' hne ≤ x := C.min'_le x hx
  have hloy : C.min' hne ≤ y := C.min'_le y hy
  dsimp at hxy
  omega

/-- Exact inverse transport back to the original physical selected starts.
No start is deleted, merged or counted twice. -/
theorem physical_localComponentStarts_eq (C : Finset ℕ) (hne : C.Nonempty) :
    (localComponentStarts C hne).image
      (fun u => C.min' hne + u) = C := by
  classical
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨u, hu, hju⟩
    rcases (mem_localComponentStarts_iff hne u).mp hu with ⟨x, hx, rfl⟩
    have hlox : C.min' hne ≤ x := C.min'_le x hx
    have : j = x := by omega
    simpa [this] using hx
  · intro hj
    apply Finset.mem_image.mpr
    refine ⟨j - C.min' hne, ?_, ?_⟩
    · exact (mem_localComponentStarts_iff hne _).mpr ⟨j, hj, rfl⟩
    · have hlo : C.min' hne ≤ j := C.min'_le j hj
      omega

/-- Each canonical selected component becomes exactly a paper cluster in
local coordinates, with its actual first/final starts and all strict gaps. -/
theorem component_local_clusterStarts {m : ℕ} {S C : Finset ℕ}
    (hC : C ∈ selectedComponents m S) :
    ClusterStarts m
      (componentLength m C (selectedComponent_nonempty hC))
      (localComponentStarts C (selectedComponent_nonempty hC)) := by
  classical
  let hne := selectedComponent_nonempty hC
  let lo := C.min' hne
  let hi := C.max' hne
  have hlo : lo ∈ C := C.min'_mem hne
  have hhi : hi ∈ C := C.max'_mem hne
  have hlohi : lo ≤ hi := C.min'_le hi hhi
  have hlen : m ≤ componentLength m C hne := by
    simp only [componentLength]
    omega
  have hfirst : 0 ∈ localComponentStarts C hne := by
    exact mem_localComponentStarts_iff hne 0 |>.mpr
      ⟨lo, hlo, by simp [lo]⟩
  have hlast : componentLength m C hne - m ∈ localComponentStarts C hne := by
    apply (mem_localComponentStarts_iff hne _).mpr
    refine ⟨hi, hhi, ?_⟩
    simp only [componentLength]
    omega
  refine ⟨hlen, hfirst, hlast, ?_, ?_⟩
  · intro u hu
    rcases (mem_localComponentStarts_iff hne u).mp hu with ⟨x, hx, rfl⟩
    have hlox : lo ≤ x := C.min'_le x hx
    have hxhi : x ≤ hi := C.le_max' x hx
    simp only [componentLength]
    omega
  · intro u hu v hv huv hadj
    rcases (mem_localComponentStarts_iff hne u).mp hu with ⟨x, hx, rfl⟩
    rcases (mem_localComponentStarts_iff hne v).mp hv with ⟨y, hy, rfl⟩
    have hlox : lo ≤ x := C.min'_le x hx
    have hloy : lo ≤ y := C.min'_le y hy
    have hxy : x < y := by omega
    have hadjGlobal : ∀ z ∈ C, ¬ (x < z ∧ z < y) := by
      intro z hz ⟨hxz, hzy⟩
      have hloz : lo ≤ z := C.min'_le z hz
      have hzloc : z - lo ∈ localComponentStarts C hne :=
        (mem_localComponentStarts_iff hne _).mpr ⟨z, hz, rfl⟩
      exact hadj (z - lo) hzloc (by omega)
    have hgap := component_consecutive_overlap_gap hC hx hy hxy hadjGlobal
    omega

/-- The actual covered substring of a selected component, read on the
same ordered alphabet. It is not standardized or relabeled. -/
def componentSlice {n d : ℕ} (m : ℕ) (C : Finset ℕ)
    (hne : C.Nonempty) (hbound : C.max' hne + m ≤ n)
    (w : Word n d) : Word (componentLength m C hne) d :=
  fun p => w ⟨C.min' hne + p.val, by
    have hlohi := C.min'_le (C.max' hne) (C.max'_mem hne)
    have hp := p.isLt
    simp only [componentLength] at hp
    omega⟩

/-- Each physical selected window survives word slicing letter for
letter and at exactly its translated start. -/
theorem componentSlice_window_letter {m n d : ℕ} {S C : Finset ℕ}
    (hC : C ∈ selectedComponents m S)
    (hbound : C.max' (selectedComponent_nonempty hC) + m ≤ n)
    (w : Word n d) (i : ℕ) (hi : i ∈ C) (a : Fin m) :
    componentSlice m C (selectedComponent_nonempty hC) hbound w
      ⟨i - C.min' (selectedComponent_nonempty hC) + a.val,
        by
          have hlo := C.min'_le i hi
          have hhi := C.le_max' i hi
          simp only [componentLength]
          omega⟩ =
    w ⟨i + a.val, by
      have hhi := C.le_max' i hi
      omega⟩ := by
  let hne := selectedComponent_nonempty hC
  have hlo : C.min' hne ≤ i := C.min'_le i hi
  dsimp [componentSlice]
  congr 1
  apply Fin.ext
  change C.min' hne + (i - C.min' hne + a.val) = i + a.val
  omega

/-- The manuscript's all-pairs strict contiguous occurrence is identical
on the original host window and its local component slice. -/
theorem componentSlice_occurrenceAt_iff {m n d : ℕ} {S C : Finset ℕ}
    (σ : Pattern m) (hC : C ∈ selectedComponents m S)
    (hbound : C.max' (selectedComponent_nonempty hC) + m ≤ n)
    (w : Word n d) (i : ℕ) (hi : i ∈ C) :
    OccurrenceAt σ
      (componentSlice m C (selectedComponent_nonempty hC) hbound w)
      (i - C.min' (selectedComponent_nonempty hC)) ↔
    OccurrenceAt σ w i := by
  let hne := selectedComponent_nonempty hC
  have hlo : C.min' hne ≤ i := C.min'_le i hi
  have hhi : i ≤ C.max' hne := C.le_max' i hi
  have hlocal : i - C.min' hne + m ≤ componentLength m C hne := by
    simp only [componentLength]
    omega
  have hglobal : i + m ≤ n := by omega
  constructor
  · rintro ⟨_, hcmp⟩
    refine ⟨hglobal, ?_⟩
    intro a b
    rw [← componentSlice_window_letter hC hbound w i hi a,
      ← componentSlice_window_letter hC hbound w i hi b]
    exact hcmp a b
  · rintro ⟨_, hcmp⟩
    refine ⟨hlocal, ?_⟩
    intro a b
    rw [componentSlice_window_letter hC hbound w i hi a,
      componentSlice_window_letter hC hbound w i hi b]
    exact hcmp a b

/-- Each actual component of a marked word ends inside its physical host.
This is obtained from its last *selected* occurrence, not an extra premise. -/
theorem markedComponent_bound {m n d : ℕ}
    (M : MarkedWord m n d)
    {C : Finset ℕ} (hC : C ∈ selectedComponents m M.selected) :
    C.max' (selectedComponent_nonempty hC) + m ≤ n := by
  have hmaxC : C.max' (selectedComponent_nonempty hC) ∈ C :=
    C.max'_mem (selectedComponent_nonempty hC)
  rcases mem_selectedComponents_iff.mp hC with ⟨i, hi, hCi⟩
  have hmaxSelected : C.max' (selectedComponent_nonempty hC) ∈ M.selected := by
    have hmaxLocal : C.max' (selectedComponent_nonempty hC) ∈
        startComponent m M.selected i := hCi ▸ hmaxC
    exact (mem_startComponent_iff.mp hmaxLocal).1
  exact marked_selected_bound M hmaxSelected

/-- Every local mark remains an actual strict occurrence of the literal
slice. Other occurrences of that slice, and host occurrences crossing a
piece boundary, remain allowed but are not forcibly marked. -/
theorem markedComponent_local_occurrences {m n d : ℕ}
    (M : MarkedWord m n d) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m M.selected) :
    ∀ u ∈ localComponentStarts C (selectedComponent_nonempty hC),
      OccurrenceAt M.pattern
        (componentSlice m C (selectedComponent_nonempty hC)
          (markedComponent_bound M hC) M.word) u := by
  intro u hu
  rcases (mem_localComponentStarts_iff (selectedComponent_nonempty hC) u).mp hu with
    ⟨i, hiC, rfl⟩
  have hiS : i ∈ M.selected := by
    rcases mem_selectedComponents_iff.mp hC with ⟨j, hj, hCj⟩
    have hiLocal : i ∈ startComponent m M.selected j := hCj ▸ hiC
    exact (mem_startComponent_iff.mp hiLocal).1
  exact (componentSlice_occurrenceAt_iff M.pattern hC
    (markedComponent_bound M hC) M.word i hiC).mpr
      (marked_selected_is_occurrence M hiS)

/-- Reading two distinct connected clusters from left to right, the old
covered interval ends at or before the new one starts. Equality is allowed:
touching intervals are consecutive pieces but their selected windows do
not overlap. This uses m>0, as in the manuscript's m>=2 lemma. -/
theorem ordered_components_separated {m : ℕ} {S C D : Finset ℕ}
    (hm : 0 < m)
    (hC : C ∈ selectedComponents m S)
    (hD : D ∈ selectedComponents m S)
    (hneq : C ≠ D)
    (horder : C.min' (selectedComponent_nonempty hC) ≤
      D.min' (selectedComponent_nonempty hD)) :
    C.max' (selectedComponent_nonempty hC) + m ≤
      D.min' (selectedComponent_nonempty hD) := by
  by_contra hsep
  let p := D.min' (selectedComponent_nonempty hD)
  have hcoverC : SelectedCover m C p :=
    (selectedComponent_cover_iff_interval hC).mpr
      ⟨horder, by omega⟩
  have hcoverD : SelectedCover m D p :=
    ⟨p, D.min'_mem (selectedComponent_nonempty hD), le_refl p, by omega⟩
  exact distinct_components_no_shared_cover hC hD hneq
    ⟨hcoverC, hcoverD⟩

/-- Exact physical geometry of one singleton or connected cluster piece.
The selectedStarts field keeps the entire finite mark set on clusters. -/
structure GeometryPiece where
  start : ℕ
  stop : ℕ
  selectedStarts : Finset ℕ
  isSingleton : Bool
deriving DecidableEq

def singletonGeometryPiece {n : ℕ} (p : Fin n) : GeometryPiece :=
  ⟨p.val, p.val + 1, ∅, true⟩

def componentGeometryPiece (m : ℕ) {S : Finset ℕ}
    (C : {C : Finset ℕ // C ∈ selectedComponents m S}) : GeometryPiece :=
  ⟨C.val.min' (selectedComponent_nonempty C.property),
    C.val.max' (selectedComponent_nonempty C.property) + m,
    C.val, false⟩

def GeometryPiece.Covers (P : GeometryPiece) (p : ℕ) : Prop :=
  P.start ≤ p ∧ p < P.stop

/-- The manuscript's finite left-to-right pieces: one singleton for
each uncovered host position and one cluster per connected mark component. -/
noncomputable def geometryPieces (n m : ℕ) (S : Finset ℕ) :
    Finset GeometryPiece := by
  classical
  exact ((uncoveredPositions n m S).image singletonGeometryPiece) ∪
    ((selectedComponents m S).attach.image (componentGeometryPiece m))

theorem singletonGeometryPiece_covers_iff {n : ℕ} (p : Fin n) (q : ℕ) :
    (singletonGeometryPiece p).Covers q ↔ q = p.val := by
  simp only [GeometryPiece.Covers, singletonGeometryPiece]
  omega

theorem componentGeometryPiece_covers_iff {m p : ℕ}
    {S : Finset ℕ}
    (C : {C : Finset ℕ // C ∈ selectedComponents m S}) :
    (componentGeometryPiece m C).Covers p ↔
      SelectedCover m C.val p := by
  exact (selectedComponent_cover_iff_interval C.property).symm

theorem mem_geometryPieces_iff {n m : ℕ} {S : Finset ℕ}
    (P : GeometryPiece) :
    P ∈ geometryPieces n m S ↔
      (∃ p ∈ uncoveredPositions n m S,
        P = singletonGeometryPiece p) ∨
      (∃ C : {C : Finset ℕ // C ∈ selectedComponents m S},
        P = componentGeometryPiece m C) := by
  classical
  simp [geometryPieces, Finset.mem_image, eq_comm]

/-- Every real host position is covered by one of the geometrical pieces. -/
theorem geometryPieces_cover {n m : ℕ} (S : Finset ℕ) (p : Fin n) :
    ∃ P ∈ geometryPieces n m S, P.Covers p.val := by
  rcases position_singleton_or_unique_component S p with hp | ⟨C, hC, hcov, _⟩
  · refine ⟨singletonGeometryPiece p, ?_, ?_⟩
    · exact (mem_geometryPieces_iff _).mpr
        (Or.inl ⟨p, hp, rfl⟩)
    · exact (singletonGeometryPiece_covers_iff p p.val).mpr rfl
  · let C' : {C : Finset ℕ // C ∈ selectedComponents m S} := ⟨C, hC⟩
    refine ⟨componentGeometryPiece m C', ?_, ?_⟩
    · exact (mem_geometryPieces_iff _).mpr
        (Or.inr ⟨C', rfl⟩)
    · exact (componentGeometryPiece_covers_iff C').mpr hcov

/-- Two pieces in a marked word can never both cover the same physical
position: singleton versus cluster is excluded by selected coverage;
distinct clusters have disjoint real half-open spans. -/
theorem geometryPieces_unique_at {n m p : ℕ} {S : Finset ℕ}
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m S)
    (hQ : Q ∈ geometryPieces n m S)
    (hpP : P.Covers p) (hpQ : Q.Covers p) : P = Q := by
  rcases (mem_geometryPieces_iff P).mp hP with
    ⟨a, ha, rfl⟩ | ⟨C, rfl⟩
  · rcases (mem_geometryPieces_iff Q).mp hQ with
      ⟨b, hb, rfl⟩ | ⟨D, rfl⟩
    · have hpa := (singletonGeometryPiece_covers_iff a p).mp hpP
      have hpb := (singletonGeometryPiece_covers_iff b p).mp hpQ
      have hab : a = b := Fin.ext (by omega)
      simp [hab]
    · have hs : ¬ SelectedCover m S a.val :=
        mem_uncoveredPositions_iff.mp ha
      have hc : SelectedCover m D.val p :=
        (componentGeometryPiece_covers_iff D).mp hpQ
      have : SelectedCover m S a.val := by
        have hp := (singletonGeometryPiece_covers_iff a p).mp hpP
        subst p
        exact selectedCover_iff_componentCover.mpr
          ⟨D.val, D.property, hc⟩
      exact (hs this).elim
  · rcases (mem_geometryPieces_iff Q).mp hQ with
      ⟨b, hb, rfl⟩ | ⟨D, rfl⟩
    · have hs : ¬ SelectedCover m S b.val :=
        mem_uncoveredPositions_iff.mp hb
      have hc : SelectedCover m C.val p :=
        (componentGeometryPiece_covers_iff C).mp hpP
      have : SelectedCover m S b.val := by
        have hp := (singletonGeometryPiece_covers_iff b p).mp hpQ
        subst p
        exact selectedCover_iff_componentCover.mpr
          ⟨C.val, C.property, hc⟩
      exact (hs this).elim
    · by_cases hcd : C.val = D.val
      · have hCeqD : C = D := Subtype.ext hcd
        simp [hCeqD]
      · have hcovC := (componentGeometryPiece_covers_iff C).mp hpP
        have hcovD := (componentGeometryPiece_covers_iff D).mp hpQ
        exact (distinct_components_no_shared_cover C.property D.property
          hcd ⟨hcovC, hcovD⟩).elim

/-- Pieces of a genuine marked word have positive physical length and
never extend past its actual host length. -/
theorem marked_geometryPiece_valid {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece) (hP : P ∈ geometryPieces n m M.selected) :
    P.start < P.stop ∧ P.stop ≤ n := by
  rcases (mem_geometryPieces_iff P).mp hP with
    ⟨p, hp, rfl⟩ | ⟨C, rfl⟩
  · dsimp [singletonGeometryPiece]
    have hpN := p.isLt
    omega
  · dsimp [componentGeometryPiece]
    have hlohi : C.val.min' (selectedComponent_nonempty C.property) ≤
        C.val.max' (selectedComponent_nonempty C.property) :=
      C.val.min'_le _ (C.val.max'_mem _)
    have hbound := markedComponent_bound M C.property
    omega

/-- Distinct marked pieces have distinct physical first positions. -/
theorem marked_geometryPieces_start_injective {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m M.selected)
    (hQ : Q ∈ geometryPieces n m M.selected)
    (hstart : P.start = Q.start) : P = Q := by
  have hvalidP := marked_geometryPiece_valid M hm P hP
  have hvalidQ := marked_geometryPiece_valid M hm Q hQ
  exact geometryPieces_unique_at hP hQ
    ⟨le_refl _, hvalidP.1⟩
    ⟨by omega, by omega⟩

/-- The geometry of any two distinct pieces in their physical order
is nonoverlapping; stop=start is permitted. It does not test any actual
unselected occurrence that might cross this boundary. -/
theorem marked_geometryPieces_ordered_nonoverlap {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m M.selected)
    (hQ : Q ∈ geometryPieces n m M.selected)
    (hne : P ≠ Q) (horder : P.start ≤ Q.start) :
    P.stop ≤ Q.start := by
  rcases (mem_geometryPieces_iff P).mp hP with
    ⟨a, ha, rfl⟩ | ⟨C, rfl⟩
  · rcases (mem_geometryPieces_iff Q).mp hQ with
      ⟨b, hb, rfl⟩ | ⟨D, rfl⟩
    · have hab : a ≠ b := by
        intro hab
        subst b
        exact hne rfl
      dsimp [singletonGeometryPiece] at horder ⊢
      have hba : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    · have hminD : SelectedCover m D.val
          (D.val.min' (selectedComponent_nonempty D.property)) :=
        ⟨_, D.val.min'_mem _, le_refl _, by omega⟩
      have hnot : ¬ SelectedCover m M.selected a.val :=
        mem_uncoveredPositions_iff.mp ha
      have hneMin : a.val ≠ D.val.min' (selectedComponent_nonempty D.property) := by
        intro heq
        exact hnot (heq ▸ selectedCover_iff_componentCover.mpr
          ⟨D.val, D.property, hminD⟩)
      dsimp [singletonGeometryPiece, componentGeometryPiece] at horder ⊢
      omega
  · rcases (mem_geometryPieces_iff Q).mp hQ with
      ⟨b, hb, rfl⟩ | ⟨D, rfl⟩
    · have hnot : ¬ SelectedCover m M.selected b.val :=
        mem_uncoveredPositions_iff.mp hb
      have hnotC : ¬ SelectedCover m C.val b.val := by
        intro hbC
        exact hnot (selectedCover_iff_componentCover.mpr
          ⟨C.val, C.property, hbC⟩)
      have hminC : C.val.min' (selectedComponent_nonempty C.property) ≤ b.val :=
        horder
      have hbFar : C.val.max' (selectedComponent_nonempty C.property) + m ≤ b.val := by
        by_contra hfar
        exact hnotC ((selectedComponent_cover_iff_interval C.property).mpr
          ⟨hminC, by omega⟩)
      dsimp [componentGeometryPiece, singletonGeometryPiece]
      exact hbFar
    · have hCD : C.val ≠ D.val := by
        intro hcd
        have : C = D := Subtype.ext hcd
        exact hne (by simp [this])
      have hCDorder : C.val.min' (selectedComponent_nonempty C.property) ≤
          D.val.min' (selectedComponent_nonempty D.property) := horder
      dsimp [componentGeometryPiece]
      exact ordered_components_separated hm C.property D.property
        hCD hCDorder

/-- Real first positions of the canonical physical pieces. Sorting these
natural numbers needs no invented tie-breaker on arbitrary piece objects. -/
noncomputable def pieceStarts (n m : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact (geometryPieces n m S).image GeometryPiece.start

/-- The reading-order spine; each listed start names a unique piece in
a genuine marked word with m>0, proved below. -/
noncomputable def orderedPieceStarts (n m : ℕ) (S : Finset ℕ) : List ℕ :=
  (pieceStarts n m S).sort (· ≤ ·)

theorem mem_orderedPieceStarts_iff {n m k : ℕ} {S : Finset ℕ} :
    k ∈ orderedPieceStarts n m S ↔
      ∃ P ∈ geometryPieces n m S, P.start = k := by
  classical
  simp [orderedPieceStarts, pieceStarts, Finset.mem_sort, Finset.mem_image]

theorem orderedPieceStarts_nodup (n m : ℕ) (S : Finset ℕ) :
    (orderedPieceStarts n m S).Nodup := by
  classical
  exact Finset.sort_nodup _ _

theorem orderedPieceStarts_pairwise (n m : ℕ) (S : Finset ℕ) :
    (orderedPieceStarts n m S).Pairwise (· ≤ ·) := by
  classical
  exact Finset.pairwise_sort _ _

/-- For an actual marked word, start positions do not collapse distinct
singleton/cluster pieces; the ordered spine has exactly one entry per piece. -/
theorem marked_pieceStarts_card {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m) :
    (pieceStarts n m M.selected).card =
      (geometryPieces n m M.selected).card := by
  classical
  apply Finset.card_image_of_injOn
  intro P hP Q hQ hstart
  exact marked_geometryPieces_start_injective M hm hP hQ hstart

/-- Recover the uniquely indexed piece from one observed physical start.
The choice is temporary at general S; in a marked word with m>0 the
start-injectivity theorem proves the choice is mathematically unique. -/
noncomputable def pieceAtStart (n m : ℕ) (S : Finset ℕ)
    (k : ℕ) (hk : k ∈ pieceStarts n m S) : GeometryPiece := by
  classical
  exact (Finset.mem_image.mp hk).choose

theorem pieceAtStart_mem (n m : ℕ) (S : Finset ℕ)
    (k : ℕ) (hk : k ∈ pieceStarts n m S) :
    pieceAtStart n m S k hk ∈ geometryPieces n m S := by
  classical
  exact (Finset.mem_image.mp hk).choose_spec.1

theorem pieceAtStart_start (n m : ℕ) (S : Finset ℕ)
    (k : ℕ) (hk : k ∈ pieceStarts n m S) :
    (pieceAtStart n m S k hk).start = k := by
  classical
  exact (Finset.mem_image.mp hk).choose_spec.2

/-- The list of all components and uncovered singleton positions,
ordered by their starting positions in the host word. -/
noncomputable def orderedGeometryPieces (n m : ℕ) (S : Finset ℕ) :
    List GeometryPiece := by
  classical
  let l := orderedPieceStarts n m S
  exact l.attach.map fun k =>
    pieceAtStart n m S k.val
      ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)

/-- Every piece read from the ordered spine is an original singleton or
selected-component piece; unmarked crossing starts add no constraint. -/
theorem orderedGeometryPieces_mem {n m : ℕ} {S : Finset ℕ}
    {P : GeometryPiece} (hP : P ∈ orderedGeometryPieces n m S) :
    P ∈ geometryPieces n m S := by
  classical
  simp only [orderedGeometryPieces, List.mem_map] at hP
  rcases hP with ⟨k, _, rfl⟩
  exact pieceAtStart_mem n m S k.val
    ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)

/-- Every original physical piece is read exactly once in the marked
word's start-ordered list; this is the reverse direction of list membership. -/
theorem marked_orderedGeometryPieces_complete {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    {P : GeometryPiece} (hP : P ∈ geometryPieces n m M.selected) :
    P ∈ orderedGeometryPieces n m M.selected := by
  classical
  have hk : P.start ∈ pieceStarts n m M.selected :=
    Finset.mem_image.mpr ⟨P, hP, rfl⟩
  have hkList : P.start ∈ orderedPieceStarts n m M.selected :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr hk
  let k : {u // u ∈ orderedPieceStarts n m M.selected} :=
    ⟨P.start, hkList⟩
  have hkAttach : k ∈ (orderedPieceStarts n m M.selected).attach := by
    simp [k]
  have hchosen : pieceAtStart n m M.selected P.start hk = P := by
    apply marked_geometryPieces_start_injective M hm
      (pieceAtStart_mem n m M.selected P.start hk) hP
    exact pieceAtStart_start n m M.selected P.start hk
  simp only [orderedGeometryPieces, List.mem_map]
  refine ⟨k, hkAttach, ?_⟩
  exact hchosen

/-- The canonical sorted list and the finite physical piece collection
have the same members in a genuine marked word. -/
theorem marked_orderedGeometryPieces_iff {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m) (P : GeometryPiece) :
    P ∈ orderedGeometryPieces n m M.selected ↔
      P ∈ geometryPieces n m M.selected :=
  ⟨orderedGeometryPieces_mem,
    marked_orderedGeometryPieces_complete M hm⟩

/-- Exactly the physical selected starts are carried by the pieces;
overlapping marks cannot collapse merely because their posets coincide. -/
theorem geometryPieces_selectedStarts_union (n m : ℕ) (S : Finset ℕ) :
    (geometryPieces n m S).biUnion GeometryPiece.selectedStarts = S := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨P, hP, hiP⟩
    rcases (mem_geometryPieces_iff P).mp hP with
      ⟨p, _, rfl⟩ | ⟨C, rfl⟩
    · simp [singletonGeometryPiece] at hiP
    · exact (selectedComponents_union_eq m S).symm ▸
        Finset.mem_biUnion.mpr ⟨C.val, C.property, hiP⟩
  · intro hi
    rcases selectedComponents_cover (m := m) hi with ⟨C, hC, hiC⟩
    let C' : {C : Finset ℕ // C ∈ selectedComponents m S} := ⟨C, hC⟩
    exact Finset.mem_biUnion.mpr
      ⟨componentGeometryPiece m C',
        (mem_geometryPieces_iff _).mpr (Or.inr ⟨C', rfl⟩), hiC⟩

/-- An empty mark set leaves exactly one unconstrained singleton per
physical host position. -/
theorem geometryPieces_empty_marks (n m : ℕ) :
    geometryPieces n m (∅ : Finset ℕ) =
      (Finset.univ : Finset (Fin n)).image singletonGeometryPiece := by
  classical
  have he : (selectedComponents m ∅).attach = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro C _
    simpa [selectedComponents] using C.property
  rw [geometryPieces, he, Finset.image_empty, Finset.union_empty]
  simp [uncoveredPositions, selectedCover_empty]

end

/-! ### Reading order of the connected components -/

section

/-- A small explicit adjacency predicate for finite reading-order lists. -/
def AdjacentInList {α : Type} (l : List α) (a b : α) : Prop :=
  ∃ xs ys, l = xs ++ a :: b :: ys

theorem AdjacentInList.map {α β : Type} (f : α → β)
    {l : List α} {a b : α}
    (hab : AdjacentInList l a b) :
    AdjacentInList (l.map f) (f a) (f b) := by
  rcases hab with ⟨xs, ys, h⟩
  refine ⟨xs.map f, ys.map f, ?_⟩
  simp [h, List.map_append]

/-- Reading in physical order keeps exactly the finite selected mark set,
including distinct physical starts with overlapping occurrences. -/
theorem marked_orderedGeometryPieces_selectedStarts_union {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedGeometryPieces n m M.selected).toFinset.biUnion
      GeometryPiece.selectedStarts = M.selected := by
  classical
  ext i
  have hgeom := geometryPieces_selectedStarts_union n m M.selected
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨P, hP, hiP⟩
    have hP' : P ∈ geometryPieces n m M.selected :=
      (marked_orderedGeometryPieces_iff M hm P).mp
        (List.mem_toFinset.mp hP)
    have hi' : i ∈ (geometryPieces n m M.selected).biUnion
        GeometryPiece.selectedStarts :=
      Finset.mem_biUnion.mpr ⟨P, hP', hiP⟩
    exact hgeom ▸ hi'
  · intro hi
    have hi' : i ∈ (geometryPieces n m M.selected).biUnion
        GeometryPiece.selectedStarts := hgeom.symm ▸ hi
    rcases Finset.mem_biUnion.mp hi' with ⟨P, hP, hiP⟩
    exact Finset.mem_biUnion.mpr
      ⟨P, List.mem_toFinset.mpr
        ((marked_orderedGeometryPieces_iff M hm P).mpr hP), hiP⟩

/-- A genuine marked word has no physical hole between two distinct pieces:
if the left piece stops before the right piece starts, the host position at
that stop is covered by an intermediate piece. -/
theorem marked_gap_has_intermediate_piece {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m M.selected)
    (hQ : Q ∈ geometryPieces n m M.selected)
    (_hne : P ≠ Q) (_horder : P.start ≤ Q.start)
    (hgap : P.stop < Q.start) :
    ∃ R ∈ geometryPieces n m M.selected,
      P.start < R.start ∧ R.start < Q.start := by
  have hvalidP := marked_geometryPiece_valid M hm P hP
  have hvalidQ := marked_geometryPiece_valid M hm Q hQ
  have hstopN : P.stop < n := by omega
  let p : Fin n := ⟨P.stop, hstopN⟩
  rcases geometryPieces_cover M.selected p with ⟨R, hR, hpR⟩
  change R.start ≤ P.stop ∧ P.stop < R.stop at hpR
  have hRbeforeStop : R.start ≤ P.stop := hpR.1
  have hRneP : R ≠ P := by
    intro heq
    subst R
    omega
  have hRafter : P.start < R.start := by
    by_contra hnot
    have hnot' : R.start ≤ P.start := Nat.le_of_not_gt hnot
    have hstopR := marked_geometryPieces_ordered_nonoverlap M hm hR hP
      hRneP hnot'
    omega
  have hRbefore : R.start < Q.start := by omega
  exact ⟨R, hR, hRafter, hRbefore⟩

/-- Once no piece start lies strictly between two ordered pieces, their
half-open physical spans meet exactly at one endpoint. -/
theorem marked_adjacent_piece_stop_eq_start {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m M.selected)
    (hQ : Q ∈ geometryPieces n m M.selected)
    (hne : P ≠ Q) (horder : P.start ≤ Q.start)
    (hno : ∀ R ∈ geometryPieces n m M.selected,
      ¬ (P.start < R.start ∧ R.start < Q.start)) :
    P.stop = Q.start := by
  have hnon := marked_geometryPieces_ordered_nonoverlap M hm hP hQ hne horder
  by_contra hneq
  have hlt : P.stop < Q.start := by omega
  rcases marked_gap_has_intermediate_piece M hm hP hQ hne horder hlt with
    ⟨R, hR, hPR, hRQ⟩
  exact (hno R hR) ⟨hPR, hRQ⟩

/-- A consecutive pair in the sorted start spine has no third spine start
strictly between it. -/
theorem orderedPieceStarts_adjacent_no_intermediate
    {n m : ℕ} {S : Finset ℕ} {a b : ℕ}
    (hab : AdjacentInList (orderedPieceStarts n m S) a b) :
    ∀ k ∈ pieceStarts n m S, ¬ (a < k ∧ k < b) := by
  classical
  rcases hab with ⟨xs, ys, hlist⟩
  have hp := orderedPieceStarts_pairwise n m S
  rw [hlist] at hp
  intro k hk ⟨hak, hkb⟩
  have hklist : k ∈ orderedPieceStarts n m S :=
    (mem_orderedPieceStarts_iff).mpr (by
      rcases Finset.mem_image.mp hk with ⟨P, hP, hPk⟩
      exact ⟨P, hP, hPk⟩)
  rw [hlist] at hklist
  simp only [List.mem_append, List.mem_cons] at hklist
  rcases hklist with hkxs | hkrest
  · have hcross := (List.pairwise_append.mp hp).2.2
      k hkxs a (by simp)
    omega
  · rcases hkrest with rfl | hkrest
    · omega
    · rcases hkrest with hkby | hkys
      · omega
      · have hp' : List.Pairwise (· ≤ ·)
            ((xs ++ a :: b :: []) ++ ys) := by
          simpa [List.append_assoc] using hp
        have hcross := (List.pairwise_append.mp hp').2.2
          b (by simp) k hkys
        omega

/-- Consume start-spine adjacency for actual geometry pieces. The proof
uses literal physical starts and the host coverage theorem. -/
theorem marked_adjacent_geometryPieces_stop_eq_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m M.selected)
    (hQ : Q ∈ geometryPieces n m M.selected)
    (hne : P ≠ Q)
    (hab : AdjacentInList (orderedPieceStarts n m M.selected)
      P.start Q.start) :
    P.stop = Q.start := by
  rcases hab with ⟨xs, ys, hlist⟩
  have hp := orderedPieceStarts_pairwise n m M.selected
  rw [hlist] at hp
  have htail : List.Pairwise (· ≤ ·) (P.start :: Q.start :: ys) := by
    have hsplit := (List.pairwise_append.mp hp).2
    exact hsplit.1
  have horder : P.start ≤ Q.start :=
    (List.pairwise_cons.mp htail).1 Q.start (by simp)
  have hno : ∀ R ∈ geometryPieces n m M.selected,
      ¬ (P.start < R.start ∧ R.start < Q.start) := by
    intro R hR hbetween
    have hk : R.start ∈ pieceStarts n m M.selected :=
      Finset.mem_image.mpr ⟨R, hR, rfl⟩
    exact orderedPieceStarts_adjacent_no_intermediate
      ⟨xs, ys, hlist⟩ R.start hk hbetween
  exact marked_adjacent_piece_stop_eq_start M hm hP hQ hne horder hno

theorem marked_zero_mem_orderedPieceStarts
    {m n d : ℕ} (M : MarkedWord m n d) (hn : 0 < n) :
    0 ∈ orderedPieceStarts n m M.selected := by
  let p : Fin n := ⟨0, hn⟩
  rcases geometryPieces_cover M.selected p with ⟨P, hP, hcov⟩
  apply mem_orderedPieceStarts_iff.mpr
  refine ⟨P, hP, ?_⟩
  exact Nat.eq_zero_of_le_zero hcov.1

theorem marked_orderedPieceStarts_head_zero
    {m n d : ℕ} (M : MarkedWord m n d) (hn : 0 < n) :
    ∃ tail, orderedPieceStarts n m M.selected = 0 :: tail := by
  classical
  have hzero := marked_zero_mem_orderedPieceStarts M hn
  have hpair := orderedPieceStarts_pairwise n m M.selected
  have hne : orderedPieceStarts n m M.selected ≠ [] := by
    intro he
    rw [he] at hzero
    simp at hzero
  rcases List.exists_cons_of_ne_nil hne with ⟨a, tail, hlist⟩
  have hazero : a = 0 := by
    rw [hlist] at hzero
    simp only [List.mem_cons] at hzero
    rcases hzero with h | h
    · exact h.symm
    · rw [hlist] at hpair
      have hale : a ≤ 0 :=
        (List.pairwise_cons.mp hpair).1 0 h
      omega
  exact ⟨tail, by simpa [hazero] using hlist⟩
/-- The actual piece list is indexed by exactly the sorted physical starts;
its `start` projection does not reorder, drop or duplicate a piece. -/
theorem orderedGeometryPieces_start_map {m n d : ℕ}
    (M : MarkedWord m n d) (_hm : 0 < m) :
    (orderedGeometryPieces n m M.selected).map GeometryPiece.start =
      orderedPieceStarts n m M.selected := by
  classical
  unfold orderedGeometryPieces
  dsimp
  rw [List.map_map]
  calc
    List.map (GeometryPiece.start ∘ fun k =>
        pieceAtStart n m M.selected k.val
          ((Finset.mem_sort (r := (· ≤ ·))).mp k.property))
        (orderedPieceStarts n m M.selected).attach =
      List.map (fun k : {x // x ∈ orderedPieceStarts n m M.selected} => k.val)
        (orderedPieceStarts n m M.selected).attach := by
          apply List.map_congr_left
          intro k hk
          exact pieceAtStart_start n m M.selected k.val
            ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)
    _ = orderedPieceStarts n m M.selected := by
      simp

theorem marked_orderedGeometryPieces_head_start_zero
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n) :
    ∃ P tail, orderedGeometryPieces n m M.selected = P :: tail ∧
      P.start = 0 := by
  classical
  rcases marked_orderedPieceStarts_head_zero M hn with ⟨tail, hstarts⟩
  have hmap := orderedGeometryPieces_start_map M hm
  have hne : orderedGeometryPieces n m M.selected ≠ [] := by
    intro he
    rw [he] at hmap
    have hnil : orderedPieceStarts n m M.selected = [] := by
      simpa using hmap.symm
    rw [hnil] at hstarts
    simp at hstarts
  rcases List.exists_cons_of_ne_nil hne with ⟨P, rest, hlist⟩
  have hmap' : P.start ::
      (rest.map GeometryPiece.start) = 0 :: tail := by
    rw [hlist] at hmap
    rw [hstarts] at hmap
    simpa using hmap
  have hhead : P.start = 0 := by
    injection hmap' with hhead
  exact ⟨P, rest, hlist, hhead⟩
theorem orderedGeometryPieces_nodup
    {m n d : ℕ} (M : MarkedWord m n d) (_hm : 0 < m) :
    (orderedGeometryPieces n m M.selected).Nodup := by
  classical
  unfold orderedGeometryPieces
  dsimp
  apply List.Nodup.map_on
  · intro k hk l hl heq
    have hkstart := pieceAtStart_start n m M.selected k.val
      ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)
    have hlstart := pieceAtStart_start n m M.selected l.val
      ((Finset.mem_sort (r := (· ≤ ·))).mp l.property)
    have hval : k.val = l.val := by
      rw [← hkstart, ← hlstart]
      exact congrArg GeometryPiece.start heq
    exact Subtype.ext hval
  · exact List.Nodup.attach (Finset.sort_nodup
      (pieceStarts n m M.selected) (· ≤ ·))

/-- Adjacent actual pieces induce adjacent physical starts in the sorted
start spine, using the proved start-projection equality. -/
theorem orderedGeometryPieces_adjacent_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hab : AdjacentInList (orderedGeometryPieces n m M.selected) P Q) :
    AdjacentInList (orderedPieceStarts n m M.selected) P.start Q.start := by
  have hmap := orderedGeometryPieces_start_map M hm
  have hmapped := AdjacentInList.map GeometryPiece.start hab
  simpa [hmap] using hmapped

theorem orderedGeometryPieces_adjacent_start_le
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hab : AdjacentInList (orderedGeometryPieces n m M.selected) P Q) :
    P.start ≤ Q.start := by
  rcases orderedGeometryPieces_adjacent_start M hm hab with
    ⟨xs, ys, hlist⟩
  have hp := orderedPieceStarts_pairwise n m M.selected
  rw [hlist] at hp
  have htail : List.Pairwise (· ≤ ·) (P.start :: Q.start :: ys) := by
    have hsplit := (List.pairwise_append.mp hp).2
    exact hsplit.1
  exact (List.pairwise_cons.mp htail).1 Q.start (by simp)

/-- Consecutive actual pieces in the canonical ordered list meet exactly at
an endpoint; this is the physical concatenation interface. -/
theorem orderedGeometryPieces_adjacent_stop_eq_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hab : AdjacentInList (orderedGeometryPieces n m M.selected) P Q)
    (hne : P ≠ Q) :
    P.stop = Q.start := by
  have hP : P ∈ geometryPieces n m M.selected := by
    rcases hab with ⟨xs, ys, h⟩
    apply orderedGeometryPieces_mem
    rw [h]
    simp
  have hQ : Q ∈ geometryPieces n m M.selected := by
    rcases hab with ⟨xs, ys, h⟩
    apply orderedGeometryPieces_mem
    rw [h]
    simp
  exact marked_adjacent_geometryPieces_stop_eq_start M hm hP hQ hne
    (orderedGeometryPieces_adjacent_start M hm hab)

/- Literal local word carried by a physical piece. The alphabet is the
original alphabet and the slice is taken from the actual host word. -/
/-- The first piece ends where the second begins. -/
theorem orderedGeometryPieces_cons_cons_stop_eq_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece} {tail : List GeometryPiece}
    (hlist : orderedGeometryPieces n m M.selected = P :: Q :: tail) :
    P.stop = Q.start := by
  have hab : AdjacentInList (orderedGeometryPieces n m M.selected) P Q :=
    ⟨[], tail, hlist⟩
  have hne : P ≠ Q := by
    intro heq
    subst Q
    have hnodup := orderedGeometryPieces_nodup M hm
    rw [hlist] at hnodup
    simp at hnodup
  exact orderedGeometryPieces_adjacent_stop_eq_start M hm hab hne
def geometryPieceSlice {n d : ℕ} (w : Word n d) (P : GeometryPiece)
    (hstart : P.start < P.stop) (hstop : P.stop ≤ n) :
    Word (P.stop - P.start) d := fun q =>
  w ⟨P.start + q.val, by omega⟩

theorem geometryPieceSlice_letter {n d : ℕ} (w : Word n d) (P : GeometryPiece)
    (hstart : P.start < P.stop) (hstop : P.stop ≤ n) (q : Fin (P.stop - P.start)) :
    geometryPieceSlice w P hstart hstop q =
      w ⟨P.start + q.val, by omega⟩ := rfl

theorem marked_geometryPieceSlice_exists {m n d : ℕ}
    (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece) (hP : P ∈ geometryPieces n m M.selected) :
    ∃ hstart : P.start < P.stop, ∃ hstop : P.stop ≤ n,
      geometryPieceSlice M.word P hstart hstop =
        geometryPieceSlice M.word P hstart hstop := by
  have hv := marked_geometryPiece_valid M hm P hP
  exact ⟨hv.1, hv.2, rfl⟩

theorem singletonGeometryPieceSlice_eq {n d : ℕ} (w : Word n d)
    (p : Fin n) (hstart : (singletonGeometryPiece p).start <
      (singletonGeometryPiece p).stop)
    (hstop : (singletonGeometryPiece p).stop ≤ n)
    (q : Fin ((singletonGeometryPiece p).stop -
      (singletonGeometryPiece p).start)) :
    geometryPieceSlice w (singletonGeometryPiece p) hstart hstop q = w p := by
  have hq : q.val = 0 := by
    have hq_lt : q.val < 1 := by
      simpa [singletonGeometryPiece] using q.isLt
    omega
  simp [geometryPieceSlice, singletonGeometryPiece, hq]

theorem componentGeometryPieceSlice_eq_componentSlice
    {m n d : ℕ} {S : Finset ℕ}
    (C : {C : Finset ℕ // C ∈ selectedComponents m S})
    (hbound : C.val.max' (selectedComponent_nonempty C.property) + m ≤ n)
    (w : Word n d)
    (hstart : (componentGeometryPiece m C).start <
      (componentGeometryPiece m C).stop)
    (hstop : (componentGeometryPiece m C).stop ≤ n)
    (q : Fin ((componentGeometryPiece m C).stop -
      (componentGeometryPiece m C).start)) :
    geometryPieceSlice w (componentGeometryPiece m C) hstart hstop q =
      componentSlice m C.val (selectedComponent_nonempty C.property)
        hbound w ⟨q.val, by
          have hqraw := q.isLt
          simp only [componentGeometryPiece] at hqraw
          have hminmax : C.val.min' (selectedComponent_nonempty C.property) ≤
              C.val.max' (selectedComponent_nonempty C.property) :=
            C.val.min'_le _ (C.val.max'_mem _)
          simp only [componentLength]
          omega⟩ := by
  simp [geometryPieceSlice, componentGeometryPiece, componentSlice]

theorem marked_orderedGeometryPieces_cover_unique
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (p : Fin n) :
    ∃! P : GeometryPiece,
      P ∈ orderedGeometryPieces n m M.selected ∧ P.Covers p.val := by
  rcases geometryPieces_cover M.selected p with ⟨P, hP, hp⟩
  have hPord : P ∈ orderedGeometryPieces n m M.selected :=
    marked_orderedGeometryPieces_complete M hm hP
  refine ⟨P, ⟨hPord, hp⟩, ?_⟩
  intro Q hQ
  exact (geometryPieces_unique_at hP
    (orderedGeometryPieces_mem hQ.1) hp hQ.2).symm

end

/-! ### Word Concat -/

section

/-- Concatenate two finite host words without changing their alphabet. -/
def appendWord {a b d : ℕ} (u : Word a d) (v : Word b d) : Word (a + b) d :=
  fun i => if h : i.val < a then
    u ⟨i.val, h⟩
  else
    v ⟨i.val - a, by omega⟩

theorem appendWord_left {a b d : ℕ} (u : Word a d) (v : Word b d)
    (i : Fin a) :
    appendWord u v ⟨i.val, by omega⟩ = u i := by
  simp [appendWord, i.isLt]

theorem appendWord_right {a b d : ℕ} (u : Word a d) (v : Word b d)
    (i : Fin b) :
    appendWord u v ⟨a + i.val, by omega⟩ = v i := by
  simp [appendWord]

/-- The dependent package used when a list of pieces has varying lengths. -/
abbrev PackedWord (d : ℕ) := Σ n : ℕ, Word n d

def packedAppend {d : ℕ} (u v : PackedWord d) : PackedWord d :=
  ⟨u.1 + v.1, appendWord u.2 v.2⟩

theorem packedAppend_left {d : ℕ} (u v : PackedWord d) (i : Fin u.1) :
    (packedAppend u v).2 ⟨i.val, by simp [packedAppend]; omega⟩ = u.2 i := by
  simpa [packedAppend] using appendWord_left u.2 v.2 i

theorem packedAppend_right {d : ℕ} (u v : PackedWord d) (i : Fin v.1) :
    (packedAppend u v).2 ⟨u.1 + i.val, by simp [packedAppend]⟩ = v.2 i := by
  simpa [packedAppend] using appendWord_right u.2 v.2 i

def emptyPackedWord (d : ℕ) : PackedWord d :=
  ⟨0, fun i => Fin.elim0 i⟩

noncomputable def packedFold {d : ℕ} : List (PackedWord d) → PackedWord d
  | [] => emptyPackedWord d
  | u :: us => packedAppend u (packedFold us)

theorem packedFold_nil {d : ℕ} :
    packedFold ([] : List (PackedWord d)) = emptyPackedWord d := rfl

theorem packedFold_cons {d : ℕ} (u : PackedWord d)
    (us : List (PackedWord d)) :
    packedFold (u :: us) = packedAppend u (packedFold us) := rfl

theorem packedFold_cons_left {d : ℕ} (u : PackedWord d)
    (us : List (PackedWord d)) (i : Fin u.1) :
    (packedFold (u :: us)).2 ⟨i.val, by
      simp [packedFold, packedAppend]
      omega⟩ = u.2 i := by
  simpa [packedFold] using packedAppend_left u (packedFold us) i

theorem packedFold_cons_right {d : ℕ} (u : PackedWord d)
    (us : List (PackedWord d)) (i : Fin (packedFold us).1) :
    (packedFold (u :: us)).2 ⟨u.1 + i.val, by
      simp [packedFold, packedAppend]⟩ = (packedFold us).2 i := by
  simpa [packedFold] using packedAppend_right u (packedFold us) i
theorem packedFold_map_cons_left {α : Type} {d : ℕ} (f : α → PackedWord d)
    (a : α) (l : List α) (i : Fin (f a).1) :
    (packedFold ((a :: l).map f)).2 ⟨i.val, by
      simp [packedFold, packedAppend]
      omega⟩ = (f a).2 i := by
  change (packedFold (f a :: l.map f)).2 _ = _
  exact packedFold_cons_left (f a) (l.map f) i

theorem packedFold_map_cons_right {α : Type} {d : ℕ} (f : α → PackedWord d)
    (a : α) (l : List α) (i : Fin (packedFold (l.map f)).1) :
    (packedFold ((a :: l).map f)).2 ⟨(f a).1 + i.val, by
      simp [packedFold, packedAppend]⟩ = (packedFold (l.map f)).2 i := by
  change (packedFold (f a :: l.map f)).2 _ = _
  exact packedFold_cons_right (f a) (l.map f) i
theorem packedFold_map_cons_cons_left {α : Type} {d : ℕ}
    (f : α → PackedWord d) (a b : α) (l : List α)
    (i : Fin (f b).1) :
    (packedFold ((a :: b :: l).map f)).2
        ⟨(f a).1 + i.val, by
          simp [packedFold, packedAppend]
          omega⟩ =
      (f b).2 i := by
  change (packedFold (f a :: f b :: l.map f)).2 _ = _
  have htail := packedFold_cons_left (f b) (l.map f) i
  have houter := packedFold_cons_right (f a)
    (f b :: l.map f) ⟨i.val, by
      simp [packedFold, packedAppend]
      omega⟩
  exact houter.trans htail
theorem packedFold_length {d : ℕ} (us : List (PackedWord d)) :
    (packedFold us).1 = (us.map Sigma.fst).sum := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      change u.1 + (packedFold us).1 =
        (List.map Sigma.fst (u :: us)).sum
      rw [List.map_cons, List.sum_cons]
      exact congrArg (fun x => u.1 + x) ih

/-- Proof-independent equality of finite indices with the same physical value. -/
theorem fin_eq_of_val_eq {n : ℕ} {i j : Fin n}
    (h : i.val = j.val) : i = j := by
  exact Fin.ext h

/-- Pointwise left/right case split for the physical offset in a fold.
The right branch retains the literal offset subtraction. -/
theorem packedFold_eval
    {d : ℕ} (u : PackedWord d) (us : List (PackedWord d))
    (i : Fin (packedFold (u :: us)).1) :
    (packedFold (u :: us)).2 i =
      if h : i.val < u.1 then u.2 ⟨i.val, h⟩ else
        (packedFold us).2 ⟨i.val - u.1, by
          have hi : i.val < u.1 + (packedFold us).1 := by
            exact i.isLt
          omega⟩ := by
  by_cases h : i.val < u.1
  · simp [packedFold, packedAppend, appendWord, h]
  · simp [packedFold, packedAppend, appendWord, h]

/-- The first factor supplies the letters before its right boundary. -/
theorem packedFold_eval_left
    {d : ℕ} (u : PackedWord d) (us : List (PackedWord d))
    (i : Fin u.1) :
    (packedFold (u :: us)).2 ⟨i.val, by
      simp [packedFold, packedAppend]
      omega⟩ = u.2 i := by
  exact packedFold_cons_left u us i

/-- The right branch of `packedFold_eval`, retaining the literal head-length
offset in the folded index. -/
theorem packedFold_eval_right
    {d : ℕ} (u : PackedWord d) (us : List (PackedWord d))
    (i : Fin (packedFold us).1) :
    (packedFold (u :: us)).2 ⟨u.1 + i.val, by
      simp [packedFold, packedAppend]
      ⟩ = (packedFold us).2 i := by
  exact packedFold_cons_right u us i
/- Equality of packed folds transports the same physical index without
reindexing the underlying alphabet or changing the finite-word carrier. -/
/-- Pointwise fold transport with the target bound generated directly from the
list equality, avoiding repeated dependent-length boilerplate. -/
theorem packedFold_pointwise_of_eq_auto {d : ℕ}
    {us vs : List (PackedWord d)} (h : us = vs)
    (i : ℕ) (hu : i < (packedFold us).1) :
    (packedFold us).2 ⟨i, hu⟩ =
      (packedFold vs).2 ⟨i, by simpa [h] using hu⟩ := by
  cases h
  rfl
theorem packedFold_pointwise_of_eq {d : ℕ}
    {us vs : List (PackedWord d)} (h : us = vs)
    (i : ℕ) (hu : i < (packedFold us).1) (hv : i < (packedFold vs).1) :
    (packedFold us).2 ⟨i, hu⟩ = (packedFold vs).2 ⟨i, hv⟩ := by
  cases h
  rfl

end

/-! ### Piece Word Concat -/

section

 theorem adjacentPieceConcat_left_letter
    {m n d : ℕ} (M : MarkedWord m n d) (P Q : GeometryPiece)
    (hPs : P.start < P.stop) (hPn : P.stop ≤ n)
    (hQs : Q.start < Q.stop) (hQn : Q.stop ≤ n)
    (i : Fin (P.stop - P.start)) :
    appendWord (geometryPieceSlice M.word P hPs hPn)
        (geometryPieceSlice M.word Q hQs hQn)
        ⟨i.val, by omega⟩ =
      M.word ⟨P.start + i.val, by omega⟩ := by
  rw [appendWord_left]
  exact geometryPieceSlice_letter M.word P hPs hPn i

 theorem adjacentPieceConcat_right_letter
    {m n d : ℕ} (M : MarkedWord m n d) (P Q : GeometryPiece)
    (hPs : P.start < P.stop) (hPn : P.stop ≤ n)
    (hQs : Q.start < Q.stop) (hQn : Q.stop ≤ n)
    (hcontact : P.stop = Q.start)
    (i : Fin (Q.stop - Q.start)) :
    appendWord (geometryPieceSlice M.word P hPs hPn)
        (geometryPieceSlice M.word Q hQs hQn)
        ⟨P.stop - P.start + i.val, by omega⟩ =
      M.word ⟨P.stop + i.val, by omega⟩ := by
  rw [appendWord_right]
  simpa [hcontact] using geometryPieceSlice_letter M.word Q hQs hQn i

end

/-! ### Concatenating the pieces -/

section

noncomputable def markedPiecePackedWord
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) : PackedWord d :=
  let hgeom : P ∈ geometryPieces n m M.selected :=
    orderedGeometryPieces_mem hP
  let hv := marked_geometryPiece_valid M hm P hgeom
  ⟨P.stop - P.start, geometryPieceSlice M.word P hv.1 hv.2⟩

noncomputable def orderedPiecePackedWords
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    List (PackedWord d) :=
  (orderedGeometryPieces n m M.selected).attach.map
    (fun P => markedPiecePackedWord M hm P.1 P.2)

noncomputable def orderedPieceWordFold
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) : PackedWord d :=
  packedFold (orderedPiecePackedWords M hm)

theorem markedPiecePackedWord_length
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    (markedPiecePackedWord M hm P hP).1 = P.stop - P.start := by
  simp [markedPiecePackedWord]

theorem markedPiecePackedWord_pos
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    0 < (markedPiecePackedWord M hm P hP).1 := by
  let hgeom : P ∈ geometryPieces n m M.selected :=
    orderedGeometryPieces_mem hP
  let hv := marked_geometryPiece_valid M hm P hgeom
  simp [markedPiecePackedWord]
  omega

theorem markedPiecePackedWord_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected)
    (q : Fin (markedPiecePackedWord M hm P hP).1) :
    (markedPiecePackedWord M hm P hP).2 q =
      M.word ⟨P.start + q.val, by
        have hv := marked_geometryPiece_valid M hm P
          (orderedGeometryPieces_mem hP)
        have hq := q.isLt
        change q.val < P.stop - P.start at hq
        omega⟩ := by
  have hv := marked_geometryPiece_valid M hm P
    (orderedGeometryPieces_mem hP)
  simp only [markedPiecePackedWord] at q ⊢
  exact geometryPieceSlice_letter M.word P hv.1 hv.2 q

theorem markedPiecePairFold_left_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P Q : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected)
    (hQ : Q ∈ orderedGeometryPieces n m M.selected)
    (i : Fin (P.stop - P.start)) :
    (packedFold
      [markedPiecePackedWord M hm P hP,
       markedPiecePackedWord M hm Q hQ]).2
      ⟨i.val, by
        have hP_len := markedPiecePackedWord_length M hm P hP
        have hQ_len := markedPiecePackedWord_length M hm Q hQ
        simp [packedFold, packedAppend, hP_len, hQ_len]
        omega⟩ =
      M.word ⟨P.start + i.val, by
        have hv := marked_geometryPiece_valid M hm P
          (orderedGeometryPieces_mem hP)
        omega⟩ := by
  change (packedAppend (markedPiecePackedWord M hm P hP)
    (packedFold [markedPiecePackedWord M hm Q hQ])).2 _ = _
  have hp := packedAppend_left (markedPiecePackedWord M hm P hP)
    (packedFold [markedPiecePackedWord M hm Q hQ]) i
  simpa using! hp.trans (markedPiecePackedWord_letter M hm P hP i)

theorem markedPiecePairFold_right_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P Q : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected)
    (hQ : Q ∈ orderedGeometryPieces n m M.selected)
    (hcontact : P.stop = Q.start)
    (i : Fin (Q.stop - Q.start)) :
    (packedFold
      [markedPiecePackedWord M hm P hP,
       markedPiecePackedWord M hm Q hQ]).2
      ⟨(markedPiecePackedWord M hm P hP).1 + i.val, by
        have hP_len := markedPiecePackedWord_length M hm P hP
        have hQ_len := markedPiecePackedWord_length M hm Q hQ
        simp [packedFold, packedAppend, hP_len, hQ_len]
        omega⟩ =
      M.word ⟨P.stop + i.val, by
        have hv := marked_geometryPiece_valid M hm Q
          (orderedGeometryPieces_mem hQ)
        have hi := i.isLt
        change i.val < Q.stop - Q.start at hi
        omega⟩ := by
  change (packedAppend (markedPiecePackedWord M hm P hP)
    (packedFold [markedPiecePackedWord M hm Q hQ])).2 _ = _
  have hp := packedAppend_right (markedPiecePackedWord M hm P hP)
    (packedFold [markedPiecePackedWord M hm Q hQ]) i
  have hlen := markedPiecePackedWord_length M hm P hP
  have htail : (packedFold [markedPiecePackedWord M hm Q hQ]).2
      ⟨i.val, by
        have hQ_len := markedPiecePackedWord_length M hm Q hQ
        simp [packedFold, packedAppend, hQ_len]
        omega⟩ =
      (markedPiecePackedWord M hm Q hQ).2 i := by
    change (packedAppend (markedPiecePackedWord M hm Q hQ)
      (emptyPackedWord d)).2 _ = _
    have hq := packedAppend_left (markedPiecePackedWord M hm Q hQ)
      (emptyPackedWord d) i
    simpa using! hq
  have hQletter := markedPiecePackedWord_letter M hm Q hQ i
  simpa [hcontact, hlen] using! hp.trans (htail.trans hQletter)

theorem orderedPieceWordFold_length
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedPieceWordFold M hm).1 =
      (List.map Sigma.fst (orderedPiecePackedWords M hm)).sum := by
  exact packedFold_length (orderedPiecePackedWords M hm)

theorem orderedPiecePackedWords_length_sum
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (List.map Sigma.fst (orderedPiecePackedWords M hm)).sum =
      ((orderedGeometryPieces n m M.selected).attach.map
        (fun P => P.1.stop - P.1.start)).sum := by
  unfold orderedPiecePackedWords
  have haux : ∀ (l : List {x // x ∈ orderedGeometryPieces n m M.selected}),
      (List.map Sigma.fst
        (l.map (fun P => markedPiecePackedWord M hm P.1 P.2))).sum =
        (l.map (fun P => P.1.stop - P.1.start)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha : (markedPiecePackedWord M hm a.1 a.2).1 =
            a.1.stop - a.1.start := by
          exact markedPiecePackedWord_length M hm a.1 a.2
        rw [ha, ih]
  exact haux _

end

/-! ### Piece Partition -/

section

open scoped BigOperators

def geometryPieceSpan (P : GeometryPiece) : Finset ℕ :=
  (Finset.range (P.stop - P.start)).image (fun q => P.start + q)

theorem mem_geometryPieceSpan_iff (P : GeometryPiece) (i : ℕ) :
    i ∈ geometryPieceSpan P ↔ P.Covers i := by
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
    have hq' : q < P.stop - P.start := Finset.mem_range.mp hq
    exact ⟨by omega, by omega⟩
  · intro hi
    rcases hi with ⟨hstart, hstop⟩
    apply Finset.mem_image.mpr
    refine ⟨i - P.start, ?_, by omega⟩
    simp only [Finset.mem_range]
    omega

theorem geometryPieceSpan_card (P : GeometryPiece) (_hvalid : P.start < P.stop) :
    (geometryPieceSpan P).card = P.stop - P.start := by
  classical
  rw [geometryPieceSpan, Finset.card_image_iff.mpr]
  · exact Finset.card_range _
  · intro a ha b hb hab
    have hab' : P.start + a = P.start + b := hab
    omega

theorem marked_geometryPieces_span_union
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (geometryPieces n m M.selected).biUnion geometryPieceSpan =
      Finset.range n := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨P, hP, hiP⟩
    have hv := marked_geometryPiece_valid M hm P hP
    have hcov : P.Covers i := (mem_geometryPieceSpan_iff P i).mp hiP
    rcases hcov with ⟨hstart, hstop⟩
    exact Finset.mem_range.mpr (by omega)
  · intro hi
    have hfin : i < n := Finset.mem_range.mp hi
    let p : Fin n := ⟨i, hfin⟩
    rcases geometryPieces_cover M.selected p with ⟨P, hP, hcov⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨P, hP, (mem_geometryPieceSpan_iff P i).mpr hcov⟩

theorem marked_geometryPieces_span_pairwiseDisjoint
    {m n d : ℕ} (M : MarkedWord m n d) (_hm : 0 < m) :
    (↑(geometryPieces n m M.selected) : Set GeometryPiece).PairwiseDisjoint
      geometryPieceSpan := by
  classical
  intro P hP Q hQ hne
  apply Finset.disjoint_left.mpr
  intro i hiP hiQ
  have hcovP : P.Covers i := (mem_geometryPieceSpan_iff P i).mp hiP
  have hcovQ : Q.Covers i := (mem_geometryPieceSpan_iff Q i).mp hiQ
  have heq : P = Q := geometryPieces_unique_at hP hQ hcovP hcovQ
  exact hne heq

theorem marked_geometryPieces_length_sum
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (geometryPieces n m M.selected).sum (fun P => P.stop - P.start) = n := by
  classical
  have hdisj := marked_geometryPieces_span_pairwiseDisjoint M hm
  calc
    (geometryPieces n m M.selected).sum (fun P => P.stop - P.start) =
        (geometryPieces n m M.selected).sum
          (fun P => (geometryPieceSpan P).card) := by
          apply Finset.sum_congr rfl
          intro P hP
          exact (geometryPieceSpan_card P
            (marked_geometryPiece_valid M hm P hP).1).symm
    _ = ((geometryPieces n m M.selected).biUnion geometryPieceSpan).card :=
      (Finset.card_biUnion hdisj).symm
    _ = (Finset.range n).card := by
      rw [marked_geometryPieces_span_union M hm]
    _ = n := Finset.card_range n

theorem orderedPieceWordFold_length_eq_host
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedPieceWordFold M hm).1 = n := by
  rw [orderedPieceWordFold_length M hm]
  rw [orderedPiecePackedWords_length_sum M hm]
  have hnodup : (orderedGeometryPieces n m M.selected).Nodup :=
    orderedGeometryPieces_nodup M hm
  have hattach : ∀ (l : List GeometryPiece),
      (l.attach.map (fun P => P.1.stop - P.1.start)).sum =
        (l.map (fun P => P.stop - P.start)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons]
        simp
  rw [hattach]
  rw [← List.sum_toFinset (fun P : GeometryPiece => P.stop - P.start) hnodup]
  have hset : (orderedGeometryPieces n m M.selected).toFinset =
      geometryPieces n m M.selected := by
    apply Finset.ext
    intro P
    simp only [List.mem_toFinset]
    exact marked_orderedGeometryPieces_iff M hm P
  rw [hset]
  exact marked_geometryPieces_length_sum M hm
end

/-! ### Length of the marked decomposition -/

section

theorem packedFold_prefix_eval
    {d : ℕ} (pre : List (PackedWord d)) (u : PackedWord d)
    (tail : List (PackedWord d)) (i : Fin u.1) :
    (packedFold (pre ++ (u :: tail))).2
        ⟨(pre.map Sigma.fst).sum + i.val, by
          rw [packedFold_length]
          have hmap : (pre ++ (u :: tail)).map Sigma.fst =
              pre.map Sigma.fst ++ (u :: tail).map Sigma.fst := by
            exact List.map_append
          rw [hmap]
          rw [List.sum_append]
          change (pre.map Sigma.fst).sum + i.val <
            (pre.map Sigma.fst).sum + (u.1 + (tail.map Sigma.fst).sum)
          omega⟩ = u.2 i := by
  induction pre with
  | nil =>
      have hbase := packedFold_eval_left u tail i
      have hsum0 :
          (List.map Sigma.fst ([] : List (PackedWord d))).sum = 0 := rfl
      have hif : i.val < (packedFold (u :: tail)).1 := by
        change i.val < u.1 + (packedFold tail).1
        omega
      have hi0 :
          (List.map Sigma.fst ([] : List (PackedWord d))).sum + i.val <
            (packedFold (u :: tail)).1 := by
        simpa [hsum0] using hif
      have hidx :
          (⟨(List.map Sigma.fst ([] : List (PackedWord d))).sum + i.val, hi0⟩ :
            Fin ((packedFold (u :: tail)).1)) =
          ⟨i.val, hif⟩ := by
        apply Fin.ext
        change (List.map Sigma.fst ([] : List (PackedWord d))).sum + i.val =
          i.val
        simp
      exact hidx ▸ hbase
  | cons w ws ih =>
      have hi : (ws.map Sigma.fst).sum + i.val <
          (packedFold (ws ++ (u :: tail))).1 := by
        rw [packedFold_length]
        have hmap : (ws ++ (u :: tail)).map Sigma.fst =
            ws.map Sigma.fst ++ (u :: tail).map Sigma.fst := by
          exact List.map_append
        rw [hmap]
        rw [List.sum_append]
        change (ws.map Sigma.fst).sum + i.val <
          (ws.map Sigma.fst).sum + (u.1 + (tail.map Sigma.fst).sum)
        omega
      let jtail : Fin ((packedFold (ws ++ (u :: tail))).1) :=
        ⟨(ws.map Sigma.fst).sum + i.val, hi⟩
      have hright := packedFold_eval_right w (ws ++ (u :: tail)) jtail
      have htail := ih
      have hfinal := hright.trans htail
      have hidx :
          (⟨(List.map Sigma.fst (w :: ws)).sum + i.val, by
            simp [packedFold, packedAppend]
            omega⟩ :
            Fin ((packedFold (w :: (ws ++ (u :: tail)))).1)) =
          ⟨w.1 + jtail.val, by
            simp [packedFold, packedAppend]
            ⟩ := by
        have hcons :
            (List.map Sigma.fst (w :: ws)).sum =
              w.1 + (List.map Sigma.fst ws).sum := by
          rfl
        apply Fin.ext
        change (List.map Sigma.fst (w :: ws)).sum + i.val =
          w.1 + jtail.val
        dsimp [jtail]
        omega
      exact hidx ▸ hfinal

end

/-! ### Reading a factor at its offset -/

section

noncomputable def attachedPiecePackedWord
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (Q : {x // x ∈ orderedGeometryPieces n m M.selected}) : PackedWord d :=
  markedPiecePackedWord M hm Q.1 Q.2

theorem attachedPiecePackedWord_length
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (Q : {x // x ∈ orderedGeometryPieces n m M.selected}) :
    (attachedPiecePackedWord M hm Q).1 = Q.1.stop - Q.1.start := by
  exact markedPiecePackedWord_length M hm Q.1 Q.2

theorem attachedPiecePackedWords_length_sum
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (A : List {x // x ∈ orderedGeometryPieces n m M.selected}) :
    (List.map Sigma.fst
      (A.map (attachedPiecePackedWord M hm))).sum =
      (A.map (fun Q => Q.1.stop - Q.1.start)).sum := by
  induction A with
  | nil => rfl
  | cons Q A ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [attachedPiecePackedWord_length, ih]

theorem orderedPieceWordFold_attached_prefix_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {A tailA : List {x // x ∈ orderedGeometryPieces n m M.selected}}
    {Q : {x // x ∈ orderedGeometryPieces n m M.selected}}
    (hA : (orderedGeometryPieces n m M.selected).attach =
      A ++ Q :: tailA)
    (i : Fin (Q.1.stop - Q.1.start))
    (j : Fin (orderedPieceWordFold M hm).1)
    (hj : j.val =
      (A.map (fun R => R.1.stop - R.1.start)).sum + i.val) :
    (orderedPieceWordFold M hm).2 j =
      M.word ⟨Q.1.start + i.val, by
        have hv := marked_geometryPiece_valid M hm Q.1
          (orderedGeometryPieces_mem Q.2)
        omega⟩ := by
  let preW : List (PackedWord d) :=
    A.map (attachedPiecePackedWord M hm)
  let qW : PackedWord d := attachedPiecePackedWord M hm Q
  let tailW : List (PackedWord d) :=
    tailA.map (attachedPiecePackedWord M hm)
  have hwords : orderedPiecePackedWords M hm = preW ++ qW :: tailW := by
    unfold orderedPiecePackedWords
    rw [hA]
    simp only [List.map_append]
    simp only [preW, qW, tailW, List.map_cons]
    change
      (A.map (fun R => markedPiecePackedWord M hm R.1 R.2) ++
        markedPiecePackedWord M hm Q.1 Q.2 ::
          tailA.map (fun R => markedPiecePackedWord M hm R.1 R.2)) =
      (A.map (attachedPiecePackedWord M hm) ++
        attachedPiecePackedWord M hm Q ::
          tailA.map (attachedPiecePackedWord M hm))
    have hmap : ∀ (L : List {x // x ∈ orderedGeometryPieces n m M.selected}),
        L.map (fun R => markedPiecePackedWord M hm R.1 R.2) =
          L.map (attachedPiecePackedWord M hm) := by
      intro L
      induction L with
      | nil => rfl
      | cons R L ih =>
          simp only [List.map_cons]
          congr 1
    rw [hmap A, hmap tailA]
    congr 1
  have hpreLen :
      (preW.map Sigma.fst).sum =
        (A.map (fun R => R.1.stop - R.1.start)).sum := by
    exact attachedPiecePackedWords_length_sum M hm A
  have hfold := packedFold_prefix_eval preW qW tailW i
  have hbound :
      (preW.map Sigma.fst).sum + i.val <
        (packedFold (preW ++ qW :: tailW)).1 := by
    rw [packedFold_length]
    have hmap : (preW ++ (qW :: tailW)).map Sigma.fst =
        preW.map Sigma.fst ++ (qW :: tailW).map Sigma.fst := by
      exact List.map_append
    rw [hmap, List.sum_append]
    change (preW.map Sigma.fst).sum + i.val <
      (preW.map Sigma.fst).sum + (qW.1 + (tailW.map Sigma.fst).sum)
    have hiq : i.val < qW.1 := by
      change i.val < Q.1.stop - Q.1.start
      exact i.isLt
    omega
  have htransport := packedFold_pointwise_of_eq_auto hwords
    j.val (by simpa [orderedPieceWordFold] using j.isLt)
  have htransport' :
    (orderedPieceWordFold M hm).2 j =
      (packedFold (preW ++ qW :: tailW)).2
          ⟨(preW.map Sigma.fst).sum + i.val, hbound⟩ := by
    have hjVal : j.val = (preW.map Sigma.fst).sum + i.val := by
      rw [hpreLen]
      exact hj
    calc
      (orderedPieceWordFold M hm).2 j =
          (packedFold (preW ++ qW :: tailW)).2
            ⟨j.val, by
              rw [← hwords]
              simpa [orderedPieceWordFold] using j.isLt⟩ := by
                simpa [orderedPieceWordFold] using! htransport
      _ = (packedFold (preW ++ qW :: tailW)).2
            ⟨(preW.map Sigma.fst).sum + i.val, hbound⟩ := by
                apply congrArg (packedFold (preW ++ qW :: tailW)).2
                apply fin_eq_of_val_eq
                exact hjVal
  rw [htransport']
  have hqletter := markedPiecePackedWord_letter M hm Q.1 Q.2 i
  simpa [qW, attachedPiecePackedWord] using hfold.trans hqletter

end

/-! ### Recovering the ordered pieces -/

section

theorem subtype_value_prefix_decompose
    {α : Type} {G : List α}
    {A : List {x // x ∈ G}}
    {pre : List α} {P : α} {tail : List α}
    (hvals : A.map Subtype.val = pre ++ P :: tail) :
    ∃ (Apre : List {x // x ∈ G})
      (Q : {x // x ∈ G}) (Atail : List {x // x ∈ G}),
      A = Apre ++ Q :: Atail ∧
        Apre.map Subtype.val = pre ∧ Q.val = P := by
  induction pre generalizing A with
  | nil =>
      cases A with
      | nil =>
          simp at hvals
      | cons a rest =>
          have hvals' : a.val :: rest.map Subtype.val = P :: tail := by
            simpa using hvals
          have ha : a.val = P := (List.cons.inj hvals').1
          refine ⟨[], a, rest, ?_, ?_, ha⟩
          · simp
          · rfl
  | cons x pre ih =>
      cases A with
      | nil =>
          simp at hvals
      | cons a rest =>
          have hvals' : a.val :: rest.map Subtype.val =
              x :: (pre ++ P :: tail) := by
            simpa using hvals
          have ha : a.val = x := (List.cons.inj hvals').1
          have hrest : rest.map Subtype.val = pre ++ P :: tail :=
            (List.cons.inj hvals').2
          obtain ⟨Apre, Q, Atail, hA, hpre, hQ⟩ := ih hrest
          refine ⟨a :: Apre, Q, Atail, ?_, ?_, hQ⟩
          · rw [hA]
            simp
          · change a.val :: Apre.map Subtype.val = x :: pre
            rw [ha, hpre]

theorem orderedPieceWordFold_geometry_prefix_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {pre : List GeometryPiece} {P : GeometryPiece} {tail : List GeometryPiece}
    (hlist : orderedGeometryPieces n m M.selected = pre ++ P :: tail)
    (i : Fin (P.stop - P.start))
    (j : Fin (orderedPieceWordFold M hm).1)
    (hj : j.val =
      (pre.map (fun R => R.stop - R.start)).sum + i.val) :
    (orderedPieceWordFold M hm).2 j =
      M.word ⟨P.start + i.val, by
        have hP := orderedGeometryPieces_mem
          (show P ∈ orderedGeometryPieces n m M.selected by
            rw [hlist]
            simp)
        have hv := marked_geometryPiece_valid M hm P hP
        omega⟩ := by
  let G := orderedGeometryPieces n m M.selected
  have hattach :
      (G.attach.map Subtype.val) = pre ++ P :: tail := by
    have h0 : G.attach.map Subtype.val = G :=
      by simp
    exact h0.trans hlist
  obtain ⟨A, Q, Atail, hA, hpre, hQ⟩ :=
    subtype_value_prefix_decompose hattach
  have hoff :
      (A.map (fun R => R.1.stop - R.1.start)).sum =
        (pre.map (fun R => R.stop - R.start)).sum := by
    rw [← hpre]
    rw [List.map_map]
    rfl
  let iQ : Fin (Q.1.stop - Q.1.start) :=
    ⟨i.val, by simp [hQ]⟩
  have hprefix := orderedPieceWordFold_attached_prefix_letter M hm
    hA iQ j (by rw [hoff]; exact hj)
  simpa [hQ, iQ] using hprefix

end

/-! ### Recovering the original word -/

section

open scoped BigOperators

def orderedGeometryPieceLength (P : GeometryPiece) : ℕ := P.stop - P.start

def orderedGeometryPieceContact (P Q : GeometryPiece) : Prop := P.stop = Q.start

theorem orderedGeometryPieces_adjacent_stop_eq_start_of_adj
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hab : AdjacentInList (orderedGeometryPieces n m M.selected) P Q) :
    P.stop = Q.start := by
  apply orderedGeometryPieces_adjacent_stop_eq_start M hm hab
  intro hEq
  rcases hab with ⟨xs, ys, hlist⟩
  have hnodup := orderedGeometryPieces_nodup M hm
  rw [hlist] at hnodup
  subst Q
  have hpair := (List.nodup_append.mp hnodup).2.1
  have hmem : P ∈ P :: ys := by simp
  exact (List.nodup_cons.mp hpair).1 hmem

/- A contiguous segment of the actual ordered list has endpoint contacts at
every consecutive pair. The prefix tracks the position of the segment. -/
theorem contiguous_orderedGeometryPieces_chain
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {before segment after : List GeometryPiece}
    (hlist : orderedGeometryPieces n m M.selected =
      before ++ segment ++ after) :
    List.IsChain orderedGeometryPieceContact segment := by
  induction segment generalizing before with
  | nil =>
      exact List.IsChain.nil
  | cons R rest ih =>
      cases rest with
      | nil =>
          exact List.IsChain.singleton R
      | cons S rest =>
          have hAdj :
              AdjacentInList (orderedGeometryPieces n m M.selected) R S := by
            refine ⟨before, rest ++ after, ?_⟩
            simpa [List.append_assoc] using hlist
          have hRel : orderedGeometryPieceContact R S :=
            orderedGeometryPieces_adjacent_stop_eq_start_of_adj M hm hAdj
          have hTail : List.IsChain orderedGeometryPieceContact (S :: rest) := by
            apply ih (before := before ++ [R])
            simpa [List.append_assoc] using hlist
          exact List.IsChain.cons_cons hRel hTail

/- Telescoping along a chain of actual endpoint contacts.  The first piece
may start at an arbitrary base; the proof uses the literal half-open lengths
`stop - start`. -/
theorem orderedGeometryPieces_chain_length_to_start
    {base : ℕ} {R P : GeometryPiece} {mid : List GeometryPiece}
    (hchain : List.IsChain orderedGeometryPieceContact (R :: mid ++ [P]))
    (hvalid : ∀ Q ∈ R :: mid ++ [P], Q.start ≤ Q.stop)
    (hbase : R.start = base) :
    ((R :: mid).map orderedGeometryPieceLength).sum + base = P.start := by
  induction mid generalizing R base with
  | nil =>
      have hRel : orderedGeometryPieceContact R P := by
        have h := List.IsChain.rel hchain
        simpa [orderedGeometryPieceContact] using h
      dsimp [orderedGeometryPieceContact] at hRel
      have hRvalid : R.start ≤ R.stop := hvalid R (by simp)
      have hlen : R.stop - R.start + base = R.stop := by
        omega
      simpa [orderedGeometryPieceLength] using (show
        R.stop - R.start + base = P.start by omega)
  | cons S mid ih =>
      have hRel : orderedGeometryPieceContact R S := by
        have h := List.IsChain.rel hchain
        simpa [List.append_assoc, orderedGeometryPieceContact] using h
      dsimp [orderedGeometryPieceContact] at hRel
      have hTail : List.IsChain orderedGeometryPieceContact (S :: mid ++ [P]) := by
        have h := List.IsChain.tail hchain
        simpa [List.append_assoc] using h
      have hSvalid : ∀ Q ∈ S :: mid ++ [P], Q.start ≤ Q.stop := by
        intro Q hQ
        apply hvalid Q
        apply List.mem_append.mpr
        rcases List.mem_append.mp hQ with hQsm | hQP
        · exact Or.inl (List.mem_cons_of_mem R hQsm)
        · exact Or.inr hQP
      have hRest := ih (R := S) (base := S.start) hTail hSvalid rfl
      have hRvalid : R.start ≤ R.stop := hvalid R (by simp)
      simp only [List.map_cons, List.sum_cons] at hRest ⊢
      dsimp [orderedGeometryPieceLength] at hRest ⊢
      omega

/- The exact no-gap cumulative-start identity for any real prefix of the
ordered physical piece list. -/
theorem orderedGeometryPieces_prefix_length_eq_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n)
    {pre : List GeometryPiece} {P : GeometryPiece} {tail : List GeometryPiece}
    (hlist : orderedGeometryPieces n m M.selected = pre ++ P :: tail) :
    (pre.map orderedGeometryPieceLength).sum = P.start := by
  cases pre with
  | nil =>
      have hHead := marked_orderedGeometryPieces_head_start_zero M hm hn
      rcases hHead with ⟨H, rest, hHeadList, hHStart⟩
      have hEq : H :: rest = P :: tail := by
        calc
          H :: rest = orderedGeometryPieces n m M.selected := hHeadList.symm
          _ = [] ++ P :: tail := hlist
          _ = P :: tail := by simp
      have hHP : H = P := (List.cons.inj hEq).1
      have hPStart : P.start = 0 := by simpa [hHP] using hHStart
      simpa using hPStart.symm
  | cons R mid =>
      have hHead := marked_orderedGeometryPieces_head_start_zero M hm hn
      rcases hHead with ⟨H, rest, hHeadList, hHStart⟩
      have hEq : H :: rest = R :: (mid ++ P :: tail) := by
        calc
          H :: rest = orderedGeometryPieces n m M.selected := hHeadList.symm
          _ = R :: (mid ++ P :: tail) := by
            simpa [List.append_assoc] using hlist
      have hHR : H = R := (List.cons.inj hEq).1
      have hRStart : R.start = 0 := by
        simpa [hHR] using hHStart
      have hChain :
          List.IsChain orderedGeometryPieceContact (R :: mid ++ [P]) := by
        apply contiguous_orderedGeometryPieces_chain M hm
          (before := []) (after := tail)
        simpa [List.append_assoc] using hlist
      have hvalid : ∀ Q ∈ R :: mid ++ [P], Q.start ≤ Q.stop := by
        intro Q hQ
        have hQG : Q ∈ orderedGeometryPieces n m M.selected := by
          rw [hlist]
          apply List.mem_append.mpr
          rcases List.mem_append.mp hQ with hQrm | hQP
          · exact Or.inl hQrm
          · have hQP' : Q = P := by simpa using hQP
            exact Or.inr (by simp [hQP'])
        exact Nat.le_of_lt
          (marked_geometryPiece_valid M hm Q
            (orderedGeometryPieces_mem hQG)).1
      have hTel := orderedGeometryPieces_chain_length_to_start
        (R := R) (P := P) (mid := mid) hChain hvalid
          (by simpa using hRStart)
      simpa [orderedGeometryPieceLength] using hTel

/- Pointwise literal reconstruction of the host word.  The fold index is
transported only by the proved equality of physical total lengths. -/
theorem orderedPieceWordFold_host_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n)
    (p : Fin n) :
    (orderedPieceWordFold M hm).2
        ⟨p.val, by
          rw [orderedPieceWordFold_length_eq_host M hm]
          exact p.isLt⟩ = M.word p := by
  rcases marked_orderedGeometryPieces_cover_unique M hm p with
    ⟨P, hP, hunique⟩
  rcases (List.mem_iff_append.mp hP.1) with ⟨pre, tail, hlist⟩
  have hprefix := orderedGeometryPieces_prefix_length_eq_start M hm hn hlist
  have hcov := hP.2
  rcases hcov with ⟨hstart, hstop⟩
  let i : Fin (P.stop - P.start) :=
    ⟨p.val - P.start, by
      omega⟩
  let j : Fin (orderedPieceWordFold M hm).1 :=
    ⟨p.val, by
      rw [orderedPieceWordFold_length_eq_host M hm]
      exact p.isLt⟩
  have hj : j.val =
        (pre.map orderedGeometryPieceLength).sum + i.val := by
    dsimp [j, i]
    rw [hprefix]
    omega
  have hletter := orderedPieceWordFold_geometry_prefix_letter M hm hlist i j hj
  have hidx : P.start + i.val = p.val := by
    dsimp [i]
    omega
  have hword :
      M.word ⟨P.start + i.val, by
        have hv := marked_geometryPiece_valid M hm P
          (orderedGeometryPieces_mem hP.1)
        omega⟩ = M.word p := by
    apply congrArg M.word
    apply Fin.ext
    exact hidx
  exact hletter.trans hword

theorem orderedPieceWordFold_host_word
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n) :
    (fun p : Fin n =>
      (orderedPieceWordFold M hm).2
        ⟨p.val, by
          rw [orderedPieceWordFold_length_eq_host M hm]
          exact p.isLt⟩) = M.word := by
  funext p
  exact orderedPieceWordFold_host_letter M hm hn p

end

/-! ### Piece Classification -/

section

theorem orderedGeometryPieces_mem_singleton_or_component
    {m n d : ℕ} (M : MarkedWord m n d) (_hm : 0 < m)
    {P : GeometryPiece}
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    (∃ p ∈ uncoveredPositions n m M.selected,
      P = singletonGeometryPiece p) ∨
    (∃ C : {C : Finset ℕ // C ∈ selectedComponents m M.selected},
      P = componentGeometryPiece m C) := by
  apply (mem_geometryPieces_iff P).mp
  exact orderedGeometryPieces_mem hP

end

/-! ### Singleton and cluster factors -/

section

inductive MarkedFactor {m n d : ℕ} (M : MarkedWord m n d) where
  | singleton (p : Fin n) (hp : p ∈ uncoveredPositions n m M.selected)
  | component
      (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected})
  deriving DecidableEq

def MarkedFactor.geometry {m n d : ℕ} {M : MarkedWord m n d} :
    MarkedFactor M → GeometryPiece
  | .singleton p _ => singletonGeometryPiece p
  | .component C => componentGeometryPiece m C

theorem exists_markedFactor_geometry
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    ∃ F : MarkedFactor M, F.geometry = P := by
  rcases orderedGeometryPieces_mem_singleton_or_component M hm hP with
    ⟨p, hp, hpiece⟩ | ⟨C, hpiece⟩
  · exact ⟨.singleton p hp, by simpa [MarkedFactor.geometry] using hpiece.symm⟩
  · exact ⟨.component C, by simpa [MarkedFactor.geometry] using hpiece.symm⟩

noncomputable def markedFactorOfGeometry
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) : MarkedFactor M :=
  Classical.choose (exists_markedFactor_geometry M hm P hP)

theorem markedFactorOfGeometry_geometry
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    (markedFactorOfGeometry M hm P hP).geometry = P := by
  exact Classical.choose_spec (exists_markedFactor_geometry M hm P hP)

noncomputable def orderedMarkedFactors
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    List (MarkedFactor M) :=
  (orderedGeometryPieces n m M.selected).attach.map
    (fun P => markedFactorOfGeometry M hm P.1 P.2)

theorem orderedMarkedFactors_geometry_map
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedMarkedFactors M hm).map MarkedFactor.geometry =
      orderedGeometryPieces n m M.selected := by
  classical
  unfold orderedMarkedFactors
  rw [List.map_map]
  calc
    List.map
        (MarkedFactor.geometry ∘ fun P =>
          markedFactorOfGeometry M hm P.1 P.2)
        (orderedGeometryPieces n m M.selected).attach =
      List.map (fun P : {P // P ∈ orderedGeometryPieces n m M.selected} =>
        P.1) (orderedGeometryPieces n m M.selected).attach := by
          apply List.map_congr_left
          intro P hP
          exact markedFactorOfGeometry_geometry M hm P.1 P.2
    _ = orderedGeometryPieces n m M.selected := by
      simp

theorem orderedMarkedFactors_selectedStarts_union
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedMarkedFactors M hm).toFinset.biUnion
        (fun F => F.geometry.selectedStarts) = M.selected := by
  classical
  have hgeom := orderedMarkedFactors_geometry_map M hm
  have hselected := marked_orderedGeometryPieces_selectedStarts_union M hm
  ext i
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨F, hF, hiF⟩
    have hFlist : F ∈ orderedMarkedFactors M hm :=
      List.mem_toFinset.mp hF
    have hPList : F.geometry ∈
        orderedGeometryPieces n m M.selected := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨F, hFlist, rfl⟩
    have hi' : i ∈
        (orderedGeometryPieces n m M.selected).toFinset.biUnion
          GeometryPiece.selectedStarts :=
      Finset.mem_biUnion.mpr
        ⟨F.geometry, List.mem_toFinset.mpr hPList, hiF⟩
    exact hselected ▸ hi'
  · intro hi
    have hi' : i ∈
        (orderedGeometryPieces n m M.selected).toFinset.biUnion
          GeometryPiece.selectedStarts := hselected.symm ▸ hi
    rcases Finset.mem_biUnion.mp hi' with ⟨P, hP, hiP⟩
    have hPList : P ∈ orderedGeometryPieces n m M.selected :=
      List.mem_toFinset.mp hP
    have hPMap : P ∈ (orderedMarkedFactors M hm).map
        MarkedFactor.geometry := by
      rw [hgeom]
      exact hPList
    rcases List.mem_map.mp hPMap with ⟨F, hF, hFP⟩
    exact Finset.mem_biUnion.mpr
      ⟨F, List.mem_toFinset.mpr hF, hFP ▸ hiP⟩

end

/-! ### Local words on marked components -/

section

def MarkedFactorWord {m n d : ℕ} (M : MarkedWord m n d) :=
  MarkedFactor M × PackedWord d

noncomputable def orderedMarkedFactorWords
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    List (MarkedFactorWord M) :=
  (orderedGeometryPieces n m M.selected).attach.map fun P =>
    (markedFactorOfGeometry M hm P.1 P.2,
      markedPiecePackedWord M hm P.1 P.2)

theorem orderedMarkedFactorWords_factors
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedMarkedFactorWords M hm).map Prod.fst =
      orderedMarkedFactors M hm := by
  unfold orderedMarkedFactorWords orderedMarkedFactors
  calc
    List.map Prod.fst
        (List.map
          (fun P => (markedFactorOfGeometry M hm P.1 P.2,
            markedPiecePackedWord M hm P.1 P.2))
          (orderedGeometryPieces n m M.selected).attach) =
      List.map
        (Prod.fst ∘ fun P => (markedFactorOfGeometry M hm P.1 P.2,
          markedPiecePackedWord M hm P.1 P.2))
        (orderedGeometryPieces n m M.selected).attach := List.map_map
    _ = List.map
        (fun P => markedFactorOfGeometry M hm P.1 P.2)
        (orderedGeometryPieces n m M.selected).attach := by
      apply List.map_congr_left
      intro P hP
      rfl

theorem orderedMarkedFactorWords_words
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedMarkedFactorWords M hm).map Prod.snd =
      orderedPiecePackedWords M hm := by
  unfold orderedMarkedFactorWords orderedPiecePackedWords
  calc
    List.map Prod.snd
        (List.map
          (fun P => (markedFactorOfGeometry M hm P.1 P.2,
            markedPiecePackedWord M hm P.1 P.2))
          (orderedGeometryPieces n m M.selected).attach) =
      List.map
        (Prod.snd ∘ fun P => (markedFactorOfGeometry M hm P.1 P.2,
          markedPiecePackedWord M hm P.1 P.2))
        (orderedGeometryPieces n m M.selected).attach := List.map_map
    _ = List.map
        (fun P => markedPiecePackedWord M hm P.1 P.2)
        (orderedGeometryPieces n m M.selected).attach := by
      apply List.map_congr_left
      intro P hP
      rfl

noncomputable def orderedMarkedFactorWordFold
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) : PackedWord d :=
  packedFold ((orderedMarkedFactorWords M hm).map Prod.snd)

theorem orderedMarkedFactorWordFold_eq_pieceFold
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    orderedMarkedFactorWordFold M hm = orderedPieceWordFold M hm := by
  unfold orderedMarkedFactorWordFold orderedPieceWordFold
  rw [orderedMarkedFactorWords_words M hm]

theorem orderedMarkedFactorWordFold_length_eq_host
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (orderedMarkedFactorWordFold M hm).1 = n := by
  rw [orderedMarkedFactorWordFold_eq_pieceFold M hm]
  exact orderedPieceWordFold_length_eq_host M hm

theorem packedWord_pointwise_of_eq {d : ℕ} {u v : PackedWord d}
    (h : u = v) (i : ℕ) (hu : i < u.1) (hv : i < v.1) :
    u.2 ⟨i, hu⟩ = v.2 ⟨i, hv⟩ := by
  cases h
  rfl

theorem orderedMarkedFactorWordFold_host_letter
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (hn : 0 < n) (p : Fin n) :
    (orderedMarkedFactorWordFold M hm).2
        ⟨p.val, by
          rw [orderedMarkedFactorWordFold_length_eq_host M hm]
          exact p.isLt⟩ = M.word p := by
  have heq := orderedMarkedFactorWordFold_eq_pieceFold M hm
  have hu : p.val < (orderedMarkedFactorWordFold M hm).1 := by
    rw [orderedMarkedFactorWordFold_length_eq_host M hm]
    exact p.isLt
  have hv : p.val < (orderedPieceWordFold M hm).1 := by
    rw [orderedPieceWordFold_length_eq_host M hm]
    exact p.isLt
  have htransport := packedWord_pointwise_of_eq heq p.val hu hv
  exact htransport.trans (orderedPieceWordFold_host_letter M hm hn p)

theorem orderedMarkedFactorWordFold_host_word
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (hn : 0 < n) :
    (fun p : Fin n =>
      (orderedMarkedFactorWordFold M hm).2
        ⟨p.val, by
          rw [orderedMarkedFactorWordFold_length_eq_host M hm]
          exact p.isLt⟩) = M.word := by
  funext p
  exact orderedMarkedFactorWordFold_host_letter M hm hn p

end

/-! ### Local Factor -/

section

inductive LocalFactor (d : ℕ) {m : ℕ} (σ : Pattern m) where
  | singleton (letter : Fin d)
  | cluster (N : ℕ) (starts : Finset ℕ)
      (hstarts : ClusterStarts m N starts)
      (word : Word N d)
      (selected_occurs : ∀ i ∈ starts, OccurrenceAt σ word i)

def LocalFactor.length {m d : ℕ} {σ : Pattern m} :
    LocalFactor d σ → ℕ
  | .singleton _ => 1
  | .cluster N _ _ _ _ => N

def LocalFactor.word {m d : ℕ} {σ : Pattern m} :
    (F : LocalFactor d σ) → Word F.length d
  | .singleton letter => fun _ => letter
  | .cluster _ _ _ word _ => word

def LocalFactor.selected {m d : ℕ} {σ : Pattern m} :
    LocalFactor d σ → Finset ℕ
  | .singleton _ => ∅
  | .cluster _ starts _ _ _ => starts

def LocalFactor.packedWord {m d : ℕ} {σ : Pattern m}
    (F : LocalFactor d σ) : PackedWord d := ⟨F.length, F.word⟩

theorem LocalFactor.selected_occurs {m d : ℕ} {σ : Pattern m}
    (F : LocalFactor d σ) :
    ∀ i ∈ F.selected, OccurrenceAt σ F.word i := by
  cases F with
  | singleton letter => simp [LocalFactor.selected]
  | cluster N starts hstarts word hocc =>
      exact hocc

theorem LocalFactor.selected_subset_occurrenceStarts
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ) :
    F.selected ⊆ occurrenceStarts σ F.word := by
  intro i hi
  exact (mem_occurrenceStarts_iff σ F.word).mpr
    (F.selected_occurs i hi)

noncomputable def localFactorOfMarkedFactor
    {m n d : ℕ} (M : MarkedWord m n d) :
    MarkedFactor M → LocalFactor d M.pattern
  | .singleton p _ => .singleton (M.word p)
  | .component C =>
      .cluster
        (componentLength m C.val (selectedComponent_nonempty C.property))
        (localComponentStarts C.val (selectedComponent_nonempty C.property))
        (component_local_clusterStarts C.property)
        (componentSlice m C.val (selectedComponent_nonempty C.property)
          (markedComponent_bound M C.property) M.word)
        (markedComponent_local_occurrences M C.property)

theorem localFactorOfMarkedFactor_selected_singleton
    {m n d : ℕ} (M : MarkedWord m n d)
    (p : Fin n) (hp : p ∈ uncoveredPositions n m M.selected) :
    (localFactorOfMarkedFactor M (.singleton p hp)).selected = ∅ := rfl

theorem localFactorOfMarkedFactor_selected_component
    {m n d : ℕ} (M : MarkedWord m n d)
    (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected}) :
    (localFactorOfMarkedFactor M (.component C)).selected =
      localComponentStarts C.val (selectedComponent_nonempty C.property) := rfl

theorem localFactorOfMarkedFactor_component_clusterStarts
    {m n d : ℕ} (M : MarkedWord m n d)
    (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected}) :
    ClusterStarts m
      (localFactorOfMarkedFactor M (.component C)).length
      (localFactorOfMarkedFactor M (.component C)).selected := by
  exact component_local_clusterStarts C.property

end

/-! ### Local Factor Sequence -/

section

def shiftStarts (offset : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun i => offset + i)

def localFactorSequenceSelected {m d : ℕ} {σ : Pattern m} :
    List (LocalFactor d σ) → Finset ℕ
  | [] => ∅
  | F :: Fs => F.selected ∪ shiftStarts F.length
      (localFactorSequenceSelected Fs)

noncomputable def localFactorSequenceFold {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) : PackedWord d :=
  packedFold (Fs.map LocalFactor.packedWord)

theorem localFactorSequenceFold_length {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    (localFactorSequenceFold Fs).1 = (Fs.map LocalFactor.length).sum := by
  unfold localFactorSequenceFold
  rw [packedFold_length]
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      simp only [List.map_cons, List.sum_cons]
      change F.length +
          (List.map Sigma.fst (List.map LocalFactor.packedWord Fs)).sum =
        F.length + (List.map LocalFactor.length Fs).sum
      exact congrArg (fun x => F.length + x) ih

theorem occurrenceAt_appendWord_left
    {m a b d : ℕ} (σ : Pattern m) (u : Word a d) (v : Word b d)
    (i : ℕ) (hi : OccurrenceAt σ u i) :
    OccurrenceAt σ (appendWord u v) i := by
  rcases hi with ⟨hibound, hicmp⟩
  refine ⟨by omega, ?_⟩
  intro x y
  have hx : i + x.val < a := by omega
  have hy : i + y.val < a := by omega
  simpa [appendWord, hx, hy] using hicmp x y

theorem occurrenceAt_appendWord_right
    {m a b d : ℕ} (σ : Pattern m) (u : Word a d) (v : Word b d)
    (i : ℕ) (hi : OccurrenceAt σ v i) :
    OccurrenceAt σ (appendWord u v) (a + i) := by
  rcases hi with ⟨hibound, hicmp⟩
  refine ⟨by omega, ?_⟩
  intro x y
  have hxbound : i + x.val < b := by omega
  have hybound : i + y.val < b := by omega
  have hxval : a + i + x.val = a + (i + x.val) := by omega
  have hyval : a + i + y.val = a + (i + y.val) := by omega
  change
    (appendWord u v ⟨a + i + x.val, by omega⟩ <
      appendWord u v ⟨a + i + y.val, by omega⟩) ↔ σ x < σ y
  rw [show (⟨a + i + x.val, by omega⟩ : Fin (a + b)) =
      ⟨a + (i + x.val), by omega⟩ from Fin.ext hxval]
  rw [show (⟨a + i + y.val, by omega⟩ : Fin (a + b)) =
      ⟨a + (i + y.val), by omega⟩ from Fin.ext hyval]
  rw [appendWord_right u v ⟨i + x.val, hxbound⟩]
  rw [appendWord_right u v ⟨i + y.val, hybound⟩]
  exact hicmp x y

theorem localFactorSequenceSelected_occurs
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    ∀ i ∈ localFactorSequenceSelected Fs,
      OccurrenceAt σ (localFactorSequenceFold Fs).2 i := by
  induction Fs with
  | nil =>
      intro i hi
      simp [localFactorSequenceSelected] at hi
  | cons F Fs ih =>
      intro i hi
      simp only [localFactorSequenceSelected, Finset.mem_union] at hi
      change OccurrenceAt σ
        (appendWord F.word (localFactorSequenceFold Fs).2) i
      rcases hi with hiHead | hiTail
      · exact occurrenceAt_appendWord_left σ F.word
          (localFactorSequenceFold Fs).2 i
          (F.selected_occurs i hiHead)
      · rcases Finset.mem_image.mp hiTail with ⟨j, hj, hij⟩
        have hjocc := ih j hj
        have hright := occurrenceAt_appendWord_right σ F.word
          (localFactorSequenceFold Fs).2 j hjocc
        simpa [shiftStarts] using hij ▸ hright

theorem localFactorSequenceSelected_subset_occurrenceStarts
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    localFactorSequenceSelected Fs ⊆
      occurrenceStarts σ (localFactorSequenceFold Fs).2 := by
  intro i hi
  exact (mem_occurrenceStarts_iff σ (localFactorSequenceFold Fs).2).mpr
    (localFactorSequenceSelected_occurs Fs i hi)

theorem mem_localFactorSequenceSelected_iff
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ)) (i : ℕ) :
    i ∈ localFactorSequenceSelected Fs ↔
      ∃ pre F tail, Fs = pre ++ F :: tail ∧
        ∃ j ∈ F.selected,
          i = (pre.map LocalFactor.length).sum + j := by
  induction Fs generalizing i with
  | nil => simp [localFactorSequenceSelected]
  | cons F Fs ih =>
      constructor
      · intro hi
        simp only [localFactorSequenceSelected, Finset.mem_union] at hi
        rcases hi with hi | hi
        · exact ⟨[], F, Fs, by simp, i, hi, by simp⟩
        · rcases Finset.mem_image.mp hi with ⟨k, hk, hik⟩
          rcases (ih k).mp hk with ⟨pre, G, tail, hlist, j, hj, hkj⟩
          refine ⟨F :: pre, G, tail, ?_, j, hj, ?_⟩
          · simp [hlist]
          · simp only [List.map_cons, List.sum_cons]
            omega
      · rintro ⟨pre, G, tail, hlist, j, hj, hij⟩
        cases pre with
        | nil =>
            simp only [List.nil_append] at hlist
            have hFG : F = G := (List.cons.inj hlist).1
            subst G
            have hji : j = i := by simpa using hij.symm
            subst i
            simp [localFactorSequenceSelected, hj]
        | cons H pre =>
            simp only [List.cons_append] at hlist
            have hFH : F = H := (List.cons.inj hlist).1
            have htail : Fs = pre ++ G :: tail :=
              (List.cons.inj hlist).2
            subst H
            have hk : (pre.map LocalFactor.length).sum + j ∈
                localFactorSequenceSelected Fs :=
              (ih _).mpr ⟨pre, G, tail, htail, j, hj, rfl⟩
            apply Finset.mem_union.mpr
            apply Or.inr
            apply Finset.mem_image.mpr
            refine ⟨(pre.map LocalFactor.length).sum + j, hk, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hij
            omega

theorem mem_localFactorSequenceSelected_map_iff
    {α : Type} {m d : ℕ} {σ : Pattern m}
    (toLocal : α → LocalFactor d σ) (L : List α) (i : ℕ) :
    i ∈ localFactorSequenceSelected (L.map toLocal) ↔
      ∃ pre a tail, L = pre ++ a :: tail ∧
        ∃ j ∈ (toLocal a).selected,
          i = (pre.map (fun x => (toLocal x).length)).sum + j := by
  induction L generalizing i with
  | nil => simp [localFactorSequenceSelected]
  | cons a L ih =>
      constructor
      · intro hi
        simp only [List.map_cons, localFactorSequenceSelected,
          Finset.mem_union] at hi
        rcases hi with hi | hi
        · exact ⟨[], a, L, by simp, i, hi, by simp⟩
        · rcases Finset.mem_image.mp hi with ⟨k, hk, hik⟩
          rcases (ih k).mp hk with ⟨pre, b, tail, hlist, j, hj, hkj⟩
          refine ⟨a :: pre, b, tail, ?_, j, hj, ?_⟩
          · simp [hlist]
          · simp only [List.map_cons, List.sum_cons]
            omega
      · rintro ⟨pre, b, tail, hlist, j, hj, hij⟩
        cases pre with
        | nil =>
            simp only [List.nil_append] at hlist
            have hab : a = b := (List.cons.inj hlist).1
            subst b
            have hji : j = i := by simpa using hij.symm
            subst i
            simp [localFactorSequenceSelected, hj]
        | cons c pre =>
            simp only [List.cons_append] at hlist
            have hac : a = c := (List.cons.inj hlist).1
            have htail : L = pre ++ b :: tail :=
              (List.cons.inj hlist).2
            subst c
            have hk : (pre.map (fun x => (toLocal x).length)).sum + j ∈
                localFactorSequenceSelected (L.map toLocal) :=
              (ih _).mpr ⟨pre, b, tail, htail, j, hj, rfl⟩
            apply Finset.mem_union.mpr
            apply Or.inr
            apply Finset.mem_image.mpr
            refine ⟨(pre.map (fun x => (toLocal x).length)).sum + j,
              hk, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hij
            omega

noncomputable def markedWordOfLocalFactorSequence
    {m d : ℕ} (σ : Pattern m) (Fs : List (LocalFactor d σ)) :
    MarkedWord m (localFactorSequenceFold Fs).1 d :=
  ⟨σ, (localFactorSequenceFold Fs).2,
    localFactorSequenceSelected Fs,
    localFactorSequenceSelected_subset_occurrenceStarts Fs⟩

end

/-! ### Local Factor Round Trip -/

section

theorem packedWord_ext {d : ℕ} (u v : PackedWord d)
    (hlen : u.1 = v.1)
    (hword : ∀ i : Fin u.1,
      u.2 i = v.2 ⟨i.val, by simpa [hlen] using i.isLt⟩) : u = v := by
  rcases u with ⟨a, u⟩
  rcases v with ⟨b, v⟩
  dsimp at hlen
  subst b
  apply Sigma.ext_iff.mpr
  refine ⟨rfl, ?_⟩
  apply heq_iff_eq.mpr
  funext i
  simpa using hword i

theorem markedPiecePackedWord_congr
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ orderedGeometryPieces n m M.selected)
    (hQ : Q ∈ orderedGeometryPieces n m M.selected)
    (hPQ : P = Q) :
    markedPiecePackedWord M hm P hP =
      markedPiecePackedWord M hm Q hQ := by
  subst Q
  rfl

theorem markedFactor_geometry_mem_ordered
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (F : MarkedFactor M) :
    F.geometry ∈ orderedGeometryPieces n m M.selected := by
  apply marked_orderedGeometryPieces_complete M hm
  cases F with
  | singleton p hp =>
      exact (mem_geometryPieces_iff _).mpr (Or.inl ⟨p, hp, rfl⟩)
  | component C =>
      exact (mem_geometryPieces_iff _).mpr (Or.inr ⟨C, rfl⟩)

theorem localFactorOfMarkedFactor_packedWord
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (F : MarkedFactor M) :
    (localFactorOfMarkedFactor M F).packedWord =
      markedPiecePackedWord M hm F.geometry
        (markedFactor_geometry_mem_ordered M hm F) := by
  cases F with
  | singleton p hp =>
      have hlen :
          (localFactorOfMarkedFactor M (.singleton p hp)).packedWord.1 =
            (markedPiecePackedWord M hm
              (MarkedFactor.singleton p hp).geometry
              (markedFactor_geometry_mem_ordered M hm (.singleton p hp))).1 := by
        simp [localFactorOfMarkedFactor, LocalFactor.packedWord,
          LocalFactor.length, MarkedFactor.geometry,
          singletonGeometryPiece, markedPiecePackedWord]
      apply packedWord_ext _ _ hlen
      intro q
      simp only [localFactorOfMarkedFactor, LocalFactor.packedWord,
        LocalFactor.word, LocalFactor.length, MarkedFactor.geometry,
        markedPiecePackedWord] at q ⊢
      have hv := marked_geometryPiece_valid M hm
        (singletonGeometryPiece p)
        (orderedGeometryPieces_mem
          (markedFactor_geometry_mem_ordered M hm (.singleton p hp)))
      let qR : Fin ((singletonGeometryPiece p).stop -
          (singletonGeometryPiece p).start) :=
        ⟨q.val, by simp [singletonGeometryPiece]⟩
      exact (singletonGeometryPieceSlice_eq M.word p hv.1 hv.2 qR).symm
  | component C =>
      have hminmax : C.val.min' (selectedComponent_nonempty C.property) ≤
          C.val.max' (selectedComponent_nonempty C.property) :=
        C.val.min'_le _ (C.val.max'_mem _)
      have hlen :
          (localFactorOfMarkedFactor M (.component C)).packedWord.1 =
            (markedPiecePackedWord M hm
              (MarkedFactor.component C).geometry
              (markedFactor_geometry_mem_ordered M hm (.component C))).1 := by
        simp only [localFactorOfMarkedFactor, LocalFactor.packedWord,
          LocalFactor.length, MarkedFactor.geometry,
          componentGeometryPiece, componentLength, markedPiecePackedWord]
        omega
      apply packedWord_ext _ _ hlen
      intro q
      simp only [localFactorOfMarkedFactor, LocalFactor.packedWord,
        LocalFactor.word, LocalFactor.length, MarkedFactor.geometry,
        markedPiecePackedWord] at q ⊢
      have hv := marked_geometryPiece_valid M hm
        (componentGeometryPiece m C)
        (orderedGeometryPieces_mem
          (markedFactor_geometry_mem_ordered M hm (.component C)))
      have hminmax' : C.val.min' (selectedComponent_nonempty C.property) ≤
          C.val.max' (selectedComponent_nonempty C.property) :=
        C.val.min'_le _ (C.val.max'_mem _)
      let qR : Fin ((componentGeometryPiece m C).stop -
          (componentGeometryPiece m C).start) :=
        ⟨q.val, by
          have hq := q.isLt
          simp only [componentLength] at hq
          simp only [componentGeometryPiece]
          omega⟩
      simpa [qR] using (componentGeometryPieceSlice_eq_componentSlice
        (C := C) (markedComponent_bound M C.property)
        M.word hv.1 hv.2 qR).symm

theorem localFactorOfMarkedFactor_length
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (F : MarkedFactor M) :
    (localFactorOfMarkedFactor M F).length =
      F.geometry.stop - F.geometry.start := by
  have h := congrArg Sigma.fst
    (localFactorOfMarkedFactor_packedWord M hm F)
  simpa [LocalFactor.packedWord, markedPiecePackedWord] using h

theorem localFactorOfMarkedFactor_selected_shift_eq
    {m n d : ℕ} (M : MarkedWord m n d) (F : MarkedFactor M) :
    shiftStarts F.geometry.start
        (localFactorOfMarkedFactor M F).selected =
      F.geometry.selectedStarts := by
  classical
  cases F with
  | singleton p hp =>
      simp [localFactorOfMarkedFactor, LocalFactor.selected,
        MarkedFactor.geometry, singletonGeometryPiece, shiftStarts]
  | component C =>
      simpa [localFactorOfMarkedFactor, LocalFactor.selected,
        MarkedFactor.geometry, componentGeometryPiece, shiftStarts,
        Nat.add_comm] using
        physical_localComponentStarts_eq C.val
          (selectedComponent_nonempty C.property)

theorem orderedMarkedFactors_prefix_length_eq_start
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n)
    {pre : List (MarkedFactor M)} {F : MarkedFactor M}
    {tail : List (MarkedFactor M)}
    (hlist : orderedMarkedFactors M hm = pre ++ F :: tail) :
    (pre.map (fun G => (localFactorOfMarkedFactor M G).length)).sum =
      F.geometry.start := by
  have hgeomList : orderedGeometryPieces n m M.selected =
      pre.map MarkedFactor.geometry ++ F.geometry ::
        tail.map MarkedFactor.geometry := by
    calc
      orderedGeometryPieces n m M.selected =
          (orderedMarkedFactors M hm).map MarkedFactor.geometry :=
        (orderedMarkedFactors_geometry_map M hm).symm
      _ = (pre ++ F :: tail).map MarkedFactor.geometry := by rw [hlist]
      _ = pre.map MarkedFactor.geometry ++ F.geometry ::
          tail.map MarkedFactor.geometry := by simp
  have hpref := orderedGeometryPieces_prefix_length_eq_start
    M hm hn hgeomList
  have hsum :
      (pre.map (fun G => (localFactorOfMarkedFactor M G).length)).sum =
      ((pre.map MarkedFactor.geometry).map
        orderedGeometryPieceLength).sum := by
    have hleft : pre.map
        (fun G => (localFactorOfMarkedFactor M G).length) =
        pre.map (orderedGeometryPieceLength ∘ MarkedFactor.geometry) := by
      apply List.map_congr_left
      intro G hG
      exact localFactorOfMarkedFactor_length M hm G
    have hright :
        (pre.map MarkedFactor.geometry).map orderedGeometryPieceLength =
        pre.map (orderedGeometryPieceLength ∘ MarkedFactor.geometry) :=
      List.map_map
    rw [hleft, hright]
  exact hsum.trans hpref

noncomputable def extractedLocalFactors
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    List (LocalFactor d M.pattern) :=
  (orderedMarkedFactors M hm).map (localFactorOfMarkedFactor M)

theorem extractedLocalFactors_packedWords
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (extractedLocalFactors M hm).map LocalFactor.packedWord =
      orderedPiecePackedWords M hm := by
  classical
  unfold extractedLocalFactors orderedMarkedFactors orderedPiecePackedWords
  let L := (orderedGeometryPieces n m M.selected).attach
  calc
    List.map LocalFactor.packedWord
        (List.map (localFactorOfMarkedFactor M)
          (List.map (fun P => markedFactorOfGeometry M hm P.1 P.2) L)) =
      List.map
        (LocalFactor.packedWord ∘ localFactorOfMarkedFactor M)
        (List.map (fun P => markedFactorOfGeometry M hm P.1 P.2) L) :=
          List.map_map
    _ = List.map
        ((LocalFactor.packedWord ∘ localFactorOfMarkedFactor M) ∘
          fun P => markedFactorOfGeometry M hm P.1 P.2) L :=
          List.map_map
    _ = List.map (fun P => markedPiecePackedWord M hm P.1 P.2)
        L := by
      apply List.map_congr_left
      intro P hP
      let F := markedFactorOfGeometry M hm P.1 P.2
      have hgeom : F.geometry = P.1 :=
        markedFactorOfGeometry_geometry M hm P.1 P.2
      have hword := localFactorOfMarkedFactor_packedWord M hm F
      exact hword.trans (markedPiecePackedWord_congr M hm
        (markedFactor_geometry_mem_ordered M hm F) P.2 hgeom)

theorem extractedLocalFactors_fold_eq
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    localFactorSequenceFold (extractedLocalFactors M hm) =
      orderedPieceWordFold M hm := by
  unfold localFactorSequenceFold orderedPieceWordFold
  rw [extractedLocalFactors_packedWords M hm]

theorem extractedLocalFactors_fold_length_eq_host
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (localFactorSequenceFold (extractedLocalFactors M hm)).1 = n := by
  rw [extractedLocalFactors_fold_eq M hm]
  exact orderedPieceWordFold_length_eq_host M hm

theorem extractedLocalFactors_fold_host_word
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n) :
    (fun p : Fin n =>
      (localFactorSequenceFold (extractedLocalFactors M hm)).2
        ⟨p.val, by
          rw [extractedLocalFactors_fold_length_eq_host M hm]
          exact p.isLt⟩) = M.word := by
  funext p
  have heq := extractedLocalFactors_fold_eq M hm
  have hu : p.val <
      (localFactorSequenceFold (extractedLocalFactors M hm)).1 := by
    rw [extractedLocalFactors_fold_length_eq_host M hm]
    exact p.isLt
  have hv : p.val < (orderedPieceWordFold M hm).1 := by
    rw [orderedPieceWordFold_length_eq_host M hm]
    exact p.isLt
  exact (packedWord_pointwise_of_eq heq p.val hu hv).trans
    (orderedPieceWordFold_host_letter M hm hn p)

theorem extractedLocalFactors_selected_eq
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n) :
    localFactorSequenceSelected (extractedLocalFactors M hm) = M.selected := by
  classical
  unfold extractedLocalFactors
  ext i
  constructor
  · intro hi
    rcases (mem_localFactorSequenceSelected_map_iff
      (localFactorOfMarkedFactor M) (orderedMarkedFactors M hm) i).mp hi with
      ⟨pre, F, tail, hlist, j, hj, hij⟩
    have hprefix := orderedMarkedFactors_prefix_length_eq_start
      M hm hn hlist
    have hshift : i ∈ shiftStarts F.geometry.start
        (localFactorOfMarkedFactor M F).selected := by
      apply Finset.mem_image.mpr
      refine ⟨j, hj, ?_⟩
      omega
    have hiGeom : i ∈ F.geometry.selectedStarts := by
      rw [← localFactorOfMarkedFactor_selected_shift_eq M F]
      exact hshift
    have hFlist : F ∈ orderedMarkedFactors M hm := by
      rw [hlist]
      simp
    have hiUnion : i ∈
        (orderedMarkedFactors M hm).toFinset.biUnion
          (fun G => G.geometry.selectedStarts) :=
      Finset.mem_biUnion.mpr
        ⟨F, List.mem_toFinset.mpr hFlist, hiGeom⟩
    exact orderedMarkedFactors_selectedStarts_union M hm ▸ hiUnion
  · intro hi
    have hiUnion : i ∈
        (orderedMarkedFactors M hm).toFinset.biUnion
          (fun G => G.geometry.selectedStarts) :=
      (orderedMarkedFactors_selectedStarts_union M hm).symm ▸ hi
    rcases Finset.mem_biUnion.mp hiUnion with ⟨F, hF, hiGeom⟩
    have hFlist : F ∈ orderedMarkedFactors M hm :=
      List.mem_toFinset.mp hF
    rcases List.mem_iff_append.mp hFlist with ⟨pre, tail, hlist⟩
    have hprefix := orderedMarkedFactors_prefix_length_eq_start
      M hm hn hlist
    have hshift : i ∈ shiftStarts F.geometry.start
        (localFactorOfMarkedFactor M F).selected := by
      rw [localFactorOfMarkedFactor_selected_shift_eq M F]
      exact hiGeom
    rcases Finset.mem_image.mp hshift with ⟨j, hj, hji⟩
    apply (mem_localFactorSequenceSelected_map_iff
      (localFactorOfMarkedFactor M) (orderedMarkedFactors M hm) i).mpr
    refine ⟨pre, F, tail, hlist, j, hj, ?_⟩
    omega

theorem marked_decomposition_roundTrip
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : 0 < n) :
    (localFactorSequenceFold (extractedLocalFactors M hm)).1 = n ∧
    (fun p : Fin n =>
      (localFactorSequenceFold (extractedLocalFactors M hm)).2
        ⟨p.val, by
          rw [extractedLocalFactors_fold_length_eq_host M hm]
          exact p.isLt⟩) = M.word ∧
    localFactorSequenceSelected (extractedLocalFactors M hm) = M.selected := by
  exact ⟨extractedLocalFactors_fold_length_eq_host M hm,
    extractedLocalFactors_fold_host_word M hm hn,
    extractedLocalFactors_selected_eq M hm hn⟩

theorem extractedLocalFactors_fold_host_word_zero
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : n = 0) :
    (fun p : Fin n =>
      (localFactorSequenceFold (extractedLocalFactors M hm)).2
        ⟨p.val, by
          rw [extractedLocalFactors_fold_length_eq_host M hm]
          exact p.isLt⟩) = M.word := by
  subst n
  funext p
  exact Fin.elim0 p

theorem extractedLocalFactors_selected_eq_zero
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) (hn : n = 0) :
    localFactorSequenceSelected (extractedLocalFactors M hm) = M.selected := by
  subst n
  have hfoldlen :
      (localFactorSequenceFold (extractedLocalFactors M hm)).1 = 0 :=
    extractedLocalFactors_fold_length_eq_host M hm
  have hshortFold :
      (localFactorSequenceFold (extractedLocalFactors M hm)).1 < m := by
    omega
  have hoccFold := occurrenceStarts_eq_empty_of_short M.pattern
    (localFactorSequenceFold (extractedLocalFactors M hm)).2 hshortFold
  have hleft : localFactorSequenceSelected (extractedLocalFactors M hm) = ∅ := by
    ext i
    constructor
    · intro hi
      have hiOcc := localFactorSequenceSelected_subset_occurrenceStarts
        (extractedLocalFactors M hm) hi
      rw [hoccFold] at hiOcc
      simp at hiOcc
    · intro hi
      simp at hi
  have hoccM : occurrenceStarts M.pattern M.word = ∅ :=
    occurrenceStarts_eq_empty_of_short M.pattern M.word hm
  have hright : M.selected = ∅ := by
    ext i
    constructor
    · intro hi
      have hiOcc := M.selected_occurs hi
      rw [hoccM] at hiOcc
      simp at hiOcc
    · intro hi
      simp at hi
  rw [hleft, hright]

theorem marked_decomposition_roundTrip_all
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (localFactorSequenceFold (extractedLocalFactors M hm)).1 = n ∧
    (fun p : Fin n =>
      (localFactorSequenceFold (extractedLocalFactors M hm)).2
        ⟨p.val, by
          rw [extractedLocalFactors_fold_length_eq_host M hm]
          exact p.isLt⟩) = M.word ∧
    localFactorSequenceSelected (extractedLocalFactors M hm) = M.selected := by
  by_cases hn : 0 < n
  · exact marked_decomposition_roundTrip M hm hn
  · have hn0 : n = 0 := by omega
    exact ⟨extractedLocalFactors_fold_length_eq_host M hm,
      extractedLocalFactors_fold_host_word_zero M hm hn0,
      extractedLocalFactors_selected_eq_zero M hm hn0⟩

end

/-! ### Compatibility -/

section

def SuffixPrefixOrderAgrees {m : ℕ} (σ : Pattern m) (shift : ℕ) : Prop :=
  shift < m ∧
  ∀ a b : Fin (m - shift),
    (σ ⟨shift + a.val, by omega⟩ < σ ⟨shift + b.val, by omega⟩ ↔
      σ ⟨a.val, by omega⟩ < σ ⟨b.val, by omega⟩)

theorem marked_overlap_suffix_prefix_agrees
    {m n d : ℕ} (M : MarkedWord m n d)
    {i j shift : ℕ} (hi : i ∈ M.selected) (hj : j ∈ M.selected)
    (hij : j = i + shift) (hshift : shift < m) :
    SuffixPrefixOrderAgrees M.pattern shift := by
  refine ⟨hshift, ?_⟩
  intro a b
  let oldA : Fin m := ⟨shift + a.val, by omega⟩
  let oldB : Fin m := ⟨shift + b.val, by omega⟩
  let newA : Fin m := ⟨a.val, by omega⟩
  let newB : Fin m := ⟨b.val, by omega⟩
  exact marked_shared_order_agrees M hi hj oldA oldB newA newB
    (by simp only [oldA, newA]; omega)
    (by simp only [oldB, newB]; omega)

theorem suffix_prefix_disagreement_cycle
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    {i shift : ℕ} (hi : i ∈ S) (hj : i + shift ∈ S)
    (hshift : shift < m)
    (a b : Fin (m - shift))
    (hold : σ ⟨shift + a.val, by omega⟩ <
      σ ⟨shift + b.val, by omega⟩)
    (hnewReverse : σ ⟨b.val, by omega⟩ < σ ⟨a.val, by omega⟩) :
    WindowPosetLess (n := n) σ S
      ⟨i + (shift + a.val), by have := hbound i hi; omega⟩
      ⟨i + (shift + a.val), by have := hbound i hi; omega⟩ := by
  let oldA : Fin m := ⟨shift + a.val, by omega⟩
  let oldB : Fin m := ⟨shift + b.val, by omega⟩
  let newA : Fin m := ⟨a.val, by omega⟩
  let newB : Fin m := ⟨b.val, by omega⟩
  exact disagreeing_shared_pair_cycle σ S hbound hi hj
    oldA oldB newA newB
    (by simp only [oldA, newA]; omega)
    (by simp only [oldB, newB]; omega) hold hnewReverse

theorem not_suffixPrefixOrderAgrees_has_reversed_pair
    {m : ℕ} (σ : Pattern m) {shift : ℕ} (hshift : shift < m)
    (hnot : ¬ SuffixPrefixOrderAgrees σ shift) :
    ∃ a b : Fin (m - shift),
      (σ ⟨shift + a.val, by omega⟩ < σ ⟨shift + b.val, by omega⟩ ∧
        σ ⟨b.val, by omega⟩ < σ ⟨a.val, by omega⟩) ∨
      (σ ⟨shift + b.val, by omega⟩ < σ ⟨shift + a.val, by omega⟩ ∧
        σ ⟨a.val, by omega⟩ < σ ⟨b.val, by omega⟩) := by
  have hfailure : ¬ ∀ a b : Fin (m - shift),
      (σ ⟨shift + a.val, by omega⟩ < σ ⟨shift + b.val, by omega⟩ ↔
        σ ⟨a.val, by omega⟩ < σ ⟨b.val, by omega⟩) := by
    intro h
    exact hnot ⟨hshift, h⟩
  push Not at hfailure
  rcases hfailure with ⟨a, b, hcase⟩
  refine ⟨a, b, ?_⟩
  rcases hcase with hcase | hcase
  · left
    refine ⟨hcase.1, ?_⟩
    have hab : a ≠ b := by
      intro heq
      subst b
      exact (lt_irrefl _ hcase.1)
    have hne : σ ⟨b.val, by omega⟩ ≠ σ ⟨a.val, by omega⟩ := by
      intro heq
      have heqFin : (⟨b.val, by omega⟩ : Fin m) =
          ⟨a.val, by omega⟩ := σ.injective heq
      exact hab (Fin.ext (by simpa using congrArg Fin.val heqFin)).symm
    exact lt_of_le_of_ne hcase.2 hne
  · right
    refine ⟨?_, hcase.2⟩
    have hab : a ≠ b := by
      intro heq
      subst b
      exact (lt_irrefl _ hcase.2)
    have hne : σ ⟨shift + b.val, by omega⟩ ≠
        σ ⟨shift + a.val, by omega⟩ := by
      intro heq
      have heqFin : (⟨shift + b.val, by omega⟩ : Fin m) =
          ⟨shift + a.val, by omega⟩ := σ.injective heq
      have hvals : shift + b.val = shift + a.val :=
        congrArg Fin.val heqFin
      have hba : b.val = a.val := Nat.add_left_cancel hvals
      exact hab (Fin.ext hba).symm
    exact lt_of_le_of_ne hcase.1 hne

end

/-! ### Compatibility Acyclic -/

section

theorem localFactor_strictWindowLabeling
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ) :
    IsStrictWindowLabeling σ F.selected F.word := by
  exact selected_occurrences_strict_labeling σ F.selected F.word
    F.selected_occurs

theorem localFactor_windowPosetLess_irrefl
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ)
    (p : Fin F.length) :
    ¬ WindowPosetLess σ F.selected p p := by
  exact windowPosetLess_irrefl_of_labeling σ F.selected F.word
    (localFactor_strictWindowLabeling F) p

theorem suffixPrefix_incompatible_has_cycle
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hbound : ∀ i ∈ S, i + m ≤ n)
    {i shift : ℕ} (hi : i ∈ S) (hj : i + shift ∈ S)
    (hshift : shift < m)
    (hnot : ¬ SuffixPrefixOrderAgrees σ shift) :
    ∃ p : Fin n, WindowPosetLess σ S p p := by
  rcases not_suffixPrefixOrderAgrees_has_reversed_pair σ hshift hnot with
    ⟨a, b, hpair⟩
  rcases hpair with hpair | hpair
  · let p : Fin n :=
      ⟨i + (shift + a.val), by have := hbound i hi; omega⟩
    exact ⟨p, suffix_prefix_disagreement_cycle σ S hbound hi hj
      hshift a b hpair.1 hpair.2⟩
  · let p : Fin n :=
      ⟨i + (shift + b.val), by have := hbound i hi; omega⟩
    exact ⟨p, suffix_prefix_disagreement_cycle σ S hbound hi hj
      hshift b a hpair.1 hpair.2⟩

theorem localFactor_suffixPrefixOrderAgrees
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ)
    {i shift : ℕ} (hi : i ∈ F.selected)
    (hj : i + shift ∈ F.selected) (hshift : shift < m) :
    SuffixPrefixOrderAgrees σ shift := by
  by_contra hnot
  have hbound : ∀ k ∈ F.selected, k + m ≤ F.length := by
    intro k hk
    exact (F.selected_occurs k hk).choose
  rcases suffixPrefix_incompatible_has_cycle σ F.selected hbound
    hi hj hshift hnot with ⟨p, hcycle⟩
  exact localFactor_windowPosetLess_irrefl F p hcycle

theorem componentLocalFactor_windowPosetLess_irrefl
    {m n d : ℕ} (M : MarkedWord m n d)
    (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected})
    (p : Fin (componentLength m C.val
      (selectedComponent_nonempty C.property))) :
    ¬ WindowPosetLess M.pattern
      (localComponentStarts C.val (selectedComponent_nonempty C.property))
      p p := by
  exact localFactor_windowPosetLess_irrefl
    (localFactorOfMarkedFactor M (.component C)) p

end

/-! ### Strict Chain -/

section

def WindowPosetIsChain {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) : Prop :=
  ∀ p q : Fin n, p ≠ q →
    WindowPosetLess σ S p q ∨ WindowPosetLess σ S q p

theorem strictWindowLabeling_injective_of_chain
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (hlabel : IsStrictWindowLabeling σ S w) : Function.Injective w := by
  intro p q hpq
  by_contra hpqne
  rcases hchain p q hpqne with hpqlt | hqplt
  · exact (ne_of_lt (hlabel p q hpqlt)) hpq
  · exact (ne_of_lt (hlabel q p hqplt)) hpq.symm

theorem strictWindowLabeling_range_card_eq
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (hlabel : IsStrictWindowLabeling σ S w) :
    (Finset.univ.image w).card = n := by
  classical
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro p hp q hq hpq
    exact strictWindowLabeling_injective_of_chain σ S w hchain hlabel hpq

theorem strictWindowLabeling_length_le_alphabet
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (hlabel : IsStrictWindowLabeling σ S w) : n ≤ d := by
  have hinj := strictWindowLabeling_injective_of_chain σ S w hchain hlabel
  simpa using Fintype.card_le_of_injective w hinj

theorem strictWindowLabeling_content_le_one
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (w : Word n d)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (hlabel : IsStrictWindowLabeling σ S w) (j : Fin d) :
    content w j ≤ 1 := by
  classical
  have hinj := strictWindowLabeling_injective_of_chain σ S w hchain hlabel
  unfold content
  by_cases hp : ∃ p : Fin n, w p = j
  · rcases hp with ⟨p, hp⟩
    have hsub : (Finset.univ.filter fun i : Fin n => w i = j) ⊆ {p} := by
      intro q hq
      have hqj : w q = j := (Finset.mem_filter.mp hq).2
      have hqp : q = p := hinj (hqj.trans hp.symm)
      simp [hqp]
    calc
      (Finset.univ.filter fun i : Fin n => w i = j).card ≤ ({p} : Finset (Fin n)).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton p
  · have hempty : (Finset.univ.filter fun i : Fin n => w i = j) = ∅ := by
      ext p
      constructor
      · intro hpj
        exact (hp ⟨p, (Finset.mem_filter.mp hpj).2⟩).elim
      · intro hpj
        simp at hpj
    rw [hempty]
    simp

theorem strictWindowLabelContentCount_zero_of_repetition
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hchain : WindowPosetIsChain (n := n) σ S) (k : Fin d → ℕ)
    (j : Fin d) (hkj : 1 < k j) :
    strictWindowLabelContentCount σ S n d k = 0 := by
  classical
  unfold strictWindowLabelContentCount
  rw [Finset.card_eq_zero]
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, strictWindowLabelWords,
      Finset.mem_univ, true_and] at hw
    have hle := strictWindowLabeling_content_le_one σ S w hchain hw.1 j
    have heq := hw.2 j
    omega
  · intro hw
    simp at hw

end

/-! ### Rank Labeling -/

section

noncomputable def windowLowerSet {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (p : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun q => WindowPosetLess σ S q p

theorem mem_windowLowerSet_iff {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (p q : Fin n) :
    q ∈ windowLowerSet σ S p ↔ WindowPosetLess σ S q p := by
  classical
  simp [windowLowerSet]

theorem windowPosetLess_trans {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) {p q r : Fin n}
    (hpq : WindowPosetLess σ S p q)
    (hqr : WindowPosetLess σ S q r) :
    WindowPosetLess σ S p r :=
  Relation.TransGen.trans hpq hqr

theorem windowLowerSet_ssubset_of_less
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    {p q : Fin n} (hpq : WindowPosetLess σ S p q) :
    windowLowerSet σ S p ⊂ windowLowerSet σ S q := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro r hr
    exact (mem_windowLowerSet_iff σ S q r).mpr
      (windowPosetLess_trans σ S
        ((mem_windowLowerSet_iff σ S p r).mp hr) hpq)
  · intro heq
    have hpInQ : p ∈ windowLowerSet σ S q :=
      (mem_windowLowerSet_iff σ S q p).mpr hpq
    have hpInP : p ∈ windowLowerSet σ S p := heq ▸ hpInQ
    exact hirr p ((mem_windowLowerSet_iff σ S p p).mp hpInP)

theorem windowLowerSet_card_lt_of_less
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    {p q : Fin n} (hpq : WindowPosetLess σ S p q) :
    (windowLowerSet σ S p).card < (windowLowerSet σ S q).card := by
  exact Finset.card_lt_card
    (windowLowerSet_ssubset_of_less σ S hirr hpq)

theorem windowLowerSet_card_lt_length
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (p : Fin n) : (windowLowerSet σ S p).card < n := by
  classical
  have hsub : windowLowerSet σ S p ⊆ (Finset.univ : Finset (Fin n)) :=
    fun q hq => Finset.mem_univ q
  have hne : windowLowerSet σ S p ≠ (Finset.univ : Finset (Fin n)) := by
    intro heq
    have hp : p ∈ windowLowerSet σ S p := heq.symm ▸ Finset.mem_univ p
    exact hirr p ((mem_windowLowerSet_iff σ S p p).mp hp)
  have hss : windowLowerSet σ S p ⊂ (Finset.univ : Finset (Fin n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hcard := Finset.card_lt_card hss
  simpa using hcard

noncomputable def windowChainRankWord
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p) : Word n n :=
  fun p => ⟨(windowLowerSet σ S p).card,
    windowLowerSet_card_lt_length σ S hirr p⟩

theorem windowChainRankWord_strict_labeling
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p) :
    IsStrictWindowLabeling σ S (windowChainRankWord σ S hirr) := by
  intro p q hpq
  exact windowLowerSet_card_lt_of_less σ S hirr hpq

theorem windowChainRankWord_injective
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) :
    Function.Injective (windowChainRankWord σ S hirr) := by
  exact strictWindowLabeling_injective_of_chain σ S
    (windowChainRankWord σ S hirr) hchain
    (windowChainRankWord_strict_labeling σ S hirr)

theorem windowChainRankWord_content_one
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) (j : Fin n) :
    content (windowChainRankWord σ S hirr) j = 1 := by
  classical
  have hinj := windowChainRankWord_injective σ S hirr hchain
  have hsurj : Function.Surjective (windowChainRankWord σ S hirr) :=
    Finite.surjective_of_injective hinj
  rcases hsurj j with ⟨p, hp⟩
  unfold content
  have hfilter :
      (Finset.univ.filter fun q : Fin n =>
        windowChainRankWord σ S hirr q = j) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hq
      exact hinj (hq.trans hp.symm)
    · intro hq
      subst q
      exact hp
  rw [hfilter]
  exact Finset.card_singleton p

theorem strictWindowLabelContentCount_pos_all_one
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) :
    0 < strictWindowLabelContentCount σ S n n (fun _ => 1) := by
  classical
  unfold strictWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨windowChainRankWord σ S hirr, ?_⟩
  simp only [Finset.mem_filter, strictWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨windowChainRankWord_strict_labeling σ S hirr,
    windowChainRankWord_content_one σ S hirr hchain⟩

theorem windowPosetLess_iff_rank_lt
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) (p q : Fin n) :
    WindowPosetLess σ S p q ↔
      windowChainRankWord σ S hirr p < windowChainRankWord σ S hirr q := by
  constructor
  · exact windowLowerSet_card_lt_of_less σ S hirr
  · intro hpq
    have hpqne : p ≠ q := by
      intro heq
      subst q
      exact (lt_irrefl _ hpq)
    rcases hchain p q hpqne with hpqRel | hqpRel
    · exact hpqRel
    · have hreverse := windowLowerSet_card_lt_of_less σ S hirr hqpRel
      exact (lt_asymm hpq hreverse).elim

theorem windowPosetLess_iff_label_lt
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w)
    (p q : Fin n) :
    WindowPosetLess σ S p q ↔ w p < w q := by
  constructor
  · exact hlabel p q
  · intro hpq
    have hpqne : p ≠ q := by
      intro heq
      subst q
      exact (lt_irrefl _ hpq)
    rcases hchain p q hpqne with hpqRel | hqpRel
    · exact hpqRel
    · exact (lt_asymm hpq (hlabel q p hqpRel)).elim

theorem strictWindowLabeling_lower_value_card
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (w : Word n n) (hlabel : IsStrictWindowLabeling σ S w)
    (p : Fin n) :
    (Finset.univ.filter fun q : Fin n => w q < w p).card = (w p).val := by
  classical
  have hinj := strictWindowLabeling_injective_of_chain σ S w hchain hlabel
  have hsurj : Function.Surjective w := Finite.surjective_of_injective hinj
  let A := Finset.univ.filter fun q : Fin n => w q < w p
  have himage : A.image w = Finset.Iio (w p) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hq).2
    · intro hy
      rcases hsurj y with ⟨q, hqy⟩
      apply Finset.mem_image.mpr
      refine ⟨q, ?_, hqy⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ q, hqy ▸ Finset.mem_Iio.mp hy⟩
  have hcardImage : (A.image w).card = A.card :=
    Finset.card_image_iff.mpr (fun x hx y hy hxy => hinj hxy)
  calc
    (Finset.univ.filter fun q : Fin n => w q < w p).card = A.card := rfl
    _ = (A.image w).card := hcardImage.symm
    _ = (Finset.Iio (w p)).card := congrArg Finset.card himage
    _ = (w p).val := by simp

theorem strictWindowLabeling_eq_rankWord
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (w : Word n n) (hlabel : IsStrictWindowLabeling σ S w) :
    w = windowChainRankWord σ S hirr := by
  funext p
  apply Fin.ext
  have hset : windowLowerSet σ S p =
      Finset.univ.filter fun q : Fin n => w q < w p := by
    ext q
    simp only [mem_windowLowerSet_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact windowPosetLess_iff_label_lt σ S hchain w hlabel q p
  calc
    (w p).val = (Finset.univ.filter fun q : Fin n => w q < w p).card :=
      (strictWindowLabeling_lower_value_card σ S hchain w hlabel p).symm
    _ = (windowLowerSet σ S p).card := congrArg Finset.card hset.symm
    _ = (windowChainRankWord σ S hirr p).val := rfl

theorem strictWindowLabelContentCount_all_one
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) :
    strictWindowLabelContentCount σ S n n (fun _ => 1) = 1 := by
  classical
  unfold strictWindowLabelContentCount
  have hset :
      (strictWindowLabelWords σ S n n).filter
          (fun w => ∀ j, content w j = 1) =
        {windowChainRankWord σ S hirr} := by
    ext w
    simp only [Finset.mem_filter, strictWindowLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictWindowLabeling_eq_rankWord σ S hirr hchain w hw.1
    · intro hw
      subst w
      exact ⟨windowChainRankWord_strict_labeling σ S hirr,
        windowChainRankWord_content_one σ S hirr hchain⟩
  rw [hset]
  exact Finset.card_singleton _

noncomputable def windowChainSupportWord
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (A : Finset (Fin d)) (hA : A.card = n) : Word n d :=
  fun p => A.orderEmbOfFin hA (windowChainRankWord σ S hirr p)

theorem windowChainSupportWord_strict_labeling
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (A : Finset (Fin d)) (hA : A.card = n) :
    IsStrictWindowLabeling σ S
      (windowChainSupportWord σ S hirr A hA) := by
  intro p q hpq
  exact (A.orderEmbOfFin hA).lt_iff_lt.mpr
    (windowLowerSet_card_lt_of_less σ S hirr hpq)

theorem windowChainSupportWord_injective
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Function.Injective (windowChainSupportWord σ S hirr A hA) := by
  exact strictWindowLabeling_injective_of_chain σ S
    (windowChainSupportWord σ S hirr A hA) hchain
    (windowChainSupportWord_strict_labeling σ S hirr A hA)

theorem windowChainSupportWord_range
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Finset.univ.image (windowChainSupportWord σ S hirr A hA) = A := by
  classical
  have hrankSurj : Function.Surjective (windowChainRankWord σ S hirr) :=
    Finite.surjective_of_injective
      (windowChainRankWord_injective σ S hirr hchain)
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    exact A.orderEmbOfFin_mem hA _
  · intro hj
    let r : Fin n := (A.orderIsoOfFin hA).symm ⟨j, hj⟩
    rcases hrankSurj r with ⟨p, hp⟩
    apply Finset.mem_image.mpr
    refine ⟨p, Finset.mem_univ p, ?_⟩
    change A.orderEmbOfFin hA (windowChainRankWord σ S hirr p) = j
    rw [hp]
    exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨j, hj⟩)

theorem windowChainSupportWord_content
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n) (j : Fin d) :
    content (windowChainSupportWord σ S hirr A hA) j =
      if j ∈ A then 1 else 0 := by
  classical
  let w := windowChainSupportWord σ S hirr A hA
  have hinj : Function.Injective w :=
    windowChainSupportWord_injective σ S hirr hchain A hA
  by_cases hj : j ∈ A
  · have hjRange : j ∈ Finset.univ.image w := by
      rw [windowChainSupportWord_range σ S hirr hchain A hA]
      exact hj
    rcases Finset.mem_image.mp hjRange with ⟨p, hp, hpj⟩
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hq
        exact hinj (hq.trans hpj.symm)
      · intro hq
        subst q
        exact hpj
    rw [hfilter]
    simp [hj]
  · have hnone : ∀ p : Fin n, w p ≠ j := by
      intro p hpj
      apply hj
      have hpRange : w p ∈ Finset.univ.image w :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      rw [windowChainSupportWord_range σ S hirr hchain A hA] at hpRange
      exact hpj ▸ hpRange
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = ∅ := by
      ext q
      constructor
      · intro hq
        exact (hnone q (Finset.mem_filter.mp hq).2).elim
      · intro hq
        simp at hq
    rw [hfilter]
    simp [hj]

theorem strictWindowLabelContentCount_pos_support
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n) :
    0 < strictWindowLabelContentCount σ S n d
      (fun j => if j ∈ A then 1 else 0) := by
  classical
  unfold strictWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨windowChainSupportWord σ S hirr A hA, ?_⟩
  simp only [Finset.mem_filter, strictWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨windowChainSupportWord_strict_labeling σ S hirr A hA,
    windowChainSupportWord_content σ S hirr hchain A hA⟩

theorem strictWindowLabeling_mem_support_of_content
    {m n d : ℕ} (_σ : Pattern m) (_S : Finset ℕ)
    (w : Word n d) (A : Finset (Fin d))
    (hcontent : ∀ j, content w j = if j ∈ A then 1 else 0)
    (p : Fin n) : w p ∈ A := by
  classical
  by_contra hnot
  have hzero : content w (w p) = 0 := by simpa [hnot] using hcontent (w p)
  have hpos : 0 < content w (w p) := by
    unfold content
    apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  omega

theorem strictWindowLabeling_eq_supportWord
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w)
    (hcontent : ∀ j, content w j = if j ∈ A then 1 else 0) :
    w = windowChainSupportWord σ S hirr A hA := by
  let wA : Word n n := fun p =>
    (A.orderIsoOfFin hA).symm
      ⟨w p, strictWindowLabeling_mem_support_of_content
        σ S w A hcontent p⟩
  have hlabelA : IsStrictWindowLabeling σ S wA := by
    intro p q hpq
    exact (A.orderIsoOfFin hA).symm.lt_iff_lt.mpr (hlabel p q hpq)
  have heq : wA = windowChainRankWord σ S hirr :=
    strictWindowLabeling_eq_rankWord σ S hirr hchain wA hlabelA
  funext p
  have hp := congrFun heq p
  have hp' : (A.orderIsoOfFin hA).symm
        ⟨w p, strictWindowLabeling_mem_support_of_content
          σ S w A hcontent p⟩ =
      windowChainRankWord σ S hirr p := by
    simpa [wA] using hp
  calc
    w p = ((A.orderIsoOfFin hA)
        ((A.orderIsoOfFin hA).symm
          ⟨w p, strictWindowLabeling_mem_support_of_content
            σ S w A hcontent p⟩)).val := by
      exact congrArg Subtype.val
        ((A.orderIsoOfFin hA).apply_symm_apply
          ⟨w p, strictWindowLabeling_mem_support_of_content
            σ S w A hcontent p⟩).symm
    _ = ((A.orderIsoOfFin hA)
        (windowChainRankWord σ S hirr p)).val := by rw [hp']
    _ = windowChainSupportWord σ S hirr A hA p := rfl

theorem strictWindowLabelContentCount_support
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (A : Finset (Fin d)) (hA : A.card = n) :
    strictWindowLabelContentCount σ S n d
      (fun j => if j ∈ A then 1 else 0) = 1 := by
  classical
  unfold strictWindowLabelContentCount
  have hset :
      (strictWindowLabelWords σ S n d).filter
          (fun w => ∀ j, content w j = if j ∈ A then 1 else 0) =
        {windowChainSupportWord σ S hirr A hA} := by
    ext w
    simp only [Finset.mem_filter, strictWindowLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictWindowLabeling_eq_supportWord σ S hirr hchain
        A hA w hw.1 hw.2
    · intro hw
      subst w
      exact ⟨windowChainSupportWord_strict_labeling σ S hirr A hA,
        windowChainSupportWord_content σ S hirr hchain A hA⟩
  rw [hset]
  exact Finset.card_singleton _

theorem strictWindowLabeling_content_eq_rangeIndicator
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hchain : WindowPosetIsChain (n := n) σ S)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w)
    (j : Fin d) :
    content w j = if j ∈ Finset.univ.image w then 1 else 0 := by
  classical
  have hinj := strictWindowLabeling_injective_of_chain σ S w hchain hlabel
  by_cases hj : j ∈ Finset.univ.image w
  · rcases Finset.mem_image.mp hj with ⟨p, hp, hpj⟩
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hq
        exact hinj (hq.trans hpj.symm)
      · intro hq
        subst q
        exact hpj
    rw [hfilter]
    simp [hj]
  · unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = ∅ := by
      ext q
      constructor
      · intro hq
        exact (hj (Finset.mem_image.mpr
          ⟨q, Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩)).elim
      · intro hq
        simp at hq
    rw [hfilter]
    simp [hj]

def elementaryContentCoefficient {d : ℕ} (n : ℕ) (k : Fin d → ℕ) : ℕ :=
  if ∃ A : Finset (Fin d), A.card = n ∧
      k = fun j => if j ∈ A then 1 else 0
    then 1 else 0

theorem strictWindowLabelContentCount_eq_elementary
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hchain : WindowPosetIsChain (n := n) σ S) (k : Fin d → ℕ) :
    strictWindowLabelContentCount σ S n d k =
      elementaryContentCoefficient n k := by
  classical
  unfold elementaryContentCoefficient
  by_cases hsupport : ∃ A : Finset (Fin d), A.card = n ∧
      k = fun j => if j ∈ A then 1 else 0
  · rcases hsupport with ⟨A, hA, rfl⟩
    rw [ite_eq_left]
    exact strictWindowLabelContentCount_support σ S hirr hchain A hA
    exact ⟨A, hA, rfl⟩
  · rw [ite_eq_right hsupport]
    unfold strictWindowLabelContentCount
    rw [Finset.card_eq_zero]
    ext w
    constructor
    · intro hw
      simp only [Finset.mem_filter, strictWindowLabelWords,
        Finset.mem_univ, true_and] at hw
      let A := Finset.univ.image w
      have hA : A.card = n :=
        strictWindowLabeling_range_card_eq σ S w hchain hw.1
      have hk : k = fun j => if j ∈ A then 1 else 0 := by
        funext j
        exact (hw.2 j).symm.trans
          (strictWindowLabeling_content_eq_rangeIndicator
            σ S hchain w hw.1 j)
      exact (hsupport ⟨A, hA, hk⟩).elim
    · intro hw
      simp at hw

end

/-! ### Non Chain Merge Infrastructure -/

section

/-- A deterministic key refining the literal window-poset order. -/
noncomputable def windowTopoKey {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (p : Fin n) : ℕ :=
  (windowLowerSet σ S p).card * n + p.val

theorem windowTopoKey_injective {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) : Function.Injective (windowTopoKey (n := n) σ S) := by
  intro p q h
  have hmod := congrArg (fun x => x % n) h
  simp [windowTopoKey, Nat.add_mod,
    Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt] at hmod
  exact Fin.ext hmod

theorem windowTopoKey_lt_of_windowPosetLess
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    {p q : Fin n} (hpq : WindowPosetLess σ S p q) :
    windowTopoKey σ S p < windowTopoKey σ S q := by
  have hc := windowLowerSet_card_lt_of_less σ S hirr hpq
  unfold windowTopoKey
  calc
    (windowLowerSet σ S p).card * n + p.val <
        (windowLowerSet σ S p).card * n + n :=
      Nat.add_lt_add_left p.isLt _
    _ = ((windowLowerSet σ S p).card + 1) * n := by
      rw [Nat.add_mul]
      simp
    _ ≤ (windowLowerSet σ S q).card * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hc)
    _ ≤ (windowLowerSet σ S q).card * n + q.val :=
      Nat.le_add_right _ _

/-- Failure of chain comparability gives two distinct incomparable physical
positions of the actual window relation. -/
theorem exists_incomparable_of_not_windowPosetIsChain
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hnot : ¬ WindowPosetIsChain (n := n) σ S) :
    ∃ a b : Fin n, a ≠ b ∧ ¬ WindowPosetLess σ S a b ∧
      ¬ WindowPosetLess σ S b a := by
  classical
  by_contra hnone
  apply hnot
  intro p q hpq
  by_cases hpq' : WindowPosetLess σ S p q
  · exact Or.inl hpq'
  · by_cases hqp' : WindowPosetLess σ S q p
    · exact Or.inr hqp'
    · exact (hnone ⟨p, q, hpq, hpq', hqp'⟩).elim

/-- The initial ideal used by the paper: all strict predecessors of either
chosen incomparable position. -/
noncomputable def mergePredecessors {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (a b : Fin n) : Finset (Fin n) :=
  windowLowerSet σ S a ∪ windowLowerSet σ S b

theorem mem_mergePredecessors_iff {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (a b p : Fin n) :
    p ∈ mergePredecessors σ S a b ↔
      WindowPosetLess σ S p a ∨ WindowPosetLess σ S p b := by
  classical
  simp [mergePredecessors, mem_windowLowerSet_iff]

theorem mergePredecessors_isOrderIdeal
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (a b : Fin n)
    {p q : Fin n} (hpq : WindowPosetLess σ S p q)
    (hq : q ∈ mergePredecessors σ S a b) :
    p ∈ mergePredecessors σ S a b := by
  rw [mem_mergePredecessors_iff] at hq ⊢
  rcases hq with hqa | hqb
  · exact Or.inl (windowPosetLess_trans σ S hpq hqa)
  · exact Or.inr (windowPosetLess_trans σ S hpq hqb)

theorem left_not_mem_mergePredecessors
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hab : ¬ WindowPosetLess σ S a b) :
    a ∉ mergePredecessors σ S a b := by
  rw [mem_mergePredecessors_iff]
  exact fun h => h.elim (hirr a) hab

theorem right_not_mem_mergePredecessors
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hba : ¬ WindowPosetLess σ S b a) :
    b ∉ mergePredecessors σ S a b := by
  rw [mem_mergePredecessors_iff]
  exact fun h => h.elim hba (hirr b)

end

/-! ### Successive Compatibility -/

section

/-- The strict chain relation imposed by one literal window at `start`. -/
def SingleWindowLess {m n : ℕ} (σ : Pattern m) (start : ℕ)
    (p q : Fin n) : Prop :=
  ∃ a b : Fin m,
    p.val = start + a.val ∧ q.val = start + b.val ∧ σ a < σ b

abbrev RelTransitive {α : Type*} (R : α → α → Prop) : Prop :=
  ∀ ⦃x y z : α⦄, R x y → R y z → R x z

theorem transGen_map_edges {α : Type*} {R T : α → α → Prop} {a b : α}
    (f : ∀ x y, R x y → T x y) (h : Relation.TransGen R a b) :
    Relation.TransGen T a b :=
  Relation.TransGen.mono f a b h

theorem singleWindowLess_transitive {m n : ℕ} (σ : Pattern m)
    (start : ℕ) : RelTransitive (SingleWindowLess (n := n) σ start) := by
  intro p q r hpq hqr
  rcases hpq with ⟨a, b, hpa, hqb, hab⟩
  rcases hqr with ⟨c, e, hqc, hre, hce⟩
  have hbcVal : b.val = c.val := by omega
  have hbc : b = c := Fin.ext hbcVal
  subst c
  exact ⟨a, e, hpa, hre, lt_trans hab hce⟩

theorem singleWindowLess_irrefl {m n : ℕ} (σ : Pattern m)
    (start : ℕ) (p : Fin n) : ¬ SingleWindowLess σ start p p := by
  rintro ⟨a, b, hpa, hpb, hab⟩
  have habVal : a.val = b.val := by omega
  have habEq : a = b := Fin.ext habVal
  subst b
  exact lt_irrefl _ hab

theorem singleWindowLess_transGen_collapse {m n : ℕ} (σ : Pattern m)
    (start : ℕ) {p q : Fin n}
    (h : Relation.TransGen (SingleWindowLess σ start) p q) :
    SingleWindowLess σ start p q := by
  induction h with
  | single h => exact h
  | tail _ hlast ih =>
      exact singleWindowLess_transitive σ start ih hlast

theorem singleWindowLess_transGen_irrefl {m n : ℕ} (σ : Pattern m)
    (start : ℕ) (p : Fin n) :
    ¬ Relation.TransGen (SingleWindowLess σ start) p p := by
  intro hcycle
  have hsingle : SingleWindowLess σ start p p :=
    singleWindowLess_transGen_collapse σ start hcycle
  exact singleWindowLess_irrefl σ start p hsingle

/-- A path in an old/new union either stays entirely in the new relation, or
exhibits an old edge together with the path portions before and after it. -/
theorem transGen_adjoin_decompose {α : Type*}
    (R N : α → α → Prop) {x y : α}
    (h : Relation.TransGen (fun a b => R a b ∨ N a b) x y) :
    Relation.TransGen N x y ∨
      ∃ a b,
        Relation.ReflTransGen (fun u v => R u v ∨ N u v) x a ∧
        R a b ∧
        Relation.ReflTransGen (fun u v => R u v ∨ N u v) b y := by
  induction h with
  | single hxy =>
      rcases hxy with hR | hN
      · right
        exact ⟨_, _, Relation.ReflTransGen.refl, hR,
          Relation.ReflTransGen.refl⟩
      · exact Or.inl (Relation.TransGen.single hN)
  | @tail y z hxy hyz ih =>
      rcases ih with hNPath | ⟨a, b, hxa, hab, hby⟩
      · rcases hyz with hR | hN
        · right
          have hUnionPath :
              Relation.TransGen (fun u v => R u v ∨ N u v) x y :=
            transGen_map_edges (fun _ _ hn => Or.inr hn) hNPath
          exact ⟨y, z, hUnionPath.to_reflTransGen, hR,
            Relation.ReflTransGen.refl⟩
        · exact Or.inl (Relation.TransGen.tail hNPath hN)
      · right
        exact ⟨a, b, hxa, hab, hby.tail hyz⟩

/-- Paths beginning in the old carrier can be compressed. If they finish in
the old carrier, every maximal excursion through the new chain is replaced by
an old path. If they finish outside, the only uncompressed tail is one final
new-chain segment from an old shared position. -/
theorem transGen_adjoin_from_old {α : Type*}
    (R N : α → α → Prop) (Old : α → Prop)
    (hRold : ∀ {a b}, R a b → Old a ∧ Old b)
    (hNtrans : RelTransitive N)
    (hreplace : ∀ {a b}, Old a → Old b → N a b →
      Relation.TransGen R a b)
    {x y : α}
    (h : Relation.TransGen (fun a b => R a b ∨ N a b) x y)
    (hx : Old x) :
    (Old y → Relation.TransGen R x y) ∧
      (¬ Old y → ∃ s, Old s ∧ Relation.ReflTransGen R x s ∧ N s y) := by
  induction h with
  | single hxy =>
      rcases hxy with hR | hN
      · constructor
        · intro _
          exact Relation.TransGen.single hR
        · intro hny
          exact (hny (hRold hR).2).elim
      · constructor
        · intro hy
          exact hreplace hx hy hN
        · intro _
          exact ⟨x, hx, Relation.ReflTransGen.refl, hN⟩
  | @tail y z hxy hyz ih =>
      by_cases hyOld : Old y
      · have hxyR : Relation.TransGen R x y := ih.1 hyOld
        rcases hyz with hR | hN
        · have hzOld : Old z := (hRold hR).2
          constructor
          · intro _
            exact Relation.TransGen.tail hxyR hR
          · intro hnz
            exact (hnz hzOld).elim
        · constructor
          · intro hzOld
            exact Relation.TransGen.trans hxyR
              (hreplace hyOld hzOld hN)
          · intro _
            exact ⟨y, hyOld, hxyR.to_reflTransGen, hN⟩
      · rcases ih.2 hyOld with ⟨s, hsOld, hxs, hNsy⟩
        rcases hyz with hR | hN
        · exact (hyOld (hRold hR).1).elim
        · have hNsz : N s z := hNtrans hNsy hN
          constructor
          · intro hzOld
            exact Relation.TransGen.trans_right hxs
              (hreplace hsOld hzOld hNsz)
          · intro _
            exact ⟨s, hsOld, hxs, hNsz⟩

/-- Generic path-replacement theorem. If old edges stay in the old carrier,
the new relation is acyclic, and every new comparison between old points is
already implied by the old relation, adjoining the new relation creates no
cycle. -/
theorem transGen_adjoin_irrefl {α : Type*}
    (R N : α → α → Prop) (Old : α → Prop)
    (hRold : ∀ {a b}, R a b → Old a ∧ Old b)
    (hNtrans : RelTransitive N)
    (hNcycle : ∀ x, ¬ Relation.TransGen N x x)
    (hreplace : ∀ {a b}, Old a → Old b → N a b →
      Relation.TransGen R a b)
    (hRcycle : ∀ x, ¬ Relation.TransGen R x x) :
    ∀ x, ¬ Relation.TransGen (fun a b => R a b ∨ N a b) x x := by
  intro x hcycle
  rcases transGen_adjoin_decompose R N hcycle with hNonly |
      ⟨a, b, hxa, hab, hbx⟩
  · exact hNcycle x hNonly
  · have haOld : Old a := (hRold hab).1
    have hba : Relation.ReflTransGen
        (fun u v => R u v ∨ N u v) b a :=
      Relation.ReflTransGen.trans hbx hxa
    have hcycleAtA : Relation.TransGen
        (fun u v => R u v ∨ N u v) a a :=
      Relation.TransGen.head' (Or.inl hab) hba
    have hOldCycle : Relation.TransGen R a a :=
      (transGen_adjoin_from_old R N Old hRold hNtrans hreplace
        hcycleAtA haOld).1 haOld
    exact hRcycle a hOldCycle

theorem windowChainLess_insert_iff {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (start : ℕ) (p q : Fin n) :
    WindowChainLess σ (insert start S) p q ↔
      WindowChainLess σ S p q ∨ SingleWindowLess σ start p q := by
  constructor
  · rintro ⟨i, hi, a, b, hpa, hqb, hab⟩
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact Or.inr ⟨a, b, hpa, hqb, hab⟩
    · exact Or.inl ⟨i, hi, a, b, hpa, hqb, hab⟩
  · rintro (hOld | hNew)
    · rcases hOld with ⟨i, hi, a, b, hpa, hqb, hab⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, a, b, hpa, hqb, hab⟩
    · rcases hNew with ⟨a, b, hpa, hqb, hab⟩
      exact ⟨start, Finset.mem_insert_self start S, a, b, hpa, hqb, hab⟩

/-- Every old-window edge lies strictly before the end of the last old window,
provided `last` is a genuine greatest selected start. -/
theorem windowChainLess_endpoints_before_lastEnd {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) {last : ℕ}
    (hlast : ∀ i ∈ S, i ≤ last) {p q : Fin n}
    (hpq : WindowChainLess σ S p q) :
    p.val < last + m ∧ q.val < last + m := by
  rcases hpq with ⟨i, hi, a, b, hpa, hqb, _⟩
  have hilast := hlast i hi
  constructor <;> omega

/-- Exact suffix/prefix replacement on physical positions. If both endpoints
of a new-window comparison lie before the preceding window's end, their new
offsets lie in the shared prefix, and agreement turns the comparison into a
generator of the preceding window's suffix chain. -/
theorem singleWindowLess_shared_replaced {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) {last shift : ℕ}
    (hlastMem : last ∈ S)
    (hagrees : SuffixPrefixOrderAgrees σ shift)
    {p q : Fin n}
    (hpOld : p.val < last + m) (hqOld : q.val < last + m)
    (hpq : SingleWindowLess σ (last + shift) p q) :
    Relation.TransGen (WindowChainLess σ S) p q := by
  rcases hpq with ⟨a, b, hpa, hqb, hab⟩
  have haOverlap : a.val < m - shift := by omega
  have hbOverlap : b.val < m - shift := by omega
  let aShared : Fin (m - shift) := ⟨a.val, haOverlap⟩
  let bShared : Fin (m - shift) := ⟨b.val, hbOverlap⟩
  let oldA : Fin m := ⟨shift + a.val, by omega⟩
  let oldB : Fin m := ⟨shift + b.val, by omega⟩
  have hold : σ oldA < σ oldB := by
    exact (hagrees.2 aShared bShared).mpr
      (by simpa [aShared, bShared] using hab)
  exact Relation.TransGen.single
    ⟨last, hlastMem, oldA, oldB, by simp only [oldA]; omega,
      by simp only [oldB]; omega, hold⟩

/-- The manuscript's no-new-cycle step for a greatest preceding start and one
successive overlapping start. The carrier is still the full physical `Fin n`;
no quotient by an abstract overlap-poset is used. -/
theorem successive_agreeing_windowPosetLess_irrefl {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) {last shift : ℕ}
    (hlastMem : last ∈ S)
    (hlast : ∀ i ∈ S, i ≤ last)
    (hagrees : SuffixPrefixOrderAgrees σ shift)
    (hOldIrrefl : ∀ p : Fin n, ¬ WindowPosetLess σ S p p) :
    ∀ p : Fin n,
      ¬ WindowPosetLess σ (insert (last + shift) S) p p := by
  let R : Fin n → Fin n → Prop := WindowChainLess σ S
  let N : Fin n → Fin n → Prop := SingleWindowLess σ (last + shift)
  let Old : Fin n → Prop := fun p => p.val < last + m
  have hRold : ∀ {a b}, R a b → Old a ∧ Old b := by
    intro a b hab
    exact windowChainLess_endpoints_before_lastEnd σ S hlast hab
  have hNtrans : RelTransitive N :=
    singleWindowLess_transitive σ (last + shift)
  have hNcycle : ∀ p, ¬ Relation.TransGen N p p :=
    singleWindowLess_transGen_irrefl σ (last + shift)
  have hreplace : ∀ {a b}, Old a → Old b → N a b →
      Relation.TransGen R a b := by
    intro a b ha hb hab
    exact singleWindowLess_shared_replaced σ S hlastMem hagrees ha hb hab
  have hRcycle : ∀ p, ¬ Relation.TransGen R p p := by
    intro p hp
    exact hOldIrrefl p hp
  intro p hp
  have hUnionCycle : Relation.TransGen (fun a b => R a b ∨ N a b) p p :=
    transGen_map_edges
      (fun a b hab => (windowChainLess_insert_iff σ S
        (last + shift) a b).mp hab) hp
  exact transGen_adjoin_irrefl R N Old hRold hNtrans hNcycle
    hreplace hRcycle p hUnionCycle

/-- Adding a compatible final window preserves realizability. The rank
word realizes all the prescribed starts. -/
theorem exists_word_for_successive_agreeing_windows {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) {last shift : ℕ}
    (hlastMem : last ∈ S)
    (hlast : ∀ i ∈ S, i ≤ last)
    (hagrees : SuffixPrefixOrderAgrees σ shift)
    (hOldIrrefl : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hbound : ∀ i ∈ insert (last + shift) S, i + m ≤ n) :
    ∃ w : Word n n,
      ∀ i ∈ insert (last + shift) S, OccurrenceAt σ w i := by
  let S' := insert (last + shift) S
  have hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S' p p := by
    simpa [S'] using successive_agreeing_windowPosetLess_irrefl
      σ S hlastMem hlast hagrees hOldIrrefl
  let w : Word n n := windowChainRankWord σ S' hirr
  refine ⟨w, ?_⟩
  exact strict_labeling_selected_occurrences σ S' w
    (by simpa [S'] using hbound)
    (windowChainRankWord_strict_labeling σ S' hirr)

/-- The manuscript's literal proper overlap-shift condition: starts advance by
a positive amount, remain overlapping, and the old suffix/new prefix orders
agree. -/
def IsCompatibleOverlapShift {m : ℕ} (σ : Pattern m) (shift : ℕ) : Prop :=
  0 < shift ∧ SuffixPrefixOrderAgrees σ shift

/-- Add a list of successive physical starts to an existing selected-start
set. The current greatest start is carried explicitly, so repeated numerical
shift values retain their separate physical occurrences. -/
def extendSuccessiveStarts (S : Finset ℕ) (last : ℕ) : List ℕ → Finset ℕ
  | [] => S
  | shift :: shifts =>
      extendSuccessiveStarts (insert (last + shift) S)
        (last + shift) shifts

/-- Iterating the manuscript's no-new-cycle step along any sequence of genuine
compatible overlap shifts preserves acyclicity on the literal physical
carrier. -/
theorem compatibleOverlapShifts_windowPosetLess_irrefl {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (last : ℕ) (shifts : List ℕ)
    (hlastMem : last ∈ S)
    (hlast : ∀ i ∈ S, i ≤ last)
    (hOldIrrefl : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ∀ p : Fin n,
      ¬ WindowPosetLess σ (extendSuccessiveStarts S last shifts) p p := by
  induction shifts generalizing S last with
  | nil =>
      simpa [extendSuccessiveStarts] using hOldIrrefl
  | cons shift shifts ih =>
      have hshift := hshifts shift (by simp)
      let S' := insert (last + shift) S
      have hstep : ∀ p : Fin n, ¬ WindowPosetLess σ S' p p := by
        simpa [S'] using successive_agreeing_windowPosetLess_irrefl
          σ S hlastMem hlast hshift.2 hOldIrrefl
      have hlastMem' : last + shift ∈ S' := by
        exact Finset.mem_insert_self _ _
      have hlast' : ∀ i ∈ S', i ≤ last + shift := by
        intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact le_rfl
        · have hiLast := hlast i hi
          omega
      have htail : ∀ s ∈ shifts, IsCompatibleOverlapShift σ s := by
        intro s hs
        exact hshifts s (by simp [hs])
      simpa [extendSuccessiveStarts, S'] using
        ih S' (last + shift) hlastMem' hlast' hstep htail

theorem singleton_windowPosetLess_irrefl {m n : ℕ}
    (σ : Pattern m) (start : ℕ) :
    ∀ p : Fin n, ¬ WindowPosetLess σ ({start} : Finset ℕ) p p := by
  intro p hcycle
  have hsingle : Relation.TransGen (SingleWindowLess σ start) p p :=
    transGen_map_edges (fun a b hab => by
      rcases (windowChainLess_insert_iff σ ∅ start a b).mp
        (by simpa using hab) with hEmpty | hNew
      · rcases hEmpty with ⟨i, hi, _⟩
        simp at hi
      · exact hNew) hcycle
  exact singleWindowLess_transGen_irrefl σ start p hsingle

/-- Starts generated from zero by the actual successive overlap shifts. -/
def successiveClusterStarts (shifts : List ℕ) : Finset ℕ :=
  extendSuccessiveStarts {0} 0 shifts

/-- Every sequence of compatible overlap shifts has an acyclic literal window
relation, before any quotient by poset isomorphism. -/
theorem compatibleOverlapShiftSequence_windowPosetLess_irrefl {m n : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ∀ p : Fin n,
      ¬ WindowPosetLess σ (successiveClusterStarts shifts) p p := by
  exact compatibleOverlapShifts_windowPosetLess_irrefl σ {0} 0 shifts
    (by simp) (by simp) (singleton_windowPosetLess_irrefl σ 0) hshifts

/-- Construct the manuscript's compatible word for an arbitrary successive
overlap-shift sequence whenever the chosen ambient length contains every
literal window. -/
theorem exists_word_for_compatibleOverlapShiftSequence {m n : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift)
    (hbound : ∀ i ∈ successiveClusterStarts shifts, i + m ≤ n) :
    ∃ w : Word n n,
      ∀ i ∈ successiveClusterStarts shifts, OccurrenceAt σ w i := by
  have hirr := compatibleOverlapShiftSequence_windowPosetLess_irrefl
    (n := n) σ shifts hshifts
  let w : Word n n := windowChainRankWord σ
    (successiveClusterStarts shifts) hirr
  refine ⟨w, ?_⟩
  exact strict_labeling_selected_occurrences σ
    (successiveClusterStarts shifts) w hbound
    (windowChainRankWord_strict_labeling σ
      (successiveClusterStarts shifts) hirr)

end

/-! ### Successive Clusters -/

section

/-- Extend a literal cluster by one positive proper overlap shift.  The new
selected start is the old final start `N - m` plus `shift`, and the new
cluster length is exactly `N + shift`. -/
theorem clusterStarts_insert_successive {m N shift : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (hshiftPos : 0 < shift)
    (hshiftLt : shift < m) :
    ClusterStarts m (N + shift) (insert (N - m + shift) S) := by
  have hmN : m ≤ N := hS.1
  have hlastMem : N - m ∈ S := hS.2.2.1
  refine ⟨by omega, Finset.mem_insert_of_mem hS.2.1, ?_, ?_, ?_⟩
  · have hfinal : N + shift - m = N - m + shift := by omega
    rw [hfinal]
    exact Finset.mem_insert_self _ _
  · intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · omega
    · have hibound := hS.2.2.2.1 i hi
      omega
  · intro i hi j hj hij hadj
    rw [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi
    · rcases hj with rfl | hj
      · omega
      · have hjbound := hS.2.2.2.1 j hj
        omega
    · rcases hj with rfl | hj
      · have hibound := hS.2.2.2.1 i hi
        have hiLast : i ≤ N - m := by omega
        have hiEq : i = N - m := by
          by_contra hne
          have hbetween : i < N - m ∧ N - m < N - m + shift := by
            omega
          exact hadj (N - m) (Finset.mem_insert_of_mem hlastMem) hbetween
        subst i
        omega
      · exact hS.2.2.2.2 i hi j hj hij
          (fun k hk hbetween =>
            hadj k (Finset.mem_insert_of_mem hk) hbetween)

/-- Iterating the one-window extension preserves the complete paper
`ClusterStarts` invariant.  The final length is the original length plus the
sum of all physical shifts. -/
theorem extendSuccessiveStarts_clusterStarts {m N : ℕ}
    (σ : Pattern m) {S : Finset ℕ} {last : ℕ} (shifts : List ℕ)
    (hS : ClusterStarts m N S) (hlast : last = N - m)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ClusterStarts m (N + shifts.sum)
      (extendSuccessiveStarts S last shifts) := by
  induction shifts generalizing S N last with
  | nil =>
      simpa [extendSuccessiveStarts] using hS
  | cons shift shifts ih =>
      have hshift := hshifts shift (by simp)
      have hmN : m ≤ N := hS.1
      let S' := insert (last + shift) S
      have hstartEq : last + shift = N - m + shift := by
        rw [hlast]
      have hstep : ClusterStarts m (N + shift) S' := by
        simpa [S', hstartEq] using
          clusterStarts_insert_successive hS hshift.1 hshift.2.1
      have hlast' : last + shift = N + shift - m := by
        rw [hlast]
        omega
      have htail : ∀ s ∈ shifts, IsCompatibleOverlapShift σ s := by
        intro s hs
        exact hshifts s (by simp [hs])
      simpa [extendSuccessiveStarts, S', List.sum_cons, Nat.add_assoc] using
        ih hstep hlast' htail

/-- The cumulative physical starts generated from zero satisfy the manuscript's
full cluster invariant at the exact length `m + shifts.sum`. -/
theorem successiveClusterStarts_clusterStarts {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ClusterStarts m (m + shifts.sum) (successiveClusterStarts shifts) := by
  have hbase : ClusterStarts m m ({0} : Finset ℕ) :=
    clusterStarts_at_pattern_length_iff.mpr rfl
  simpa [successiveClusterStarts] using
    extendSuccessiveStarts_clusterStarts σ shifts hbase (by omega) hshifts

/-- The canonical compatible word carried by the physical cluster generated by
the successive shifts.  Its alphabet size equals the exact host length, so no
external labeling premise is hidden. -/
noncomputable def compatibleOverlapShiftClusterWord {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    Word (m + shifts.sum) (m + shifts.sum) :=
  windowChainRankWord σ (successiveClusterStarts shifts)
    (compatibleOverlapShiftSequence_windowPosetLess_irrefl
      (n := m + shifts.sum) σ shifts hshifts)

theorem compatibleOverlapShiftClusterWord_strict_labeling {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    IsStrictWindowLabeling σ (successiveClusterStarts shifts)
      (compatibleOverlapShiftClusterWord σ shifts hshifts) := by
  exact windowChainRankWord_strict_labeling σ
    (successiveClusterStarts shifts)
    (compatibleOverlapShiftSequence_windowPosetLess_irrefl
      (n := m + shifts.sum) σ shifts hshifts)

theorem compatibleOverlapShiftClusterWord_occurrences {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ∀ i ∈ successiveClusterStarts shifts,
      OccurrenceAt σ (compatibleOverlapShiftClusterWord σ shifts hshifts) i := by
  have hcluster := successiveClusterStarts_clusterStarts σ shifts hshifts
  exact strict_labeling_selected_occurrences σ
    (successiveClusterStarts shifts)
    (compatibleOverlapShiftClusterWord σ shifts hshifts)
    hcluster.2.2.2.1
    (compatibleOverlapShiftClusterWord_strict_labeling σ shifts hshifts)

/-- Every physical coordinate of the exact cluster interval is covered by one
of the generated selected windows. -/
theorem successiveClusterStarts_covers_positions {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift)
    (p : ℕ) (hp : p < m + shifts.sum) :
    SelectedCover m (successiveClusterStarts shifts) p := by
  exact clusterStarts_covers_positions
    (successiveClusterStarts_clusterStarts σ shifts hshifts) p hp

/-- A genuine local cluster object for every compatible overlap-shift
sequence.  It retains the exact cumulative start finset, full `ClusterStarts`
proof, canonical literal word and all selected occurrence proofs. -/
noncomputable def localFactorOfCompatibleOverlapShiftSequence {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    LocalFactor (m + shifts.sum) σ :=
  .cluster (m + shifts.sum) (successiveClusterStarts shifts)
    (successiveClusterStarts_clusterStarts σ shifts hshifts)
    (compatibleOverlapShiftClusterWord σ shifts hshifts)
    (compatibleOverlapShiftClusterWord_occurrences σ shifts hshifts)

@[simp] theorem localFactorOfCompatibleOverlapShiftSequence_length {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    (localFactorOfCompatibleOverlapShiftSequence σ shifts hshifts).length =
      m + shifts.sum := rfl

@[simp] theorem localFactorOfCompatibleOverlapShiftSequence_selected {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    (localFactorOfCompatibleOverlapShiftSequence σ shifts hshifts).selected =
      successiveClusterStarts shifts := rfl

theorem localFactorOfCompatibleOverlapShiftSequence_clusterStarts {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) :
    ClusterStarts m
      (localFactorOfCompatibleOverlapShiftSequence σ shifts hshifts).length
      (localFactorOfCompatibleOverlapShiftSequence σ shifts hshifts).selected := by
  exact successiveClusterStarts_clusterStarts σ shifts hshifts

/-- Every start already present remains present after any further successive
extensions. -/
theorem subset_extendSuccessiveStarts (S : Finset ℕ) (last : ℕ)
    (shifts : List ℕ) :
    S ⊆ extendSuccessiveStarts S last shifts := by
  induction shifts generalizing S last with
  | nil =>
      intro i hi
      simpa [extendSuccessiveStarts] using hi
  | cons shift shifts ih =>
      intro i hi
      simp only [extendSuccessiveStarts]
      exact ih (insert (last + shift) S) (last + shift)
        (Finset.mem_insert_of_mem hi)

/-- Necessity along the literal cumulative start construction.  If one word
realizes every selected start, then each physical adjacent overlap in the
input list has agreeing old-suffix/new-prefix order. -/
theorem occurrences_extendSuccessiveStarts_suffixPrefixOrderAgrees
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (last : ℕ)
    (shifts : List ℕ) (hlastMem : last ∈ S)
    (hproper : ∀ shift ∈ shifts, 0 < shift ∧ shift < m)
    (w : Word n d)
    (hocc : ∀ i ∈ extendSuccessiveStarts S last shifts,
      OccurrenceAt σ w i) :
    ∀ shift ∈ shifts, SuffixPrefixOrderAgrees σ shift := by
  induction shifts generalizing S last with
  | nil => simp
  | cons shift shifts ih =>
      let S' := insert (last + shift) S
      have hshift := hproper shift (by simp)
      have hlastFull :
          last ∈ extendSuccessiveStarts S last (shift :: shifts) := by
        simp only [extendSuccessiveStarts]
        exact subset_extendSuccessiveStarts S' (last + shift) shifts
          (Finset.mem_insert_of_mem hlastMem)
      have hnextFull :
          last + shift ∈ extendSuccessiveStarts S last (shift :: shifts) := by
        simp only [extendSuccessiveStarts]
        exact subset_extendSuccessiveStarts S' (last + shift) shifts
          (Finset.mem_insert_self _ _)
      let M : MarkedWord m n d :=
        { pattern := σ
          word := w
          selected := extendSuccessiveStarts S last (shift :: shifts)
          selected_occurs := by
            intro i hi
            exact (mem_occurrenceStarts_iff σ w).mpr (hocc i hi) }
      have hfirst : SuffixPrefixOrderAgrees σ shift :=
        marked_overlap_suffix_prefix_agrees M hlastFull hnextFull rfl hshift.2
      have htailProper : ∀ s ∈ shifts, 0 < s ∧ s < m := by
        intro s hs
        exact hproper s (by simp [hs])
      have htailOcc : ∀ i ∈ extendSuccessiveStarts S' (last + shift) shifts,
          OccurrenceAt σ w i := by
        intro i hi
        exact hocc i (by simpa [S', extendSuccessiveStarts] using hi)
      have htail := ih S' (last + shift) (Finset.mem_insert_self _ _)
        htailProper htailOcc
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hfirst
      · exact htail s hs

/-- Exact compatibility classification for a prescribed sequence of genuine
overlap shifts.  Agreement is equivalent to existence of a literal word with
an occurrence at every cumulative physical start. -/
theorem suffixPrefixAgreements_iff_exists_clusterWord {m : ℕ}
    (σ : Pattern m) (shifts : List ℕ)
    (hproper : ∀ shift ∈ shifts, 0 < shift ∧ shift < m) :
    (∀ shift ∈ shifts, SuffixPrefixOrderAgrees σ shift) ↔
      ∃ w : Word (m + shifts.sum) (m + shifts.sum),
        ∀ i ∈ successiveClusterStarts shifts, OccurrenceAt σ w i := by
  constructor
  · intro hagrees
    have hcompatible : ∀ shift ∈ shifts,
        IsCompatibleOverlapShift σ shift := by
      intro shift hs
      exact ⟨(hproper shift hs).1, hagrees shift hs⟩
    have hcluster := successiveClusterStarts_clusterStarts
      σ shifts hcompatible
    exact exists_word_for_compatibleOverlapShiftSequence σ shifts hcompatible
      hcluster.2.2.2.1
  · rintro ⟨w, hocc⟩
    exact occurrences_extendSuccessiveStarts_suffixPrefixOrderAgrees
      σ {0} 0 shifts (by simp) hproper w
      (by simpa [successiveClusterStarts] using hocc)

end

/-! ### Cluster Shift Extraction -/

section

/-- Adjacent physical differences in a list of starts. -/
def successiveStartGaps : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: successiveStartGaps (b :: rest)

/-- The manuscript's canonical sequence of successive overlap shifts for a
literal selected-start finset. -/
noncomputable def clusterSuccessiveShifts (S : Finset ℕ) : List ℕ :=
  successiveStartGaps (S.sort (· ≤ ·))

/-- Replaying adjacent differences of a nondecreasing literal start list
recovers every listed start, while preserving any already selected starts. -/
theorem extendSuccessiveStarts_successiveStartGaps
    (S : Finset ℕ) (last : ℕ) (tail : List ℕ)
    (hmono : (last :: tail).Pairwise (· ≤ ·)) :
    extendSuccessiveStarts S last (successiveStartGaps (last :: tail)) =
      S ∪ tail.toFinset := by
  induction tail generalizing S last with
  | nil => simp [successiveStartGaps, extendSuccessiveStarts]
  | cons next tail ih =>
      have hlastNext : last ≤ next :=
        (List.pairwise_cons.mp hmono).1 next (by simp)
      have htail : (next :: tail).Pairwise (· ≤ ·) := hmono.tail
      have hadd : last + (next - last) = next := by omega
      simp only [successiveStartGaps, extendSuccessiveStarts]
      rw [hadd, ih (insert next S) next htail]
      ext i
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        List.mem_cons]
      tauto

/-- Sorting a cluster's actual starts begins with its required physical start
zero; no abstract representative or renumbering is introduced. -/
theorem clusterStarts_sort_eq_zero_cons {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) :
    S.sort (· ≤ ·) = 0 :: (S.erase 0).sort (· ≤ ·) := by
  calc
    S.sort (· ≤ ·) = (insert 0 (S.erase 0)).sort (· ≤ ·) := by
      rw [Finset.insert_erase hS.2.1]
    _ = 0 :: (S.erase 0).sort (· ≤ ·) :=
      Finset.sort_insert (r := (· ≤ ·))
        (fun b _ => Nat.zero_le b) (Finset.notMem_erase 0 S)

/-- The canonical cumulative-start replay is exactly the original physical
start finset. -/
theorem successiveClusterStarts_clusterSuccessiveShifts {m N : ℕ}
    {S : Finset ℕ} (hS : ClusterStarts m N S) :
    successiveClusterStarts (clusterSuccessiveShifts S) = S := by
  classical
  have hsort := clusterStarts_sort_eq_zero_cons hS
  have hpair : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have hpairTail : (0 :: (S.erase 0).sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [← hsort]
    exact hpair
  have hreplay := extendSuccessiveStarts_successiveStartGaps
    ({0} : Finset ℕ) 0 ((S.erase 0).sort (· ≤ ·)) hpairTail
  rw [successiveClusterStarts, clusterSuccessiveShifts, hsort]
  rw [hreplay]
  ext i
  simp [hS.2.1]

/-- The final cumulative start remains selected after every extension. -/
theorem final_mem_extendSuccessiveStarts (S : Finset ℕ) (last : ℕ)
    (shifts : List ℕ) (hlast : last ∈ S) :
    last + shifts.sum ∈ extendSuccessiveStarts S last shifts := by
  induction shifts generalizing S last with
  | nil => simpa [extendSuccessiveStarts] using hlast
  | cons shift shifts ih =>
      simp only [extendSuccessiveStarts, List.sum_cons]
      have hnext : last + shift ∈ insert (last + shift) S := by simp
      simpa [Nat.add_assoc] using
        ih (insert (last + shift) S) (last + shift) hnext

/-- Every cumulative start lies at or before the final cumulative start. -/
theorem mem_extendSuccessiveStarts_le_final (S : Finset ℕ) (last : ℕ)
    (shifts : List ℕ) (hS : ∀ i ∈ S, i ≤ last) :
    ∀ i ∈ extendSuccessiveStarts S last shifts,
      i ≤ last + shifts.sum := by
  induction shifts generalizing S last with
  | nil =>
      intro i hi
      simpa [extendSuccessiveStarts] using hS i hi
  | cons shift shifts ih =>
      intro i hi
      simp only [extendSuccessiveStarts] at hi
      have hstep : ∀ j ∈ insert (last + shift) S, j ≤ last + shift := by
        intro j hj
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact le_rfl
        · have := hS j hj
          omega
      have := ih (insert (last + shift) S) (last + shift) hstep i hi
      simpa [List.sum_cons, Nat.add_assoc] using this

/-- The extracted shifts have exactly the original cluster span. -/
theorem clusterSuccessiveShifts_sum {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) :
    m + (clusterSuccessiveShifts S).sum = N := by
  have hreplay := successiveClusterStarts_clusterSuccessiveShifts hS
  have hfinal : (clusterSuccessiveShifts S).sum ∈ S := by
    have hf : (clusterSuccessiveShifts S).sum ∈
        successiveClusterStarts (clusterSuccessiveShifts S) := by
      simpa using! final_mem_extendSuccessiveStarts ({0} : Finset ℕ) 0
        (clusterSuccessiveShifts S) (by simp)
    rw [hreplay] at hf
    exact hf
  have hfinalBound := hS.2.2.2.1 _ hfinal
  have hlastReplay : N - m ∈
      successiveClusterStarts (clusterSuccessiveShifts S) := by
    rw [hreplay]
    exact hS.2.2.1
  have hlastLe := mem_extendSuccessiveStarts_le_final
    ({0} : Finset ℕ) 0 (clusterSuccessiveShifts S)
    (by intro i hi; simpa using hi) (N - m)
    (by simpa [successiveClusterStarts] using hlastReplay)
  omega

/-- Every adjacent difference in a strictly increasing suffix of the complete
sorted start list is a positive proper overlap shift.  The lower-prefix
hypothesis records that omitted earlier starts lie at or before the current
head, so adjacency is proved in the original full finset. -/
theorem successiveStartGaps_proper_aux {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (a : ℕ) (tail : List ℕ)
    (hsub : ∀ i ∈ a :: tail, i ∈ S)
    (hsorted : (a :: tail).Pairwise (· < ·))
    (hbelow : ∀ k ∈ S, k ∉ a :: tail → k ≤ a) :
    ∀ shift ∈ successiveStartGaps (a :: tail),
      0 < shift ∧ shift < m := by
  induction tail generalizing a with
  | nil => simp [successiveStartGaps]
  | cons b rest ih =>
      have hab : a < b :=
        (List.pairwise_cons.mp hsorted).1 b (by simp)
      have hsortedTail : (b :: rest).Pairwise (· < ·) := hsorted.tail
      have hsubTail : ∀ i ∈ b :: rest, i ∈ S := by
        intro i hi
        exact hsub i (by simp [hi])
      have hbelowTail : ∀ k ∈ S, k ∉ b :: rest → k ≤ b := by
        intro k hkS hknot
        by_cases hkfull : k ∈ a :: b :: rest
        · have hka : k = a := by
            simp only [List.mem_cons] at hkfull hknot
            rcases hkfull with hka | hktail
            · exact hka
            · exact (hknot hktail).elim
          subst k
          exact Nat.le_of_lt hab
        · exact le_trans (hbelow k hkS hkfull) (Nat.le_of_lt hab)
      have hadj : ∀ k ∈ S, ¬ (a < k ∧ k < b) := by
        intro k hkS hbetween
        by_cases hkfull : k ∈ a :: b :: rest
        · simp only [List.mem_cons] at hkfull
          rcases hkfull with rfl | rfl | hkrest
          · omega
          · omega
          · have hbk : b < k :=
              (List.pairwise_cons.mp hsortedTail).1 k hkrest
            omega
        · have hka := hbelow k hkS hkfull
          omega
      have haS : a ∈ S := hsub a (by simp)
      have hbS : b ∈ S := hsub b (by simp)
      have hgap : b < a + m :=
        hS.2.2.2.2 a haS b hbS hab hadj
      intro shift hshift
      simp only [successiveStartGaps, List.mem_cons] at hshift
      rcases hshift with rfl | hshift
      · constructor <;> omega
      · exact ih b hsubTail hsortedTail hbelowTail shift hshift

/-- Every shift canonically extracted from a literal cluster is strictly
positive and strictly smaller than the pattern length. -/
theorem clusterSuccessiveShifts_proper {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) :
    ∀ shift ∈ clusterSuccessiveShifts S,
      0 < shift ∧ shift < m := by
  classical
  have hsort := clusterStarts_sort_eq_zero_cons hS
  have hsub : ∀ i ∈ 0 :: (S.erase 0).sort (· ≤ ·), i ∈ S := by
    intro i hi
    have hisort : i ∈ S.sort (· ≤ ·) := by simpa [hsort] using hi
    exact (Finset.mem_sort (r := (· ≤ ·))).mp hisort
  have hsorted : (0 :: (S.erase 0).sort (· ≤ ·)).Pairwise (· < ·) := by
    have hsortedFull := Finset.sortedLT_sort S
    rw [hsort] at hsortedFull
    exact hsortedFull.pairwise
  have hbelow : ∀ k ∈ S,
      k ∉ 0 :: (S.erase 0).sort (· ≤ ·) → k ≤ 0 := by
    intro k hkS hknot
    have hklist : k ∈ 0 :: (S.erase 0).sort (· ≤ ·) := by
      have : k ∈ S.sort (· ≤ ·) :=
        (Finset.mem_sort (r := (· ≤ ·))).mpr hkS
      simpa [hsort] using this
    exact (hknot hklist).elim
  intro shift hshift
  exact successiveStartGaps_proper_aux hS 0
    ((S.erase 0).sort (· ≤ ·)) hsub hsorted hbelow shift
    (by simpa [clusterSuccessiveShifts, hsort] using hshift)

/-- Exact usual successive-overlap classification for an arbitrary literal
cluster start set.  The left side tests the canonically sorted adjacent
physical gaps; the right side is a real word of the original length with an
actual occurrence at every original selected start. -/
theorem clusterStarts_suffixPrefixAgreements_iff_exists_word
    {m N : ℕ} (σ : Pattern m) {S : Finset ℕ}
    (hS : ClusterStarts m N S) :
    (∀ shift ∈ clusterSuccessiveShifts S,
        SuffixPrefixOrderAgrees σ shift) ↔
      ∃ w : Word N N, ∀ i ∈ S, OccurrenceAt σ w i := by
  have hproper := clusterSuccessiveShifts_proper hS
  have hsum := clusterSuccessiveShifts_sum hS
  have hreplay := successiveClusterStarts_clusterSuccessiveShifts hS
  have hclassification := suffixPrefixAgreements_iff_exists_clusterWord
    σ (clusterSuccessiveShifts S) hproper
  rw [hsum, hreplay] at hclassification
  exact hclassification

end

/-! ### Local Sequence Components -/

section

theorem LocalFactor.selected_bound
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ)
    {i : ℕ} (hi : i ∈ F.selected) : i + m ≤ F.length := by
  exact (F.selected_occurs i hi).choose

theorem LocalFactor.cluster_first_selected
    {m d N : ℕ} {σ : Pattern m} (starts : Finset ℕ)
    (hstarts : ClusterStarts m N starts) (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) :
    0 ∈ (LocalFactor.cluster N starts hstarts word hocc).selected :=
  hstarts.2.1

theorem LocalFactor.cluster_last_selected
    {m d N : ℕ} {σ : Pattern m} (starts : Finset ℕ)
    (hstarts : ClusterStarts m N starts) (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) :
    N - m ∈ (LocalFactor.cluster N starts hstarts word hocc).selected :=
  hstarts.2.2.1

theorem LocalFactor.cluster_pattern_le_length
    {m d N : ℕ} {σ : Pattern m} (starts : Finset ℕ)
    (hstarts : ClusterStarts m N starts) (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) :
    m ≤ (LocalFactor.cluster N starts hstarts word hocc).length :=
  hstarts.1

theorem LocalFactor.length_pos
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (F : LocalFactor d σ) : 0 < F.length := by
  cases F with
  | singleton letter => simp [LocalFactor.length]
  | cluster N starts hstarts word hocc =>
      simp only [LocalFactor.length]
      have hmn := hstarts.1
      omega

theorem localFactorSequence_distinct_factor_marks_separated
    {α : Type} {m d : ℕ} {σ : Pattern m}
    (toLocal : α → LocalFactor d σ)
    (pre : List α) (a : α) (mid : List α) (b : α) (_tail : List α)
    {i j : ℕ} (hi : i ∈ (toLocal a).selected)
    (_hj : j ∈ (toLocal b).selected) :
    (pre.map (fun x => (toLocal x).length)).sum + i + m ≤
      ((pre ++ a :: mid).map (fun x => (toLocal x).length)).sum + j := by
  have hibound := (toLocal a).selected_bound hi
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem localFactorSequence_distinct_factor_windows_disjoint
    {α : Type} {m d : ℕ} {σ : Pattern m}
    (toLocal : α → LocalFactor d σ)
    (pre : List α) (a : α) (mid : List α) (b : α) (tail : List α)
    {i j : ℕ} (hi : i ∈ (toLocal a).selected)
    (hj : j ∈ (toLocal b).selected) :
    ¬ WindowsOverlap m
      ((pre.map (fun x => (toLocal x).length)).sum + i)
      (((pre ++ a :: mid).map (fun x => (toLocal x).length)).sum + j) := by
  have hsep := localFactorSequence_distinct_factor_marks_separated
    toLocal pre a mid b tail hi hj
  have horder :
      (pre.map (fun x => (toLocal x).length)).sum + i ≤
      ((pre ++ a :: mid).map (fun x => (toLocal x).length)).sum + j := by
    omega
  rw [windowsOverlap_iff_gap horder]
  omega

theorem localFactorSequence_factor_mark_physical_bound
    {m d : ℕ} {σ : Pattern m}
    (pre : List (LocalFactor d σ)) (F : LocalFactor d σ)
    {i : ℕ} (hi : i ∈ F.selected) :
    (pre.map LocalFactor.length).sum + i + m ≤
      (pre.map LocalFactor.length).sum + F.length := by
  have hibound := F.selected_bound hi
  omega

theorem windowsOverlap_shift
    {m i j : ℕ} (offset : ℕ) (hij : WindowsOverlap m i j) :
    WindowsOverlap m (offset + i) (offset + j) := by
  rcases hij with ⟨p, ⟨hip1, hip2⟩, ⟨hjp1, hjp2⟩⟩
  refine ⟨offset + p, ?_, ?_⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem selectedOverlapLink_shift
    {m i j : ℕ} {S : Finset ℕ} (offset : ℕ)
    (hij : SelectedOverlapLink m S i j) :
    SelectedOverlapLink m (shiftStarts offset S)
      (offset + i) (offset + j) := by
  rcases hij with ⟨hi, hj, hover⟩
  refine ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩,
    Finset.mem_image.mpr ⟨j, hj, rfl⟩, windowsOverlap_shift offset hover⟩

theorem selectedStartConnected_shift
    {m i j : ℕ} {S : Finset ℕ} (offset : ℕ)
    (hij : SelectedStartConnected m S i j) :
    SelectedStartConnected m (shiftStarts offset S)
      (offset + i) (offset + j) := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hlink ih =>
      exact Relation.ReflTransGen.tail ih
        (selectedOverlapLink_shift offset hlink)

theorem clusterFactor_shifted_connected_from_first
    {m d N : ℕ} {σ : Pattern m} (starts : Finset ℕ)
    (hstarts : ClusterStarts m N starts) (word : Word N d)
    (_hocc : ∀ i ∈ starts, OccurrenceAt σ word i)
    (offset j : ℕ) (hj : j ∈ starts) :
    SelectedStartConnected m (shiftStarts offset starts)
      offset (offset + j) := by
  simpa using selectedStartConnected_shift offset
    (clusterStarts_connected_from_first hstarts j hj)

end

/-! ### Local Sequence Indexed -/

section

def localFactorOffsetNat {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : ℕ) : ℕ :=
  ((Fs.take k).map LocalFactor.length).sum

theorem localFactorOffsetNat_zero
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ)) :
    localFactorOffsetNat Fs 0 = 0 := rfl

theorem localFactorOffsetNat_succ_cons
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ)
    (Fs : List (LocalFactor d σ)) (k : ℕ) :
    localFactorOffsetNat (F :: Fs) (k + 1) =
      F.length + localFactorOffsetNat Fs k := by
  simp [localFactorOffsetNat, List.take_succ_cons]

theorem localFactorOffsetNat_next
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ))
    (k : ℕ) (hk : k < Fs.length) :
    localFactorOffsetNat Fs (k + 1) =
      localFactorOffsetNat Fs k + Fs[k].length := by
  induction Fs generalizing k with
  | nil => simp at hk
  | cons F Fs ih =>
      cases k with
      | zero => simp [localFactorOffsetNat]
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
          simp only [localFactorOffsetNat_succ_cons,
            List.getElem_cons_succ]
          rw [ih k hk]
          omega

theorem localFactorOffsetNat_monotone
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ))
    {k l : ℕ} (hkl : k ≤ l) :
    localFactorOffsetNat Fs k ≤ localFactorOffsetNat Fs l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_refl _
  | succ l hkl ih =>
      by_cases hl : l < Fs.length
      · rw [localFactorOffsetNat_next Fs l hl]
        omega
      · have htake : Fs.take (l + 1) = Fs.take l := by
          rw [List.take_of_length_le (by omega)]
          rw [List.take_of_length_le (Nat.le_of_not_gt hl)]
        simpa [localFactorOffsetNat, htake] using ih

theorem localFactorOffsetNat_factor_end_le_later
    {m d : ℕ} {σ : Pattern m} (_hm : 0 < m)
    (Fs : List (LocalFactor d σ)) {k l : ℕ}
    (hk : k < Fs.length) (hkl : k < l) :
    localFactorOffsetNat Fs k + Fs[k].length ≤
      localFactorOffsetNat Fs l := by
  rw [← localFactorOffsetNat_next Fs k hk]
  exact localFactorOffsetNat_monotone Fs (by omega)

theorem indexed_distinct_factor_marks_separated
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) {k l : ℕ}
    (hk : k < Fs.length) (hl : l < Fs.length) (hkl : k < l)
    {i j : ℕ} (hi : i ∈ Fs[k].selected) (_hj : j ∈ Fs[l].selected) :
    localFactorOffsetNat Fs k + i + m ≤
      localFactorOffsetNat Fs l + j := by
  have hibound := Fs[k].selected_bound hi
  have hend := localFactorOffsetNat_factor_end_le_later hm Fs hk hkl
  omega

theorem indexed_distinct_factor_windows_disjoint
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) {k l : ℕ}
    (hk : k < Fs.length) (hl : l < Fs.length) (hkl : k < l)
    {i j : ℕ} (hi : i ∈ Fs[k].selected) (hj : j ∈ Fs[l].selected) :
    ¬ WindowsOverlap m
      (localFactorOffsetNat Fs k + i)
      (localFactorOffsetNat Fs l + j) := by
  have hsep := indexed_distinct_factor_marks_separated hm Fs
    hk hl hkl hi hj
  have horder : localFactorOffsetNat Fs k + i ≤
      localFactorOffsetNat Fs l + j := by omega
  rw [windowsOverlap_iff_gap horder]
  omega

theorem mem_localFactorSequenceSelected_indexed_iff
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ)) (x : ℕ) :
    x ∈ localFactorSequenceSelected Fs ↔
      ∃ (k : ℕ) (hk : k < Fs.length) (i : ℕ),
        i ∈ Fs[k].selected ∧ x = localFactorOffsetNat Fs k + i := by
  induction Fs generalizing x with
  | nil => simp [localFactorSequenceSelected]
  | cons F Fs ih =>
      constructor
      · intro hx
        simp only [localFactorSequenceSelected, Finset.mem_union] at hx
        rcases hx with hx | hx
        · refine ⟨0, by simp, x, ?_, ?_⟩
          · simpa using hx
          · simp [localFactorOffsetNat]
        · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
          rcases (ih y).mp hy with ⟨k, hk, i, hi, hyi⟩
          refine ⟨k + 1, by simp; omega, i, ?_, ?_⟩
          · simpa using hi
          · rw [localFactorOffsetNat_succ_cons]
            omega
      · rintro ⟨k, hk, i, hi, hxi⟩
        cases k with
        | zero =>
            apply Finset.mem_union.mpr
            left
            have hxi0 : x = i := by simpa [localFactorOffsetNat] using hxi
            simpa [hxi0] using hi
        | succ k =>
            have hk' : k < Fs.length := by simpa using hk
            have hi' : i ∈ Fs[k].selected := by simpa using hi
            have hy : localFactorOffsetNat Fs k + i ∈
                localFactorSequenceSelected Fs :=
              (ih _).mpr ⟨k, hk', i, hi', rfl⟩
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            refine ⟨localFactorOffsetNat Fs k + i, hy, ?_⟩
            rw [localFactorOffsetNat_succ_cons] at hxi
            omega

end

/-! ### Local Sequence Path Closure -/

section

def LocalFactorOwner {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k x : ℕ) : Prop :=
  ∃ (hk : k < Fs.length) (i : ℕ),
    i ∈ Fs[k].selected ∧ x = localFactorOffsetNat Fs k + i

theorem mem_localFactorSequenceSelected_iff_owner
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ)) (x : ℕ) :
    x ∈ localFactorSequenceSelected Fs ↔
      ∃ k, LocalFactorOwner Fs k x := by
  rw [mem_localFactorSequenceSelected_indexed_iff]
  constructor
  · rintro ⟨k, hk, i, hi, hxi⟩
    exact ⟨k, hk, i, hi, hxi⟩
  · rintro ⟨k, hk, i, hi, hxi⟩
    exact ⟨k, hk, i, hi, hxi⟩

theorem windowsOverlap_symm
    {m i j : ℕ} (h : WindowsOverlap m i j) :
    WindowsOverlap m j i := by
  rcases h with ⟨p, hip, hjp⟩
  exact ⟨p, hjp, hip⟩

theorem selectedLink_owner_same_factor
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ))
    {x y k l : ℕ}
    (hk : LocalFactorOwner Fs k x)
    (hl : LocalFactorOwner Fs l y)
    (hlink : SelectedOverlapLink m
      (localFactorSequenceSelected Fs) x y) : k = l := by
  rcases hk with ⟨hk, i, hi, rfl⟩
  rcases hl with ⟨hl, j, hj, rfl⟩
  rcases hlink with ⟨_, _, hover⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hlk
  · exact indexed_distinct_factor_windows_disjoint hm Fs hk hl hkl hi hj
      hover
  · have hsym := windowsOverlap_symm hover
    exact indexed_distinct_factor_windows_disjoint hm Fs hl hk hlk hj hi
      hsym

theorem selectedStartConnected_owner_stable
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ))
    {x y k : ℕ} (hx : LocalFactorOwner Fs k x)
    (hxy : SelectedStartConnected m
      (localFactorSequenceSelected Fs) x y) :
    LocalFactorOwner Fs k y := by
  induction hxy with
  | refl => exact hx
  | @tail b c hpath hlink ih =>
      have hy : c ∈ localFactorSequenceSelected Fs := hlink.2.1
      rcases (mem_localFactorSequenceSelected_iff_owner Fs c).mp hy with
        ⟨l, hl⟩
      have hkl := selectedLink_owner_same_factor hm Fs ih hl hlink
      simpa [hkl] using hl

theorem localFactorOwner_unique
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) {k l x : ℕ}
    (hk : LocalFactorOwner Fs k x) (hl : LocalFactorOwner Fs l x) : k = l := by
  have hx : x ∈ localFactorSequenceSelected Fs :=
    (mem_localFactorSequenceSelected_iff_owner Fs x).mpr ⟨k, hk⟩
  exact selectedLink_owner_same_factor hm Fs hk hl
    ⟨hx, hx, x, ⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩

def indexedFactorStarts {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) : Finset ℕ :=
  shiftStarts (localFactorOffsetNat Fs k.val) Fs[k.val].selected

theorem mem_indexedFactorStarts_iff_owner
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ))
    (k : Fin Fs.length) (x : ℕ) :
    x ∈ indexedFactorStarts Fs k ↔ LocalFactorOwner Fs k.val x := by
  constructor
  · rintro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    exact ⟨k.isLt, i, hi, hix.symm⟩
  · rintro ⟨hk, i, hi, hxi⟩
    exact Finset.mem_image.mpr ⟨i, hi, hxi.symm⟩

theorem indexedFactorStarts_subset
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ))
    (k : Fin Fs.length) :
    indexedFactorStarts Fs k ⊆ localFactorSequenceSelected Fs := by
  intro x hx
  exact (mem_localFactorSequenceSelected_iff_owner Fs x).mpr
    ⟨k.val, (mem_indexedFactorStarts_iff_owner Fs k x).mp hx⟩

theorem selectedStartConnected_mono
    {m x y : ℕ} {S T : Finset ℕ} (hST : S ⊆ T)
    (hxy : SelectedStartConnected m S x y) :
    SelectedStartConnected m T x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hlink ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hST hlink.1, hST hlink.2.1, hlink.2.2⟩

theorem localFactor_selected_pairwise_connected
    {m d : ℕ} {σ : Pattern m} (F : LocalFactor d σ)
    {i j : ℕ} (hi : i ∈ F.selected) (hj : j ∈ F.selected) :
    SelectedStartConnected m F.selected i j := by
  cases F with
  | singleton letter => simp [LocalFactor.selected] at hi
  | cluster N S hS word hocc =>
      exact Relation.ReflTransGen.trans
        (selectedStartConnected_symm (clusterStarts_connected_from_first hS i hi))
        (clusterStarts_connected_from_first hS j hj)

theorem indexedFactorStarts_pairwise_connected
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ))
    (k : Fin Fs.length) {x y : ℕ}
    (hx : x ∈ indexedFactorStarts Fs k) (hy : y ∈ indexedFactorStarts Fs k) :
    SelectedStartConnected m (indexedFactorStarts Fs k) x y := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  exact selectedStartConnected_shift (localFactorOffsetNat Fs k.val)
    (localFactor_selected_pairwise_connected Fs[k.val] hi hj)

/-- Every nonempty factor mark set is the entire canonical global component
of each of its marks: a path cannot leave its physical list position. -/
theorem startComponent_eq_indexedFactorStarts
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) {x : ℕ}
    (hx : x ∈ indexedFactorStarts Fs k) :
    startComponent m (localFactorSequenceSelected Fs) x = indexedFactorStarts Fs k := by
  ext y
  constructor
  · intro hy
    exact (mem_indexedFactorStarts_iff_owner Fs k y).mpr
      (selectedStartConnected_owner_stable hm Fs
        ((mem_indexedFactorStarts_iff_owner Fs k x).mp hx)
        (mem_startComponent_iff.mp hy).2)
  · intro hy
    exact mem_startComponent_iff.mpr
      ⟨indexedFactorStarts_subset Fs k hy,
        selectedStartConnected_mono (indexedFactorStarts_subset Fs k)
          (indexedFactorStarts_pairwise_connected Fs k hx hy)⟩

/-- Exact component inventory of any constructed local-factor sequence. -/
theorem selectedComponents_localSequence_iff
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (C : Finset ℕ) :
    C ∈ selectedComponents m (localFactorSequenceSelected Fs) ↔
      ∃ k : Fin Fs.length, (indexedFactorStarts Fs k).Nonempty ∧
        C = indexedFactorStarts Fs k := by
  constructor
  · intro hC
    rcases mem_selectedComponents_iff.mp hC with ⟨x, hx, rfl⟩
    rcases (mem_localFactorSequenceSelected_iff_owner Fs x).mp hx with
      ⟨k, hk, i, hi, hxi⟩
    let pos : Fin Fs.length := ⟨k, hk⟩
    have hxpos : x ∈ indexedFactorStarts Fs pos :=
      (mem_indexedFactorStarts_iff_owner Fs pos x).mpr ⟨hk, i, hi, hxi⟩
    exact ⟨pos, ⟨x, hxpos⟩, startComponent_eq_indexedFactorStarts hm Fs pos hxpos⟩
  · rintro ⟨k, ⟨x, hx⟩, rfl⟩
    exact mem_selectedComponents_iff.mpr
      ⟨x, indexedFactorStarts_subset Fs k hx,
        (startComponent_eq_indexedFactorStarts hm Fs k hx).symm⟩

theorem indexedFactorStarts_disjoint
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) {k l : Fin Fs.length} (hkl : k ≠ l) :
    Disjoint (indexedFactorStarts Fs k) (indexedFactorStarts Fs l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hkl (Fin.ext (localFactorOwner_unique hm Fs
    ((mem_indexedFactorStarts_iff_owner Fs k x).mp hx)
    ((mem_indexedFactorStarts_iff_owner Fs l x).mp hy)))

theorem constructed_localSequence_components_exact
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (C : Finset ℕ) :
    C ∈ selectedComponents m (localFactorSequenceSelected Fs) ↔
      ∃ k : Fin Fs.length, (indexedFactorStarts Fs k).Nonempty ∧
        C = indexedFactorStarts Fs k :=
  selectedComponents_localSequence_iff hm Fs C

theorem constructed_localSequence_selected_union
    {m d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor d σ)) :
    (selectedComponents m (localFactorSequenceSelected Fs)).biUnion id =
      localFactorSequenceSelected Fs := by
  exact selectedComponents_union_eq m
    (localFactorSequenceSelected Fs)

theorem constructed_cluster_factor_has_exact_component
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ))
    {k : Fin Fs.length} (hF : (Fs[k.val]).selected.Nonempty) :
    ∃ C ∈ selectedComponents m (localFactorSequenceSelected Fs),
      C = indexedFactorStarts Fs k := by
  rcases hF with ⟨i, hi⟩
  have hShifted : (indexedFactorStarts Fs k).Nonempty := by
    refine ⟨localFactorOffsetNat Fs k.val + i, ?_⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  exact ⟨indexedFactorStarts Fs k,
    (constructed_localSequence_components_exact hm Fs
      (indexedFactorStarts Fs k)).mpr ⟨k, hShifted, rfl⟩, rfl⟩

end

/-! ### Local Sequence Extraction Geometry -/

section

def localFactorGeometryAt {m d : ℕ} {σ : Pattern m}
    (offset : ℕ) (F : LocalFactor d σ) : GeometryPiece :=
  match F with
  | .singleton _ => ⟨offset, offset + 1, ∅, true⟩
  | .cluster N starts _ _ _ =>
      ⟨offset, offset + N, shiftStarts offset starts, false⟩

@[simp] theorem localFactorGeometryAt_start
    {m d : ℕ} {σ : Pattern m} (offset : ℕ) (F : LocalFactor d σ) :
    (localFactorGeometryAt offset F).start = offset := by
  cases F <;> rfl

@[simp] theorem localFactorGeometryAt_stop
    {m d : ℕ} {σ : Pattern m} (offset : ℕ) (F : LocalFactor d σ) :
    (localFactorGeometryAt offset F).stop = offset + F.length := by
  cases F <;> rfl

@[simp] theorem localFactorGeometryAt_length
    {m d : ℕ} {σ : Pattern m} (offset : ℕ) (F : LocalFactor d σ) :
    (localFactorGeometryAt offset F).stop -
        (localFactorGeometryAt offset F).start = F.length := by
  simp

theorem localFactorPackedWord_lengths
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    (Fs.map LocalFactor.packedWord).map Sigma.fst =
      Fs.map LocalFactor.length := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      change F.length ::
          (Fs.map LocalFactor.packedWord).map Sigma.fst =
        F.length :: Fs.map LocalFactor.length
      exact congrArg (List.cons F.length) ih

theorem shiftStarts_nonempty {offset : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty) : (shiftStarts offset S).Nonempty := by
  rcases hS with ⟨i, hi⟩
  exact ⟨offset + i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

theorem shiftStarts_min_eq_offset {offset : ℕ} {S : Finset ℕ}
    (hzero : 0 ∈ S) :
    (shiftStarts offset S).min'
      (shiftStarts_nonempty ⟨0, hzero⟩) = offset := by
  apply (Finset.min'_eq_iff
    (s := shiftStarts offset S)
    (H := shiftStarts_nonempty ⟨0, hzero⟩) offset).2
  constructor
  · exact Finset.mem_image.mpr ⟨0, hzero, by simp⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    omega

theorem shiftStarts_max_eq_offset_add {offset top : ℕ} {S : Finset ℕ}
    (htop : top ∈ S) (hbound : ∀ i ∈ S, i ≤ top) :
    (shiftStarts offset S).max'
      (shiftStarts_nonempty ⟨top, htop⟩) = offset + top := by
  apply (Finset.max'_eq_iff
    (s := shiftStarts offset S)
    (H := shiftStarts_nonempty ⟨top, htop⟩) (offset + top)).2
  constructor
  · exact Finset.mem_image.mpr ⟨top, htop, rfl⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    exact Nat.add_le_add_left (hbound i hi) offset

theorem indexedFactorStarts_min_eq_offset
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (hzero : 0 ∈ Fs[k.val].selected) :
    (indexedFactorStarts Fs k).min'
      (shiftStarts_nonempty ⟨0, hzero⟩) =
        localFactorOffsetNat Fs k.val := by
  exact shiftStarts_min_eq_offset hzero

theorem indexedFactorStarts_max_eq_cluster_end
    {m d N : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (starts : Finset ℕ) (hstarts : ClusterStarts m N starts)
    (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i)
    (hfactor : Fs[k.val] = .cluster N starts hstarts word hocc) :
    (indexedFactorStarts Fs k).max'
      (shiftStarts_nonempty
        ⟨N - m, by simpa [hfactor] using! hstarts.2.2.1⟩) =
      localFactorOffsetNat Fs k.val + (N - m) := by
  apply shiftStarts_max_eq_offset_add
  · simpa [hfactor] using! hstarts.2.2.1
  · intro i hi
    have hibound := hstarts.2.2.2.1 i (by simpa [hfactor] using! hi)
    omega

/-- A cluster factor in an arbitrary local-factor sequence is recovered as
one canonical selected component with exactly its shifted starts and its true
half-open physical interval. -/
theorem indexed_cluster_factor_geometry_exact
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (hselected : Fs[k.val].selected.Nonempty) :
    ∃ C : {C : Finset ℕ //
        C ∈ selectedComponents m (localFactorSequenceSelected Fs)},
      C.val = indexedFactorStarts Fs k ∧
      componentGeometryPiece m C =
        localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val] := by
  cases hfactor : Fs[k.val] with
  | singleton letter =>
      simp [LocalFactor.selected, hfactor] at hselected
  | cluster N starts hstarts word hocc =>
      have hzero : 0 ∈ Fs[k.val].selected := by
        simpa [hfactor] using! hstarts.2.1
      have hlast : N - m ∈ Fs[k.val].selected := by
        simpa [hfactor] using! hstarts.2.2.1
      have hnonempty : (indexedFactorStarts Fs k).Nonempty :=
        shiftStarts_nonempty ⟨0, hzero⟩
      have hcomponent : indexedFactorStarts Fs k ∈
          selectedComponents m (localFactorSequenceSelected Fs) :=
        (constructed_localSequence_components_exact hm Fs
          (indexedFactorStarts Fs k)).mpr ⟨k, hnonempty, rfl⟩
      let C : {C : Finset ℕ //
          C ∈ selectedComponents m (localFactorSequenceSelected Fs)} :=
        ⟨indexedFactorStarts Fs k, hcomponent⟩
      refine ⟨C, rfl, ?_⟩
      have hmin : C.val.min' (selectedComponent_nonempty C.property) =
          localFactorOffsetNat Fs k.val :=
        indexedFactorStarts_min_eq_offset Fs k hzero
      have hmax : C.val.max' (selectedComponent_nonempty C.property) =
            localFactorOffsetNat Fs k.val + (N - m) := by
        apply (Finset.max'_eq_iff
          (s := C.val)
          (H := selectedComponent_nonempty C.property)
          (localFactorOffsetNat Fs k.val + (N - m))).2
        constructor
        · exact Finset.mem_image.mpr
            ⟨N - m, by simpa [hfactor] using! hstarts.2.2.1, rfl⟩
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
          have hibound := hstarts.2.2.2.1 i
            (by simpa [hfactor] using! hi)
          omega
      have hstop : C.val.max' (selectedComponent_nonempty C.property) + m =
          localFactorOffsetNat Fs k.val + N := by
        rw [hmax]
        have hmn : m ≤ N := hstarts.1
        omega
      have hCstarts : C.val = shiftStarts
          (localFactorOffsetNat Fs k.val) starts := by
        simp [C, indexedFactorStarts, hfactor, LocalFactor.selected]
      simp only [componentGeometryPiece, localFactorGeometryAt]
      rw [hmin, hstop, hCstarts]

theorem localFactorOffsetNat_at_length
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    localFactorOffsetNat Fs Fs.length =
      (Fs.map LocalFactor.length).sum := by
  simp [localFactorOffsetNat]

theorem indexed_factor_end_le_fold_length
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) :
    localFactorOffsetNat Fs k.val + Fs[k.val].length ≤
      (localFactorSequenceFold Fs).1 := by
  rw [← localFactorOffsetNat_next Fs k.val k.isLt]
  rw [localFactorSequenceFold_length, ← localFactorOffsetNat_at_length Fs]
  exact localFactorOffsetNat_monotone Fs (by omega)

/-- The packed host reads the original indexed local factor letter for letter
at its cumulative physical offset. -/
theorem localFactorSequenceFold_indexed_eval
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (q : Fin Fs[k.val].length) :
    (localFactorSequenceFold Fs).2
        ⟨localFactorOffsetNat Fs k.val + q.val, by
          have hend := indexed_factor_end_le_fold_length Fs k
          omega⟩ =
      Fs[k.val].word q := by
  have hdecomp : Fs = Fs.take k.val ++
      Fs[k.val] :: Fs.drop (k.val + 1) := by
    calc
      Fs = Fs.take k.val ++ Fs.drop k.val :=
        (List.take_append_drop k.val Fs).symm
      _ = Fs.take k.val ++ Fs[k.val] :: Fs.drop (k.val + 1) := by
        rw [List.cons_getElem_drop_succ (h := k.isLt)]
  have hmap : Fs.map LocalFactor.packedWord =
      (Fs.take k.val).map LocalFactor.packedWord ++
        Fs[k.val].packedWord ::
          (Fs.drop (k.val + 1)).map LocalFactor.packedWord := by
    simpa only [List.map_append, List.map_cons] using
      congrArg (List.map LocalFactor.packedWord) hdecomp
  let rhs : List (PackedWord d) :=
    (Fs.take k.val).map LocalFactor.packedWord ++
      Fs[k.val].packedWord ::
        (Fs.drop (k.val + 1)).map LocalFactor.packedWord
  have hu : localFactorOffsetNat Fs k.val + q.val <
      (packedFold (Fs.map LocalFactor.packedWord)).1 := by
    change localFactorOffsetNat Fs k.val + q.val <
      (localFactorSequenceFold Fs).1
    have hend := indexed_factor_end_le_fold_length Fs k
    omega
  have hv : localFactorOffsetNat Fs k.val + q.val <
      (packedFold rhs).1 := by
    change localFactorOffsetNat Fs k.val + q.val <
      (packedFold ((Fs.take k.val).map LocalFactor.packedWord ++
        Fs[k.val].packedWord ::
          (Fs.drop (k.val + 1)).map LocalFactor.packedWord)).1
    have hlen := congrArg
      (fun L : List (PackedWord d) => (packedFold L).1) hmap
    change (packedFold (Fs.map LocalFactor.packedWord)).1 =
      (packedFold ((Fs.take k.val).map LocalFactor.packedWord ++
        Fs[k.val].packedWord ::
          (Fs.drop (k.val + 1)).map LocalFactor.packedWord)).1 at hlen
    exact lt_of_lt_of_le hu hlen.le
  have htransport := packedFold_pointwise_of_eq hmap
    (localFactorOffsetNat Fs k.val + q.val) hu hv
  have hprefix := packedFold_prefix_eval
      ((Fs.take k.val).map LocalFactor.packedWord)
      Fs[k.val].packedWord
      ((Fs.drop (k.val + 1)).map LocalFactor.packedWord) q
  have hpre :
      (List.map Sigma.fst
      ((Fs.take k.val).map LocalFactor.packedWord)).sum =
        localFactorOffsetNat Fs k.val := by
    have hlengths := localFactorPackedWord_lengths (Fs.take k.val)
    exact congrArg (fun L : List ℕ => L.sum) hlengths
  have hprefBound :
      (List.map Sigma.fst
        ((Fs.take k.val).map LocalFactor.packedWord)).sum + q.val <
        (packedFold rhs).1 := by
    rw [hpre]
    exact hv
  let qi : Fin (packedFold rhs).1 :=
    ⟨(List.map Sigma.fst
      ((Fs.take k.val).map LocalFactor.packedWord)).sum + q.val,
      hprefBound⟩
  have hprefixTyped : (packedFold rhs).2 qi = Fs[k.val].word q := by
    simpa only [rhs, qi, LocalFactor.packedWord] using! hprefix
  have hidx :
      (⟨localFactorOffsetNat Fs k.val + q.val, hv⟩ :
        Fin (packedFold rhs).1) = qi := by
    apply Fin.ext
    dsimp [qi]
    rw [hpre]
  exact htransport.trans (hidx ▸ hprefixTyped)

/-- The canonical physical interval attached to an indexed factor slices the
constructed host back to that factor's literal word without relabeling. -/
theorem indexed_localFactorGeometry_slice_word
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (q : Fin Fs[k.val].length) :
    geometryPieceSlice (localFactorSequenceFold Fs).2
        (localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val])
        (by
          rw [localFactorGeometryAt_start, localFactorGeometryAt_stop]
          exact Nat.lt_add_of_pos_right (Fs[k.val].length_pos hm))
        (by
          rw [localFactorGeometryAt_stop]
          exact indexed_factor_end_le_fold_length Fs k)
        ⟨q.val, by simp⟩ =
      Fs[k.val].word q := by
  rw [geometryPieceSlice_letter]
  simpa using localFactorSequenceFold_indexed_eval Fs k q

/-- The physical position occupied by a singleton local factor is not covered
by any selected window of the constructed marked word. -/
theorem indexed_singleton_position_uncovered
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (letter : Fin d)
    (hfactor : Fs[k.val] = .singleton letter)
    (p : Fin (localFactorSequenceFold Fs).1)
    (hp : p.val = localFactorOffsetNat Fs k.val) :
    p ∈ uncoveredPositions (localFactorSequenceFold Fs).1 m
      (localFactorSequenceSelected Fs) := by
  apply mem_uncoveredPositions_iff.mpr
  rintro ⟨x, hx, hxp, hpx⟩
  rcases (mem_localFactorSequenceSelected_indexed_iff Fs x).mp hx with
    ⟨l, hl, j, hj, hxj⟩
  rcases lt_trichotomy l k.val with hlk | hlk | hlk
  · have hjbound := Fs[l].selected_bound hj
    have hend := localFactorOffsetNat_factor_end_le_later hm Fs hl hlk
    rw [hp, hxj] at hpx
    omega
  · subst l
    simp [hfactor, LocalFactor.selected] at hj
  · have hend := localFactorOffsetNat_factor_end_le_later hm Fs k.isLt hlk
    have hlen : Fs[k.val].length = 1 := by
      simp [hfactor, LocalFactor.length]
    rw [hp, hxj] at hxp
    omega

/-- Every singleton factor yields the canonical uncovered singleton geometry
at its exact cumulative physical offset. -/
theorem indexed_singleton_factor_geometry_exact
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (letter : Fin d)
    (hfactor : Fs[k.val] = .singleton letter) :
    ∃ p : Fin (localFactorSequenceFold Fs).1,
      p.val = localFactorOffsetNat Fs k.val ∧
      p ∈ uncoveredPositions (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs) ∧
      singletonGeometryPiece p =
        localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val] := by
  have hend := indexed_factor_end_le_fold_length Fs k
  have hlen : Fs[k.val].length = 1 := by
    simp [hfactor, LocalFactor.length]
  let p : Fin (localFactorSequenceFold Fs).1 :=
    ⟨localFactorOffsetNat Fs k.val, by omega⟩
  refine ⟨p, rfl, indexed_singleton_position_uncovered hm Fs k letter
    hfactor p rfl, ?_⟩
  simp [p, singletonGeometryPiece, localFactorGeometryAt, hfactor]

/-- Every indexed source factor supplies an actual canonical geometry piece of
the constructed marked word. -/
theorem indexed_localFactorGeometry_mem_geometryPieces
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) :
    localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val] ∈
      geometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs) := by
  cases hfactor : Fs[k.val] with
  | singleton letter =>
      rcases indexed_singleton_factor_geometry_exact hm Fs k letter hfactor with
        ⟨p, hpval, hpuncovered, hpgeom⟩
      have hpgeom' : singletonGeometryPiece p =
          localFactorGeometryAt (localFactorOffsetNat Fs k.val)
            (.singleton letter : LocalFactor d σ) := by
        simpa [hfactor] using hpgeom
      rw [← hpgeom']
      exact (mem_geometryPieces_iff _).mpr
        (Or.inl ⟨p, hpuncovered, rfl⟩)
  | cluster N starts hstarts word hocc =>
      have hselected : Fs[k.val].selected.Nonempty := by
        exact ⟨0, by simpa [hfactor] using! hstarts.2.1⟩
      rcases indexed_cluster_factor_geometry_exact hm Fs k hselected with
        ⟨C, hCstarts, hCgeom⟩
      have hCgeom' : componentGeometryPiece m C =
          localFactorGeometryAt (localFactorOffsetNat Fs k.val)
            (.cluster N starts hstarts word hocc : LocalFactor d σ) := by
        simpa [hfactor] using hCgeom
      rw [← hCgeom']
      exact (mem_geometryPieces_iff _).mpr (Or.inr ⟨C, rfl⟩)

/-- The same indexed physical piece occurs in the canonical left-to-right
ordered piece list used by extraction. -/
theorem indexed_localFactorGeometry_mem_orderedGeometryPieces
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) :
    localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val] ∈
      orderedGeometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs) := by
  let M := markedWordOfLocalFactorSequence σ Fs
  have hmem := indexed_localFactorGeometry_mem_geometryPieces hm Fs k
  exact marked_orderedGeometryPieces_complete M hm hmem

end

/-! ### Local Sequence Extraction Order -/

section

/-- Every physical host coordinate belongs to one indexed factor interval. -/
theorem exists_indexed_factor_interval
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (p : ℕ)
    (hp : p < (localFactorSequenceFold Fs).1) :
    ∃ k : Fin Fs.length,
      localFactorOffsetNat Fs k.val ≤ p ∧
      p < localFactorOffsetNat Fs k.val + Fs[k.val].length := by
  induction Fs generalizing p with
  | nil =>
      simp [localFactorSequenceFold, packedFold, emptyPackedWord] at hp
  | cons F Fs ih =>
      by_cases hhead : p < F.length
      · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
        · simp [localFactorOffsetNat]
        · simpa [localFactorOffsetNat] using hhead
      · have htail : p - F.length < (localFactorSequenceFold Fs).1 := by
          rw [localFactorSequenceFold_length] at hp ⊢
          simp only [List.map_cons, List.sum_cons] at hp
          omega
        rcases ih (p - F.length) htail with ⟨k, hklo, hkhi⟩
        let k' : Fin (F :: Fs).length := ⟨k.val + 1, by simp⟩
        refine ⟨k', ?_, ?_⟩
        · simp only [k', localFactorOffsetNat_succ_cons]
          omega
        · simp only [k', localFactorOffsetNat_succ_cons]
          change p < F.length + localFactorOffsetNat Fs k.val +
            Fs[k.val].length
          omega

/-- Every physical point of a cluster factor interval is covered by one of
that factor's actual shifted selected windows in the global marked word. -/
theorem indexed_cluster_interval_selectedCover
    {m d N : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (starts : Finset ℕ) (hstarts : ClusterStarts m N starts)
    (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i)
    (hfactor : Fs[k.val] = .cluster N starts hstarts word hocc)
    {p : ℕ}
    (hplo : localFactorOffsetNat Fs k.val ≤ p)
    (hphi : p < localFactorOffsetNat Fs k.val + N) :
    SelectedCover m (localFactorSequenceSelected Fs) p := by
  let q := p - localFactorOffsetNat Fs k.val
  have hqN : q < N := by
    dsimp [q]
    omega
  rcases clusterStarts_covers_positions hstarts q hqN with
    ⟨i, hi, hiq, hqi⟩
  refine ⟨localFactorOffsetNat Fs k.val + i, ?_, ?_, ?_⟩
  · apply indexedFactorStarts_subset Fs k
    exact Finset.mem_image.mpr
      ⟨i, by simpa [hfactor] using! hi, rfl⟩
  · dsimp [q] at hiq
    omega
  · dsimp [q] at hqi
    omega

/-- Every canonical singleton/component geometry of the constructed marked
word comes from one and only one indexed source-factor geometry. -/
theorem mem_geometryPieces_iff_indexed_localFactorGeometry
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (P : GeometryPiece) :
    P ∈ geometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs) ↔
      ∃ k : Fin Fs.length,
        P = localFactorGeometryAt
          (localFactorOffsetNat Fs k.val) Fs[k.val] := by
  constructor
  · intro hP
    rcases (mem_geometryPieces_iff P).mp hP with
      ⟨p, hpuncovered, rfl⟩ | ⟨C, rfl⟩
    · rcases exists_indexed_factor_interval Fs p.val p.isLt with
        ⟨k, hklo, hkhi⟩
      cases hfactor : Fs[k.val] with
      | singleton letter =>
          have hlen : Fs[k.val].length = 1 := by
            simp [hfactor, LocalFactor.length]
          have hpval : p.val = localFactorOffsetNat Fs k.val := by omega
          refine ⟨k, ?_⟩
          simp [singletonGeometryPiece, localFactorGeometryAt, hfactor,
            hpval]
      | cluster N starts hstarts word hocc =>
          have hcover : SelectedCover m
              (localFactorSequenceSelected Fs) p.val :=
            indexed_cluster_interval_selectedCover Fs k starts hstarts
              word hocc hfactor hklo (by simpa [hfactor] using! hkhi)
          exact (mem_uncoveredPositions_iff.mp hpuncovered hcover).elim
    · rcases (constructed_localSequence_components_exact hm Fs C.val).mp
          C.property with ⟨k, hnonempty, hCeq⟩
      have hselected : Fs[k.val].selected.Nonempty := by
        rcases hnonempty with ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
        exact ⟨i, hi⟩
      rcases indexed_cluster_factor_geometry_exact hm Fs k hselected with
        ⟨D, hDeq, hDgeom⟩
      have hCD : C = D := by
        apply Subtype.ext
        exact hCeq.trans hDeq.symm
      subst D
      exact ⟨k, hDgeom⟩
  · rintro ⟨k, rfl⟩
    exact indexed_localFactorGeometry_mem_geometryPieces hm Fs k

def indexedLocalFactorGeometries
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) : List GeometryPiece :=
  List.ofFn fun k : Fin Fs.length =>
    localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val]

theorem mem_indexedLocalFactorGeometries_iff
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (P : GeometryPiece) :
    P ∈ indexedLocalFactorGeometries Fs ↔
      ∃ k : Fin Fs.length,
        P = localFactorGeometryAt
          (localFactorOffsetNat Fs k.val) Fs[k.val] := by
  simp [indexedLocalFactorGeometries, List.mem_ofFn', eq_comm]

/-- Distinct source indices have distinct physical factor geometries.  The
argument uses the positive length of the earlier literal factor, so repeated
equal factor values remain distinct by cumulative position. -/
theorem indexedLocalFactorGeometry_injective
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) :
    Function.Injective (fun k : Fin Fs.length =>
      localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val]) := by
  intro k l hgeom
  apply Fin.ext
  have hstart : localFactorOffsetNat Fs k.val =
      localFactorOffsetNat Fs l.val := by
    simpa only [localFactorGeometryAt_start] using
      congrArg GeometryPiece.start hgeom
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hlk
  · have hend := localFactorOffsetNat_factor_end_le_later hm Fs
      k.isLt hkl
    have hpos := Fs[k.val].length_pos hm
    omega
  · have hend := localFactorOffsetNat_factor_end_le_later hm Fs
      l.isLt hlk
    have hpos := Fs[l.val].length_pos hm
    omega

theorem indexedLocalFactorGeometries_nodup
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) :
    (indexedLocalFactorGeometries Fs).Nodup := by
  exact List.nodup_ofFn_ofInjective
    (indexedLocalFactorGeometry_injective hm Fs)

/-- The source-indexed factor geometries are already in physical left-to-right
order; no sorting or value-based tie breaker is introduced. -/
theorem indexedLocalFactorGeometries_pairwise_start
    {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) :
    (indexedLocalFactorGeometries Fs).Pairwise
      (fun P Q => P.start ≤ Q.start) := by
  rw [indexedLocalFactorGeometries, List.pairwise_ofFn]
  intro k l hkl
  simp only [localFactorGeometryAt_start]
  exact localFactorOffsetNat_monotone Fs (Nat.le_of_lt hkl)

theorem indexedLocalFactorGeometries_perm_orderedGeometryPieces
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) :
    List.Perm (indexedLocalFactorGeometries Fs)
      (orderedGeometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs)) := by
  let M := markedWordOfLocalFactorSequence σ Fs
  have hleft := indexedLocalFactorGeometries_nodup hm Fs
  have hright :
      (orderedGeometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs)).Nodup := by
    simpa [M, markedWordOfLocalFactorSequence] using
      orderedGeometryPieces_nodup M hm
  apply (List.perm_ext_iff_of_nodup hleft hright).2
  intro P
  calc
    P ∈ indexedLocalFactorGeometries Fs ↔
        ∃ k : Fin Fs.length,
          P = localFactorGeometryAt
            (localFactorOffsetNat Fs k.val) Fs[k.val] :=
      mem_indexedLocalFactorGeometries_iff Fs P
    _ ↔ P ∈ geometryPieces (localFactorSequenceFold Fs).1 m
          (localFactorSequenceSelected Fs) :=
      (mem_geometryPieces_iff_indexed_localFactorGeometry hm Fs P).symm
    _ ↔ P ∈ orderedGeometryPieces (localFactorSequenceFold Fs).1 m
          (localFactorSequenceSelected Fs) := by
      simpa [M, markedWordOfLocalFactorSequence] using
        (marked_orderedGeometryPieces_iff M hm P).symm

/-- Exact list equality: canonical extraction reads the indexed literal source
factors in their original cumulative-offset order. -/
theorem indexedLocalFactorGeometries_eq_orderedGeometryPieces
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) :
    indexedLocalFactorGeometries Fs =
      orderedGeometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs) := by
  let M := markedWordOfLocalFactorSequence σ Fs
  have hleft := indexedLocalFactorGeometries_pairwise_start Fs
  have hright :
      (orderedGeometryPieces (localFactorSequenceFold Fs).1 m
        (localFactorSequenceSelected Fs)).Pairwise
          (fun P Q => P.start ≤ Q.start) := by
    have hstarts := orderedPieceStarts_pairwise
      (localFactorSequenceFold Fs).1 m (localFactorSequenceSelected Fs)
    have hmap := orderedGeometryPieces_start_map M hm
    change (orderedGeometryPieces (localFactorSequenceFold Fs).1 m
      (localFactorSequenceSelected Fs)).map GeometryPiece.start =
        orderedPieceStarts (localFactorSequenceFold Fs).1 m
          (localFactorSequenceSelected Fs) at hmap
    rw [← hmap] at hstarts
    simpa only [List.pairwise_map] using hstarts
  have hperm :=
    indexedLocalFactorGeometries_perm_orderedGeometryPieces hm Fs
  apply List.Perm.eq_of_pairwise
    (le := fun P Q : GeometryPiece => P.start ≤ Q.start)
  · intro P Q hP hQ hPQ hQP
    apply marked_geometryPieces_start_injective M hm
    · exact (mem_geometryPieces_iff_indexed_localFactorGeometry hm Fs P).2
        ((mem_indexedLocalFactorGeometries_iff Fs P).1 hP)
    · exact orderedGeometryPieces_mem hQ
    · omega
  · exact hleft
  · exact hright
  · exact hperm

end

/-! ### Piece Local -/

section

theorem markedPiecePackedWord_literal_slice
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m M.selected) :
    (markedPiecePackedWord M hm P hP).2 =
      geometryPieceSlice M.word P
        (marked_geometryPiece_valid M hm P
          (orderedGeometryPieces_mem hP)).1
        (marked_geometryPiece_valid M hm P
          (orderedGeometryPieces_mem hP)).2 := by
  funext i
  exact markedPiecePackedWord_letter M hm P hP i

theorem orderedPiecePackedWords_literal_slice_lengths
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    ((orderedPiecePackedWords M hm).map Sigma.fst).sum =
      ((orderedGeometryPieces n m M.selected).attach.map
        (fun P => P.1.stop - P.1.start)).sum := by
  exact orderedPiecePackedWords_length_sum M hm

end

/-! ### Invertibility of the marked factorization -/

section

theorem shiftStarts_injective (offset : ℕ) :
    Function.Injective (shiftStarts offset) := by
  intro S T h
  exact Finset.image_injective (fun a b hab => Nat.add_left_cancel hab) h

@[simp] theorem localFactorGeometryAt_selectedStarts
    {m d : ℕ} {σ : Pattern m} (offset : ℕ) (F : LocalFactor d σ) :
    (localFactorGeometryAt offset F).selectedStarts =
      shiftStarts offset F.selected := by
  cases F <;> rfl

/-- Literal local factors are determined by their full dependent word and
their complete selected-start finset. -/
theorem LocalFactor.eq_of_packedWord_eq_selected_eq
    {m d : ℕ} {σ : Pattern m} (F G : LocalFactor d σ)
    (hp : F.packedWord = G.packedWord)
    (hs : F.selected = G.selected) : F = G := by
  cases F with
  | singleton a =>
      cases G with
      | singleton b =>
          have hfun : (fun _ : Fin 1 => a) = (fun _ : Fin 1 => b) := by
            exact heq_iff_eq.mp (Sigma.ext_iff.mp hp).2
          have hab : a = b := congrFun hfun ⟨0, by omega⟩
          cases hab
          rfl
      | cluster N starts hstarts word hocc =>
          simp only [LocalFactor.selected] at hs
          have hz : 0 ∈ (∅ : Finset ℕ) := by
            simpa [hs] using hstarts.2.1
          simp at hz
  | cluster N starts hstarts word hocc =>
      cases G with
      | singleton b =>
          simp only [LocalFactor.selected] at hs
          have hz : 0 ∈ (∅ : Finset ℕ) := by
            simpa [← hs] using hstarts.2.1
          simp at hz
      | cluster N' starts' hstarts' word' hocc' =>
          simp only [LocalFactor.packedWord, LocalFactor.length,
            LocalFactor.word] at hp
          simp only [LocalFactor.selected] at hs
          subst starts'
          cases hp
          rfl

/-- The packed word read from an indexed canonical geometry is exactly the
source factor's dependent literal word. -/
theorem indexed_markedPiecePackedWord_eq
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length) :
    let M := markedWordOfLocalFactorSequence σ Fs
    markedPiecePackedWord M hm
        (localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val])
        (indexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k) =
      Fs[k.val].packedWord := by
  let M := markedWordOfLocalFactorSequence σ Fs
  let P := localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val]
  let hP : P ∈ orderedGeometryPieces (localFactorSequenceFold Fs).1 m
      (localFactorSequenceSelected Fs) :=
    indexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k
  have hlen : (markedPiecePackedWord M hm P hP).1 =
      Fs[k.val].packedWord.1 := by
    calc
      (markedPiecePackedWord M hm P hP).1 = P.stop - P.start :=
        markedPiecePackedWord_length M hm P hP
      _ = Fs[k.val].length := by simp [P]
      _ = Fs[k.val].packedWord.1 := rfl
  have hword : ∀ q : Fin (markedPiecePackedWord M hm P hP).1,
      (markedPiecePackedWord M hm P hP).2 q =
        Fs[k.val].packedWord.2
          ⟨q.val, by simpa [hlen] using q.isLt⟩ := by
    intro q
    have hslice := markedPiecePackedWord_literal_slice M hm P hP
    have hletter := congrFun hslice q
    let qF : Fin Fs[k.val].length :=
      ⟨q.val, by
        have hqPacked : q.val < Fs[k.val].packedWord.1 := by
          exact hlen ▸ q.isLt
        simpa [LocalFactor.packedWord] using hqPacked⟩
    have hindexed := indexed_localFactorGeometry_slice_word hm Fs k qF
    exact hletter.trans (by
      simpa [M, P, qF, LocalFactor.packedWord] using! hindexed)
  exact packedWord_ext _ _ hlen hword

/-- A chosen marked factor with the indexed source geometry decodes to the
original indexed local factor, including its literal word and selected starts. -/
theorem localFactorOfMarkedFactor_eq_indexed
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) (k : Fin Fs.length)
    (G : MarkedFactor (markedWordOfLocalFactorSequence σ Fs))
    (hgeom : G.geometry =
      localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val]) :
    localFactorOfMarkedFactor (markedWordOfLocalFactorSequence σ Fs) G =
      Fs[k.val] := by
  let M := markedWordOfLocalFactorSequence σ Fs
  have hGmem := markedFactor_geometry_mem_ordered M hm G
  have hPmem := indexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k
  have hpacked : (localFactorOfMarkedFactor M G).packedWord =
      Fs[k.val].packedWord := by
    calc
      (localFactorOfMarkedFactor M G).packedWord =
          markedPiecePackedWord M hm G.geometry hGmem :=
        localFactorOfMarkedFactor_packedWord M hm G
      _ = markedPiecePackedWord M hm
          (localFactorGeometryAt (localFactorOffsetNat Fs k.val) Fs[k.val])
          hPmem := markedPiecePackedWord_congr M hm hGmem hPmem hgeom
      _ = Fs[k.val].packedWord := indexed_markedPiecePackedWord_eq hm Fs k
  have hshift := localFactorOfMarkedFactor_selected_shift_eq M G
  rw [hgeom] at hshift
  simp only [localFactorGeometryAt_start,
    localFactorGeometryAt_selectedStarts] at hshift
  have hselected : (localFactorOfMarkedFactor M G).selected =
      Fs[k.val].selected :=
    shiftStarts_injective (localFactorOffsetNat Fs k.val) hshift
  exact LocalFactor.eq_of_packedWord_eq_selected_eq _ _ hpacked hselected

/-- True arbitrary-sequence inverse: construction followed by the manuscript's
canonical marked-factor extraction returns the original factor list exactly. -/
theorem extractedLocalFactors_markedWordOfLocalFactorSequence
    {m d : ℕ} {σ : Pattern m} (hm : 0 < m)
    (Fs : List (LocalFactor d σ)) :
    extractedLocalFactors (markedWordOfLocalFactorSequence σ Fs) hm = Fs := by
  let M := markedWordOfLocalFactorSequence σ Fs
  have hgeom := orderedMarkedFactors_geometry_map M hm
  change (orderedMarkedFactors M hm).map MarkedFactor.geometry =
    orderedGeometryPieces (localFactorSequenceFold Fs).1 m
      (localFactorSequenceSelected Fs) at hgeom
  have hordered := indexedLocalFactorGeometries_eq_orderedGeometryPieces hm Fs
  have hgeomIndexed :
      (orderedMarkedFactors M hm).map MarkedFactor.geometry =
        indexedLocalFactorGeometries Fs := hgeom.trans hordered.symm
  have hlenMarked : (orderedMarkedFactors M hm).length = Fs.length := by
    have hlen := congrArg List.length hgeomIndexed
    simpa [indexedLocalFactorGeometries] using hlen
  apply List.ext_getElem
  · simpa [extractedLocalFactors, M] using! hlenMarked
  · intro k hleft hright
    let i : Fin Fs.length := ⟨k, hright⟩
    have hkMarked : k < (orderedMarkedFactors M hm).length := by
      rw [hlenMarked]
      exact hright
    have hkMap : k <
        ((orderedMarkedFactors M hm).map MarkedFactor.geometry).length := by
      simpa using hkMarked
    have hkIndexed : k < (indexedLocalFactorGeometries Fs).length := by
      simpa [indexedLocalFactorGeometries] using! hright
    have hpointOpt := congrArg (fun L : List GeometryPiece => L[k]?)
      hgeomIndexed
    rw [List.getElem?_eq_getElem hkMap,
      List.getElem?_eq_getElem hkIndexed] at hpointOpt
    have hpoint := Option.some.inj hpointOpt
    have hgeomk :
        ((orderedMarkedFactors M hm)[k]'hkMarked).geometry =
          localFactorGeometryAt (localFactorOffsetNat Fs k) Fs[k] := by
      simpa [indexedLocalFactorGeometries, i] using! hpoint
    simpa [extractedLocalFactors, M] using!
      localFactorOfMarkedFactor_eq_indexed hm Fs i
        ((orderedMarkedFactors M hm)[k]'hkMarked) hgeomk

end

/-! ## Counting marked words by content -/

section

/-- A fixed-pattern marked selection before packaging it as a `MarkedWord`. -/
abbrev MarkedSelectionPair (n d : ℕ) := Word n d × Finset ℕ

/-- All literal marked selections of host length `n` for the fixed pattern.
Different physical selected-start finsets remain different elements. -/
noncomputable def markedSelectionPairs {m n d : ℕ} (σ : Pattern m) :
    Finset (MarkedSelectionPair n d) := by
  classical
  exact Finset.univ.biUnion fun w =>
    (markedSelections σ w).image fun S => (w, S)

theorem mem_markedSelectionPairs_iff {m n d : ℕ} (σ : Pattern m)
    (q : MarkedSelectionPair n d) :
    q ∈ markedSelectionPairs σ ↔ q.2 ⊆ occurrenceStarts σ q.1 := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨w, -, hw⟩
    rcases Finset.mem_image.mp hw with ⟨S, hS, hq⟩
    have hwq : w = q.1 := congrArg Prod.fst hq
    have hSq : S = q.2 := congrArg Prod.snd hq
    simpa [hwq, hSq] using (mem_markedSelections_iff σ w S).mp hS
  · intro hq
    apply Finset.mem_biUnion.mpr
    refine ⟨q.1, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨q.2, (mem_markedSelections_iff σ q.1 q.2).mpr hq, rfl⟩

/-- The finite exact carrier used by a fixed degree. -/
abbrev MarkedSelectionObject {m n d : ℕ} (σ : Pattern m) :=
  ↥(markedSelectionPairs (n := n) (d := d) σ)

/-- Package the exact fixed-pattern carrier as the existing decomposition
carrier, without changing its word, starts, or physical bounds. -/
noncomputable def MarkedSelectionObject.toMarkedWord {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ) :
    MarkedWord m n d :=
  ⟨σ, q.1.1, q.1.2,
    (mem_markedSelectionPairs_iff σ q.1).mp q.2⟩

@[simp] theorem MarkedSelectionObject.toMarkedWord_pattern {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ) :
    q.toMarkedWord.pattern = σ := rfl

@[simp] theorem MarkedSelectionObject.toMarkedWord_word {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ) :
    q.toMarkedWord.word = q.1.1 := rfl

@[simp] theorem MarkedSelectionObject.toMarkedWord_selected {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ) :
    q.toMarkedWord.selected = q.1.2 := rfl

/-- Exact fixed-word coefficient of `t^r` after marking every actual physical
occurrence independently. -/
theorem markedSelections_card_eq_choose {m n d r : ℕ}
    (σ : Pattern m) (w : Word n d) :
    ((markedSelections σ w).filter fun S => S.card = r).card =
      Nat.choose (occurrenceCount σ w) r := by
  classical
  have hfilter :
      (markedSelections σ w).filter (fun S => S.card = r) =
        (occurrenceStarts σ w).powersetCard r := by
    ext S
    simp [markedSelections, Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard]
  rfl

/-- Letter multiplicities add under the manuscript's literal word
concatenation, with the alphabet unchanged. -/
theorem content_appendWord {a b d : ℕ} (u : Word a d) (v : Word b d)
    (j : Fin d) :
    content (appendWord u v) j = content u j + content v j := by
  classical
  simp only [content, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_add]
  have hright (x : Fin b) : ¬ a + x.val < a := by omega
  simp [appendWord, hright]

/-- Literal finite carrier for the coefficient indexed by host length, exact
content vector, and exact selected-mark count. -/
noncomputable def markedCoefficientSelections {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (MarkedSelectionPair n d) := by
  classical
  exact (wordsWithContent n d k).biUnion fun w =>
    ((markedSelections σ w).filter fun S => S.card = r).image
      fun S => (w, S)

theorem mem_markedCoefficientSelections_iff {m n d r : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (q : MarkedSelectionPair n d) :
    q ∈ markedCoefficientSelections σ k r ↔
      (∀ j, content q.1 j = k j) ∧
      q.2 ⊆ occurrenceStarts σ q.1 ∧ q.2.card = r := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨w, hw, hpair⟩
    rcases Finset.mem_image.mp hpair with ⟨S, hS, hq⟩
    have hwq : w = q.1 := congrArg Prod.fst hq
    have hSq : S = q.2 := congrArg Prod.snd hq
    have hcontent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp hw).2
    have hmarked := Finset.mem_filter.mp hS
    exact ⟨by simpa [hwq] using hcontent,
      by simpa [hwq, hSq] using
        (mem_markedSelections_iff σ w S).mp hmarked.1,
      by simpa [hSq] using hmarked.2⟩
  · rintro ⟨hcontent, hsubset, hcard⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontent⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨q.2, Finset.mem_filter.mpr ⟨?_, hcard⟩, rfl⟩
    exact (mem_markedSelections_iff σ q.1 q.2).mpr hsubset

/-- Degreewise coefficient of `F_σ(x,1+t)` at the literal monomial encoded by
`k` and at `t^r`, expressed as a finite sum over host words. -/
noncomputable def markedCoefficient {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  ∑ w ∈ wordsWithContent n d k,
    ((markedSelections σ w).filter fun S => S.card = r).card

theorem markedCoefficient_eq_sum_choose {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      ∑ w ∈ wordsWithContent n d k,
        Nat.choose (occurrenceCount σ w) r := by
  classical
  apply Finset.sum_congr rfl
  intro w hw
  exact markedSelections_card_eq_choose σ w

/-- The finite carrier has exactly the degreewise coefficient cardinality. -/
theorem card_markedCoefficientSelections {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    (markedCoefficientSelections (n := n) σ k r).card =
      markedCoefficient (n := n) σ k r := by
  classical
  let fiber : Word n d → Finset (MarkedSelectionPair n d) := fun w =>
    ((markedSelections σ w).filter fun S => S.card = r).image
      fun S => (w, S)
  have hdisjoint :
      ((wordsWithContent n d k : Finset (Word n d)) : Set (Word n d)).PairwiseDisjoint
        fiber := by
    intro u hu v hv huv
    change Disjoint (fiber u) (fiber v)
    rw [Finset.disjoint_left]
    intro q hqu hqv
    rcases Finset.mem_image.mp hqu with ⟨S, hS, hqS⟩
    rcases Finset.mem_image.mp hqv with ⟨T, hT, hqT⟩
    apply huv
    calc
      u = q.1 := congrArg Prod.fst hqS
      _ = v := (congrArg Prod.fst hqT).symm
  change ((wordsWithContent n d k).biUnion fiber).card = _
  rw [Finset.card_biUnion hdisjoint]
  unfold markedCoefficient
  apply Finset.sum_congr rfl
  intro w hw
  exact Finset.card_image_of_injective _ (fun S T h =>
    congrArg Prod.snd h)

/-- Shifting physical starts by a fixed cumulative offset loses no selected
start multiplicity. -/
theorem shiftStarts_card (offset : ℕ) (S : Finset ℕ) :
    (shiftStarts offset S).card = S.card := by
  classical
  unfold shiftStarts
  exact Finset.card_image_of_injective _ (fun i j h =>
    Nat.add_left_cancel h)

/-- Every selected local start lies strictly before the end of its literal
factor. The positivity of the pattern length is used exactly here. -/
theorem LocalFactor.selected_lt_length {m d : ℕ} {σ : Pattern m}
    (hm : 0 < m) (F : LocalFactor d σ) {i : ℕ} (hi : i ∈ F.selected) :
    i < F.length := by
  cases F with
  | singleton letter => simp [LocalFactor.selected] at hi
  | cluster N starts hstarts word hocc =>
      have hibound := hstarts.2.2.2.1 i hi
      simp only [LocalFactor.length]
      omega

/-- A factor's local selected starts are disjoint from every later selected
start after the literal factor-length shift. -/
theorem localFactor_selected_disjoint_shift {m d : ℕ} {σ : Pattern m}
    (hm : 0 < m) (F : LocalFactor d σ) (Fs : List (LocalFactor d σ)) :
    Disjoint F.selected
      (shiftStarts F.length (localFactorSequenceSelected Fs)) := by
  classical
  rw [Finset.disjoint_left]
  intro i hiF hiTail
  have hilt : i < F.length := F.selected_lt_length hm hiF
  rcases Finset.mem_image.mp hiTail with ⟨j, hj, hji⟩
  omega

/-- Selected-mark cardinality of a literal factor sequence is the sum of the
complete local selected-start cardinalities. -/
theorem localFactorSequenceSelected_card {m d : ℕ} {σ : Pattern m}
    (hm : 0 < m) (Fs : List (LocalFactor d σ)) :
    (localFactorSequenceSelected Fs).card =
      (Fs.map fun F => F.selected.card).sum := by
  induction Fs with
  | nil => simp [localFactorSequenceSelected]
  | cons F Fs ih =>
      rw [localFactorSequenceSelected]
      rw [Finset.card_union_of_disjoint
        (localFactor_selected_disjoint_shift hm F Fs)]
      rw [shiftStarts_card, ih]
      simp

/-- Content of a literal factor sequence is the coordinatewise sum of the
contents of its unchanged dependent factor words. -/
theorem content_localFactorSequenceFold {m d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor d σ)) (j : Fin d) :
    content (localFactorSequenceFold Fs).2 j =
      (Fs.map fun F => content F.word j).sum := by
  induction Fs with
  | nil =>
      change content (emptyPackedWord d).2 j = 0
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
        fun i _ => Fin.elim0 i)
  | cons F Fs ih =>
      change content (appendWord F.word (localFactorSequenceFold Fs).2) j = _
      rw [content_appendWord, ih]
      simp

/-- Equality of a packed word's length and transported literal word preserves
every content coordinate. -/
theorem content_eq_of_packed_word_transport {n d : ℕ}
    (P : PackedWord d) (w : Word n d) (hN : P.1 = n)
    (hw : (fun p : Fin n => P.2 ⟨p.val, by rw [hN]; exact p.isLt⟩) = w)
    (j : Fin d) : content P.2 j = content w j := by
  subst n
  simpa using congrArg (fun z : Word P.1 d => content z j) hw

/-- Decompose a marked word into its unique ordered list of local factors. -/
noncomputable def MarkedSelectionObject.localFactors {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ)
    (hm : 0 < m) : List (LocalFactor d σ) :=
  extractedLocalFactors q.toMarkedWord hm

/-- Canonical extraction preserves the exact selected-mark count of every
degreewise carrier element. -/
theorem MarkedSelectionObject.localFactors_selected_card {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ)
    (hm : 0 < m) :
    (localFactorSequenceSelected (q.localFactors hm)).card = q.1.2.card := by
  have hselected := (marked_decomposition_roundTrip_all q.toMarkedWord hm).2.2
  exact congrArg Finset.card hselected

/-- Canonical extraction preserves every exact host-content coordinate. -/
theorem MarkedSelectionObject.localFactors_content {m n d : ℕ}
    {σ : Pattern m} (q : MarkedSelectionObject (n := n) (d := d) σ)
    (hm : 0 < m) (j : Fin d) :
    content (localFactorSequenceFold (q.localFactors hm)).2 j =
      content q.1.1 j := by
  have hround := marked_decomposition_roundTrip_all q.toMarkedWord hm
  exact content_eq_of_packed_word_transport
    (localFactorSequenceFold (q.localFactors hm)) q.1.1
    hround.1 hround.2.1 j

/-- The canonical factor extraction is injective on exact fixed-pattern marked
selections because folding recovers both the literal host word and all selected
physical starts. -/
theorem MarkedSelectionObject.localFactors_injective {m n d : ℕ}
    {σ : Pattern m} (hm : 0 < m) :
    Function.Injective
      (fun q : MarkedSelectionObject (n := n) (d := d) σ =>
        q.localFactors hm) := by
  intro q p hqp
  have hq := marked_decomposition_roundTrip_all q.toMarkedWord hm
  have hp := marked_decomposition_roundTrip_all p.toMarkedWord hm
  change extractedLocalFactors q.toMarkedWord hm =
    extractedLocalFactors p.toMarkedWord hm at hqp
  have hfold := congrArg localFactorSequenceFold hqp
  have hword : q.1.1 = p.1.1 := by
    funext x
    have hqx := congrFun hq.2.1 x
    have hpx := congrFun hp.2.1 x
    have hxq : x.val <
        (localFactorSequenceFold
          (extractedLocalFactors q.toMarkedWord hm)).1 :=
      hq.1.symm ▸ x.isLt
    have hxp : x.val <
        (localFactorSequenceFold
          (extractedLocalFactors p.toMarkedWord hm)).1 :=
      hp.1.symm ▸ x.isLt
    calc
      q.1.1 x =
          (localFactorSequenceFold
            (extractedLocalFactors q.toMarkedWord hm)).2
            ⟨x.val, hxq⟩ := hqx.symm
      _ = (localFactorSequenceFold
            (extractedLocalFactors p.toMarkedWord hm)).2
            ⟨x.val, hxp⟩ :=
        packedWord_pointwise_of_eq hfold x.val
          hxq hxp
      _ = p.1.1 x := hpx
  have hselected : q.1.2 = p.1.2 := by
    calc
      q.1.2 = localFactorSequenceSelected
          (extractedLocalFactors q.toMarkedWord hm) := hq.2.2.symm
      _ = localFactorSequenceSelected
          (extractedLocalFactors p.toMarkedWord hm) :=
        congrArg localFactorSequenceSelected hqp
      _ = p.1.2 := hp.2.2
  apply Subtype.ext
  apply Prod.ext
  · exact hword
  · exact hselected

/-- A carrier element of one exact degree/content/mark coefficient. -/
abbrev MarkedCoefficientObject {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) :=
  ↥(markedCoefficientSelections (n := n) σ k r)

/-- Forget only the coefficient predicates, retaining the same literal word
and selected physical starts. -/
noncomputable def MarkedCoefficientObject.toMarkedSelectionObject
    {m n d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : MarkedCoefficientObject (n := n) σ k r) :
    MarkedSelectionObject (n := n) (d := d) σ :=
  ⟨q.1, (mem_markedSelectionPairs_iff σ q.1).mpr
    ((mem_markedCoefficientSelections_iff σ k q.1).mp q.2).2.1⟩

theorem MarkedCoefficientObject.content_eq {m n d r : ℕ}
    {σ : Pattern m} {k : Fin d → ℕ}
    (q : MarkedCoefficientObject (n := n) σ k r) (j : Fin d) :
    content q.1.1 j = k j :=
  ((mem_markedCoefficientSelections_iff σ k q.1).mp q.2).1 j

theorem MarkedCoefficientObject.selected_card_eq {m n d r : ℕ}
    {σ : Pattern m} {k : Fin d → ℕ}
    (q : MarkedCoefficientObject (n := n) σ k r) : q.1.2.card = r :=
  ((mem_markedCoefficientSelections_iff σ k q.1).mp q.2).2.2

/-- The exact finite list-side image of one marked coefficient. This does not
quotient equal-looking factors: list order, repeated factors, literal words,
and every selected-start finset are retained. -/
noncomputable def factorCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (markedCoefficientSelections (n := n) σ k r).attach.image fun q =>
    (MarkedCoefficientObject.toMarkedSelectionObject q).localFactors hm

theorem mem_factorCoefficientLists_iff {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (Fs : List (LocalFactor d σ)) :
    Fs ∈ factorCoefficientLists (n := n) σ hm k r ↔
      ∃ q : MarkedCoefficientObject (n := n) σ k r,
        (MarkedCoefficientObject.toMarkedSelectionObject q).localFactors hm = Fs := by
  classical
  constructor
  · intro hFs
    rcases Finset.mem_image.mp hFs with ⟨q, hq, rfl⟩
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨q, by simp, rfl⟩

/-- Exact finite marked-selection/local-factor-list counting equivalence at
fixed host length, content, and selected-mark count. -/
theorem card_factorCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (factorCoefficientLists (n := n) σ hm k r).card =
      markedCoefficient (n := n) σ k r := by
  classical
  let f : MarkedCoefficientObject (n := n) σ k r →
      List (LocalFactor d σ) := fun q =>
    (MarkedCoefficientObject.toMarkedSelectionObject q).localFactors hm
  have hinj : Function.Injective f := by
    intro q p hqp
    have hobj := MarkedSelectionObject.localFactors_injective hm hqp
    apply Subtype.ext
    exact congrArg
      (fun z : MarkedSelectionObject (n := n) (d := d) σ => z.1) hobj
  change ((markedCoefficientSelections (n := n) σ k r).attach.image f).card = _
  rw [Finset.card_image_of_injective _ hinj]
  rw [Finset.card_attach]
  exact card_markedCoefficientSelections σ k r

/-- Every list in the finite coefficient image has the paper's exact total
content vector and selected-mark count. -/
theorem factorCoefficientLists_spec {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    {Fs : List (LocalFactor d σ)}
    (hFs : Fs ∈ factorCoefficientLists (n := n) σ hm k r) :
    (∀ j, content (localFactorSequenceFold Fs).2 j = k j) ∧
      (localFactorSequenceSelected Fs).card = r := by
  rcases (mem_factorCoefficientLists_iff σ hm k r Fs).mp hFs with
    ⟨q, rfl⟩
  constructor
  · intro j
    exact (q.toMarkedSelectionObject.localFactors_content hm j).trans
      (q.content_eq j)
  · exact (q.toMarkedSelectionObject.localFactors_selected_card hm).trans
      q.selected_card_eq

end

/-! ### Marked Recurrence -/

section

/-- Every list in the fixed coefficient image has the exact host length. -/
theorem factorCoefficientLists_length {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    {Fs : List (LocalFactor d σ)}
    (hFs : Fs ∈ factorCoefficientLists (n := n) σ hm k r) :
    (localFactorSequenceFold Fs).1 = n := by
  rcases (mem_factorCoefficientLists_iff σ hm k r Fs).mp hFs with
    ⟨q, rfl⟩
  exact (marked_decomposition_roundTrip_all
    q.toMarkedSelectionObject.toMarkedWord hm).1

/-- Exact intrinsic characterization of the complete local-factor-list side.
The converse consumes the arbitrary-sequence round trip, so this is not merely
a necessary predicate on the extraction image. -/
theorem mem_factorCoefficientLists_iff_spec {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (Fs : List (LocalFactor d σ)) :
    Fs ∈ factorCoefficientLists (n := n) σ hm k r ↔
      (localFactorSequenceFold Fs).1 = n ∧
      (∀ j, content (localFactorSequenceFold Fs).2 j = k j) ∧
      (localFactorSequenceSelected Fs).card = r := by
  constructor
  · intro hFs
    have hspec := factorCoefficientLists_spec σ hm k r hFs
    exact ⟨factorCoefficientLists_length σ hm k r hFs,
      hspec.1, hspec.2⟩
  · rintro ⟨hN, hcontent, hcard⟩
    subst n
    let qpair : MarkedSelectionPair (localFactorSequenceFold Fs).1 d :=
      ((localFactorSequenceFold Fs).2, localFactorSequenceSelected Fs)
    have hqpair : qpair ∈ markedCoefficientSelections σ k r := by
      apply (mem_markedCoefficientSelections_iff σ k qpair).mpr
      exact ⟨hcontent,
        localFactorSequenceSelected_subset_occurrenceStarts Fs,
        hcard⟩
    let q : MarkedCoefficientObject σ k r := ⟨qpair, hqpair⟩
    apply (mem_factorCoefficientLists_iff σ hm k r Fs).mpr
    refine ⟨q, ?_⟩
    change extractedLocalFactors
      (MarkedCoefficientObject.toMarkedSelectionObject q).toMarkedWord hm = Fs
    have hM :
        (MarkedCoefficientObject.toMarkedSelectionObject q).toMarkedWord =
          markedWordOfLocalFactorSequence σ Fs := by
      rfl
    cases hM
    exact extractedLocalFactors_markedWordOfLocalFactorSequence hm Fs

/-- The empty factor sequence belongs exactly to the constant coefficient:
host length zero, zero content, and zero selected marks. -/
theorem nil_mem_factorCoefficientLists_iff {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    ([] : List (LocalFactor d σ)) ∈
        factorCoefficientLists (n := n) σ hm k r ↔
      n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 := by
  rw [mem_factorCoefficientLists_iff_spec]
  simp only [localFactorSequenceFold, List.map_nil, packedFold,
    emptyPackedWord, localFactorSequenceSelected, Finset.card_empty,
    content]
  constructor
  · rintro ⟨hn, hk, hr⟩
    exact ⟨hn.symm, fun j => (hk j).symm, hr.symm⟩
  · rintro ⟨hn, hk, hr⟩
    exact ⟨hn.symm, fun j => (hk j).symm, hr.symm⟩

/-- Every nonempty list-side coefficient object exposes the manuscript's
literal first local factor and remaining marked sequence. -/
theorem mem_factorCoefficientLists_cons_iff {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (F : LocalFactor d σ) (Fs : List (LocalFactor d σ)) :
    F :: Fs ∈ factorCoefficientLists (n := n) σ hm k r ↔
      F.length + (localFactorSequenceFold Fs).1 = n ∧
      (∀ j, content F.word j +
        content (localFactorSequenceFold Fs).2 j = k j) ∧
      F.selected.card + (localFactorSequenceSelected Fs).card = r := by
  rw [mem_factorCoefficientLists_iff_spec]
  simp only [localFactorSequenceFold_length, content_localFactorSequenceFold,
    List.map_cons, List.sum_cons, localFactorSequenceSelected]
  rw [Finset.card_union_of_disjoint
    (localFactor_selected_disjoint_shift hm F Fs)]
  rw [shiftStarts_card]

/-- The constant-sequence part of one fixed coefficient. -/
noncomputable def emptyFactorCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (factorCoefficientLists (n := n) σ hm k r).filter fun Fs => Fs = []

/-- Lists whose literal first factor is a singleton letter. -/
def SingletonHead {m d : ℕ} {σ : Pattern m} :
    List (LocalFactor d σ) → Prop
  | .singleton _ :: _ => True
  | _ => False

/-- Lists whose literal first factor is a genuine cluster. -/
def ClusterHead {m d : ℕ} {σ : Pattern m} :
    List (LocalFactor d σ) → Prop
  | .cluster _ _ _ _ _ :: _ => True
  | _ => False

noncomputable def singletonHeadCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (factorCoefficientLists (n := n) σ hm k r).filter SingletonHead

noncomputable def clusterHeadCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (factorCoefficientLists (n := n) σ hm k r).filter ClusterHead

/-- Empty, singleton-headed, and cluster-headed lists are the three literal
and exhaustive cases of the manuscript's local-factor sequence. -/
theorem factorCoefficientLists_three_way {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (Fs : List (LocalFactor d σ)) :
    Fs ∈ factorCoefficientLists (n := n) σ hm k r ↔
      Fs ∈ emptyFactorCoefficientLists (n := n) σ hm k r ∨
      Fs ∈ singletonHeadCoefficientLists (n := n) σ hm k r ∨
      Fs ∈ clusterHeadCoefficientLists (n := n) σ hm k r := by
  classical
  cases Fs with
  | nil => simp [emptyFactorCoefficientLists, singletonHeadCoefficientLists,
      clusterHeadCoefficientLists, SingletonHead, ClusterHead]
  | cons F Fs =>
      cases F <;>
        simp [emptyFactorCoefficientLists, singletonHeadCoefficientLists,
          clusterHeadCoefficientLists, SingletonHead, ClusterHead]

theorem empty_singletonHead_disjoint {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Disjoint (emptyFactorCoefficientLists (n := n) σ hm k r)
      (singletonHeadCoefficientLists (n := n) σ hm k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hE hS
  have hnil := (Finset.mem_filter.mp hE).2
  subst Fs
  simp [singletonHeadCoefficientLists, SingletonHead] at hS

theorem empty_clusterHead_disjoint {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Disjoint (emptyFactorCoefficientLists (n := n) σ hm k r)
      (clusterHeadCoefficientLists (n := n) σ hm k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hE hC
  have hnil := (Finset.mem_filter.mp hE).2
  subst Fs
  simp [clusterHeadCoefficientLists, ClusterHead] at hC

theorem singletonHead_clusterHead_disjoint {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Disjoint (singletonHeadCoefficientLists (n := n) σ hm k r)
      (clusterHeadCoefficientLists (n := n) σ hm k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hS hC
  cases Fs with
  | nil => simp [singletonHeadCoefficientLists, SingletonHead] at hS
  | cons F Fs =>
      cases F <;>
        simp [singletonHeadCoefficientLists, clusterHeadCoefficientLists,
          SingletonHead, ClusterHead] at hS hC

/-- The empty-list contribution is exactly the formal-series constant term. -/
theorem card_emptyFactorCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (emptyFactorCoefficientLists (n := n) σ hm k r).card =
      if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0 := by
  classical
  by_cases h0 : n = 0 ∧ (∀ j, k j = 0) ∧ r = 0
  · have hnil : ([] : List (LocalFactor d σ)) ∈
        factorCoefficientLists (n := n) σ hm k r :=
      (nil_mem_factorCoefficientLists_iff σ hm k r).mpr h0
    have hset : emptyFactorCoefficientLists (n := n) σ hm k r = {[]} := by
      ext Fs
      constructor
      · intro hFs
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hFs).2
      · intro hFs
        have hEq := Finset.mem_singleton.mp hFs
        subst Fs
        exact Finset.mem_filter.mpr ⟨hnil, rfl⟩
    rw [hset]
    simp [h0]
  · have hnil : ([] : List (LocalFactor d σ)) ∉
        factorCoefficientLists (n := n) σ hm k r := by
      simpa [nil_mem_factorCoefficientLists_iff σ hm k r] using h0
    have hset : emptyFactorCoefficientLists (n := n) σ hm k r = ∅ := by
      ext Fs
      constructor
      · intro hFs
        have hEq := (Finset.mem_filter.mp hFs).2
        subst Fs
        exact (hnil (Finset.mem_filter.mp hFs).1).elim
      · simp
    rw [hset]
    simp [h0]

/-- Exact degreewise combinatorial skeleton of
`F_σ(x,1+t) = 1 + (e₁ + C_σ) F_σ(x,1+t)`. -/
theorem markedCoefficient_three_way_recurrence {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) +
      (singletonHeadCoefficientLists (n := n) σ hm k r).card +
      (clusterHeadCoefficientLists (n := n) σ hm k r).card := by
  classical
  let E := emptyFactorCoefficientLists (n := n) σ hm k r
  let S := singletonHeadCoefficientLists (n := n) σ hm k r
  let C := clusterHeadCoefficientLists (n := n) σ hm k r
  have hES : Disjoint E S := empty_singletonHead_disjoint σ hm k r
  have hEC : Disjoint E C := empty_clusterHead_disjoint σ hm k r
  have hSC : Disjoint S C := singletonHead_clusterHead_disjoint σ hm k r
  have hESC : Disjoint (E ∪ S) C := by
    rw [Finset.disjoint_left]
    intro Fs hESmem hCmem
    rcases Finset.mem_union.mp hESmem with hEmem | hSmem
    · exact (Finset.disjoint_left.mp hEC) hEmem hCmem
    · exact (Finset.disjoint_left.mp hSC) hSmem hCmem
  have hcover : (E ∪ S) ∪ C =
      factorCoefficientLists (n := n) σ hm k r := by
    ext Fs
    simp only [Finset.mem_union]
    simpa [E, S, C, or_assoc] using
      (factorCoefficientLists_three_way σ hm k r Fs).symm
  calc
    markedCoefficient (n := n) σ k r =
        (factorCoefficientLists (n := n) σ hm k r).card :=
      (card_factorCoefficientLists σ hm k r).symm
    _ = ((E ∪ S) ∪ C).card := congrArg Finset.card hcover.symm
    _ = (E ∪ S).card + C.card := Finset.card_union_of_disjoint hESC
    _ = (E.card + S.card) + C.card := by
      rw [Finset.card_union_of_disjoint hES]
    _ = (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) +
        S.card + C.card := by
      rw [card_emptyFactorCoefficientLists σ hm k r]

/-- The literal content vector of one singleton letter. -/
def singletonContent {d : ℕ} (a : Fin d) : Fin d → ℕ :=
  fun j => if j = a then 1 else 0

/-- Remove exactly one occurrence of the selected singleton letter. -/
def removeSingletonContent {d : ℕ} (k : Fin d → ℕ) (a : Fin d) :
    Fin d → ℕ :=
  fun j => if j = a then k j - 1 else k j

theorem content_singletonFactor {m d : ℕ} {σ : Pattern m}
    (a j : Fin d) :
    content (LocalFactor.singleton (σ := σ) a).word j =
      singletonContent a j := by
  classical
  change content (fun _ : Fin 1 => a) j = singletonContent a j
  by_cases hja : j = a
  · subst j
    simp [singletonContent, content]
  · have haj : a ≠ j := fun h => hja h.symm
    simp [singletonContent, content, hja, haj]

/-- Coordinatewise singleton addition is equivalent to positivity at the
chosen letter and exact removal of one copy there. -/
theorem singletonContent_add_iff {d : ℕ} (a : Fin d)
    (c k : Fin d → ℕ) :
    (∀ j, singletonContent a j + c j = k j) ↔
      0 < k a ∧ ∀ j, c j = removeSingletonContent k a j := by
  constructor
  · intro h
    have ha := h a
    have ha' : 1 + c a = k a := by
      simpa [singletonContent] using ha
    constructor
    · omega
    · intro j
      by_cases hja : j = a
      · subst j
        have hca : c a = k a - 1 := by omega
        simpa [removeSingletonContent] using hca
      · have hj := h j
        simp [singletonContent, removeSingletonContent, hja] at hj ⊢
        exact hj
  · rintro ⟨hka, hc⟩
    intro j
    by_cases hja : j = a
    · subst j
      have hca := hc a
      have hca' : c a = k a - 1 := by
        simpa [removeSingletonContent] using hca
      simp only [singletonContent, ite_eq_left]
      omega
    · rw [hc]
      simp [singletonContent, removeSingletonContent, hja]

/-- A singleton-headed list of total length `n+1` is exactly a chosen letter
with positive remaining multiplicity followed by a tail in the coefficient
obtained by deleting that one letter. -/
theorem singleton_cons_mem_iff_tail {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (a : Fin d) (Fs : List (LocalFactor d σ)) :
    LocalFactor.singleton a :: Fs ∈
        factorCoefficientLists (n := n + 1) σ hm k r ↔
      0 < k a ∧ Fs ∈ factorCoefficientLists (n := n) σ hm
        (removeSingletonContent k a) r := by
  rw [mem_factorCoefficientLists_cons_iff]
  rw [mem_factorCoefficientLists_iff_spec]
  simp only [LocalFactor.length, LocalFactor.selected,
    Finset.card_empty, zero_add]
  constructor
  · rintro ⟨hN, hcontent, hmarks⟩
    have hNtail : (localFactorSequenceFold Fs).1 = n := by omega
    have hcontent' : ∀ j,
        singletonContent a j +
          content (localFactorSequenceFold Fs).2 j = k j := by
      intro j
      rw [← content_singletonFactor (σ := σ) a j]
      exact hcontent j
    have hsplit := (singletonContent_add_iff a
      (fun j => content (localFactorSequenceFold Fs).2 j) k).mp hcontent'
    exact ⟨hsplit.1, hNtail, hsplit.2, hmarks⟩
  · rintro ⟨hka, hN, hcontent, hmarks⟩
    have hcontent' : ∀ j,
        singletonContent a j +
          content (localFactorSequenceFold Fs).2 j = k j :=
      (singletonContent_add_iff a
        (fun j => content (localFactorSequenceFold Fs).2 j) k).mpr
          ⟨hka, hcontent⟩
    refine ⟨by omega, ?_, hmarks⟩
    intro j
    calc
      content (LocalFactor.singleton (σ := σ) a).word j +
          content (localFactorSequenceFold Fs).2 j =
          singletonContent a j +
            content (localFactorSequenceFold Fs).2 j := by
              rw [content_singletonFactor (σ := σ) a j]
      _ = k j := hcontent' j

/-- The indexed finite carrier for the singleton contribution.  The index is
the actual first letter, so different letters remain disjoint even when their
tail coefficient sets happen to coincide. -/
noncomputable def singletonTailPairs {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (Σ _a : Fin d, List (LocalFactor d σ)) := by
  classical
  exact Finset.univ.sigma fun a =>
    if 0 < k a then
      factorCoefficientLists (n := n) σ hm
        (removeSingletonContent k a) r
    else ∅

/-- Reattach the indexed literal singleton head to its tail. -/
def singletonPairToList {m d : ℕ} {σ : Pattern m} :
    (Σ _a : Fin d, List (LocalFactor d σ)) →
      List (LocalFactor d σ)
  | ⟨a, Fs⟩ => LocalFactor.singleton a :: Fs

theorem singletonPairToList_injective {m d : ℕ} {σ : Pattern m} :
    Function.Injective
      (singletonPairToList (σ := σ) (d := d)) := by
  rintro ⟨a, Fs⟩ ⟨b, Gs⟩ h
  simp only [singletonPairToList] at h
  injection h with hab hFs
  injection hab with hab'
  subst b
  subst Gs
  rfl

/-- The literal singleton-headed coefficient carrier obtained from indexed
tails. -/
noncomputable def singletonExpansionLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (singletonTailPairs (n := n) σ hm k r).image
    (singletonPairToList (σ := σ))

/-- The indexed singleton expansion is exactly the pre-existing literal
singleton-head part of the coefficient at total length n+1. -/
theorem singletonExpansionLists_eq_singletonHead {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    singletonExpansionLists (n := n) σ hm k r =
      singletonHeadCoefficientLists (n := n + 1) σ hm k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨q, hq, rfl⟩
    rcases q with ⟨a, Fs⟩
    have hq' := (Finset.mem_sigma.mp hq).2
    by_cases hka : 0 < k a
    · have htail : Fs ∈ factorCoefficientLists (n := n) σ hm
          (removeSingletonContent k a) r := by
        simpa [hka] using hq'
      exact Finset.mem_filter.mpr ⟨
        (singleton_cons_mem_iff_tail σ hm k r a Fs).mpr ⟨hka, htail⟩,
        by simp [singletonPairToList, SingletonHead]⟩
    · simp [hka] at hq'
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [SingletonHead] at hhead
    | cons F Fs =>
        cases F with
        | singleton a =>
            rcases (singleton_cons_mem_iff_tail σ hm k r a Fs).mp hcoeff with
              ⟨hka, htail⟩
            apply Finset.mem_image.mpr
            refine ⟨⟨a, Fs⟩, ?_, rfl⟩
            apply Finset.mem_sigma.mpr
            exact ⟨Finset.mem_univ a, by simpa [hka] using htail⟩
        | cluster starts hne hzero hlast hconnected =>
            simp [SingletonHead] at hhead

/-- Exact coefficient of the manuscript's e1 times F term: choose the
literal singleton first letter and remove one copy from that content
coordinate, without changing the number of selected occurrence starts. -/
theorem card_singletonHeadCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (singletonHeadCoefficientLists (n := n + 1) σ hm k r).card =
      ∑ a : Fin d,
        if 0 < k a then
          markedCoefficient (n := n) σ (removeSingletonContent k a) r
        else 0 := by
  classical
  rw [← singletonExpansionLists_eq_singletonHead σ hm k r]
  unfold singletonExpansionLists
  rw [Finset.card_image_of_injective _ singletonPairToList_injective]
  unfold singletonTailPairs
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hka : 0 < k a
  · simp [hka, card_factorCoefficientLists]
  · simp [hka]

end

/-! ### Recurrence from the first marked component -/

section

/-- Remove the literal content of one local factor coordinatewise. -/
def removeFactorContent {m d : ℕ} {σ : Pattern m}
    (k : Fin d → ℕ) (F : LocalFactor d σ) : Fin d → ℕ :=
  fun j => k j - content F.word j

theorem factorContent_add_iff {m d : ℕ} {σ : Pattern m}
    (F : LocalFactor d σ) (c k : Fin d → ℕ) :
    (∀ j, content F.word j + c j = k j) ↔
      (∀ j, content F.word j ≤ k j) ∧
      ∀ j, c j = removeFactorContent k F j := by
  constructor
  · intro h
    constructor
    · intro j
      have hj := h j
      omega
    · intro j
      have hj := h j
      simp only [removeFactorContent]
      omega
  · rintro ⟨hle, hc⟩
    intro j
    have hle' := hle j
    have hc' := hc j
    simp only [removeFactorContent] at hc'
    omega

/-- Exact residual form of membership after exposing any literal first local
factor.  All three truncated subtractions are guarded by the corresponding
inequalities, so no coefficient information is hidden. -/
theorem cons_mem_factorCoefficientLists_iff_residual {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (F : LocalFactor d σ) (Fs : List (LocalFactor d σ)) :
    F :: Fs ∈ factorCoefficientLists (n := n) σ hm k r ↔
      F.length ≤ n ∧
      (∀ j, content F.word j ≤ k j) ∧
      F.selected.card ≤ r ∧
      Fs ∈ factorCoefficientLists (n := n - F.length) σ hm
        (removeFactorContent k F) (r - F.selected.card) := by
  rw [mem_factorCoefficientLists_cons_iff]
  rw [mem_factorCoefficientLists_iff_spec]
  constructor
  · rintro ⟨hN, hcontent, hmarks⟩
    have hcontent' := (factorContent_add_iff F
      (fun j => content (localFactorSequenceFold Fs).2 j) k).mp hcontent
    refine ⟨by omega, hcontent'.1, by omega, ?_⟩
    exact ⟨by omega, hcontent'.2, by omega⟩
  · rintro ⟨hFN, hFk, hFr, hN, hcontent, hmarks⟩
    have hcontent' : ∀ j,
        content F.word j +
          content (localFactorSequenceFold Fs).2 j = k j :=
      (factorContent_add_iff F
        (fun j => content (localFactorSequenceFold Fs).2 j) k).mpr
          ⟨hFk, hcontent⟩
    exact ⟨by omega, hcontent', by omega⟩

/-- Predicate retaining the constructor-level distinction between a literal
singleton and a genuine cluster local factor. -/
def IsClusterFactor {m d : ℕ} {σ : Pattern m} :
    LocalFactor d σ → Prop
  | .singleton _ => False
  | .cluster _ _ _ _ _ => True

/-- Actual cluster factors that occur as heads in the fixed coefficient.
The biUnion records the constructor object itself, not a poset isomorphism
class. -/
noncomputable def clusterFactorsInCoefficient {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (LocalFactor d σ) := by
  classical
  exact (clusterHeadCoefficientLists (n := n) σ hm k r).biUnion fun G =>
    match G with
    | [] => ∅
    | F :: _ => {F}

theorem mem_clusterFactorsInCoefficient_iff {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    (F : LocalFactor d σ) :
    F ∈ clusterFactorsInCoefficient (n := n) σ hm k r ↔
      ∃ Fs, F :: Fs ∈ clusterHeadCoefficientLists (n := n) σ hm k r := by
  classical
  constructor
  · intro hF
    rcases Finset.mem_biUnion.mp hF with ⟨G, hG, hhead⟩
    cases G with
    | nil => simp at hhead
    | cons H Fs =>
        simp only [Finset.mem_singleton] at hhead
        subst H
        exact ⟨Fs, hG⟩
  · rintro ⟨Fs, hFs⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨F :: Fs, hFs, by simp⟩

theorem clusterFactor_of_mem {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ)
    {F : LocalFactor d σ}
    (hF : F ∈ clusterFactorsInCoefficient (n := n) σ hm k r) :
    IsClusterFactor F := by
  classical
  rcases (mem_clusterFactorsInCoefficient_iff σ hm k r F).mp hF with
    ⟨Fs, hFs⟩
  have hhead := (Finset.mem_filter.mp hFs).2
  cases F with
  | singleton a => simp [ClusterHead] at hhead
  | cluster N starts hstarts word hocc => trivial

/-- Indexed carrier of a genuine cluster head followed by an arbitrary tail
with exactly the residual length, content, and selected-start count. -/
noncomputable def clusterTailPairs {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (Σ _F : LocalFactor d σ, List (LocalFactor d σ)) := by
  classical
  exact (clusterFactorsInCoefficient (n := n) σ hm k r).sigma fun F =>
    factorCoefficientLists (n := n - F.length) σ hm
      (removeFactorContent k F) (r - F.selected.card)

def clusterPairToList {m d : ℕ} {σ : Pattern m} :
    (Σ _F : LocalFactor d σ, List (LocalFactor d σ)) →
      List (LocalFactor d σ)
  | ⟨F, Fs⟩ => F :: Fs

theorem clusterPairToList_injective {m d : ℕ} {σ : Pattern m} :
    Function.Injective (clusterPairToList (σ := σ) (d := d)) := by
  rintro ⟨F, Fs⟩ ⟨G, Gs⟩ h
  simp only [clusterPairToList] at h
  injection h with hFG htails
  subst G
  subst Gs
  rfl

noncomputable def clusterExpansionLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (clusterTailPairs (n := n) σ hm k r).image
    (clusterPairToList (σ := σ))

/-- The residual sigma carrier is exactly the literal cluster-headed part of
the fixed marked coefficient. -/
theorem clusterExpansionLists_eq_clusterHead {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    clusterExpansionLists (n := n) σ hm k r =
      clusterHeadCoefficientLists (n := n) σ hm k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨q, hq, rfl⟩
    rcases q with ⟨F, Fs⟩
    rcases Finset.mem_sigma.mp hq with ⟨hF, htail⟩
    rcases (mem_clusterFactorsInCoefficient_iff σ hm k r F).mp hF with
      ⟨Gs, hFGs⟩
    have hcoeffGs := (Finset.mem_filter.mp hFGs).1
    rcases (cons_mem_factorCoefficientLists_iff_residual σ hm k r F Gs).mp
        hcoeffGs with ⟨hFN, hFk, hFr, _⟩
    have hcoeff :=
      (cons_mem_factorCoefficientLists_iff_residual σ hm k r F Fs).mpr
        ⟨hFN, hFk, hFr, htail⟩
    refine Finset.mem_filter.mpr ⟨hcoeff, ?_⟩
    have hcluster := clusterFactor_of_mem σ hm k r hF
    cases F with
    | singleton a => exact False.elim hcluster
    | cluster N starts hstarts word hocc => simp [clusterPairToList, ClusterHead]
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [ClusterHead] at hhead
    | cons F Fs =>
        have hF : F ∈ clusterFactorsInCoefficient (n := n) σ hm k r :=
          (mem_clusterFactorsInCoefficient_iff σ hm k r F).mpr ⟨Fs, hG⟩
        have htail :=
          (cons_mem_factorCoefficientLists_iff_residual σ hm k r F Fs).mp
            hcoeff
        apply Finset.mem_image.mpr
        refine ⟨⟨F, Fs⟩, ?_, rfl⟩
        exact Finset.mem_sigma.mpr ⟨hF, htail.2.2.2⟩

/-- Exact degreewise cluster convolution.  The summation indices are actual
LocalFactor.cluster values, so physical starts, overlap multiplicity, literal
words, and selected-start cardinality are all retained. -/
theorem card_clusterHeadCoefficientLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (clusterHeadCoefficientLists (n := n) σ hm k r).card =
      ∑ F ∈ clusterFactorsInCoefficient (n := n) σ hm k r,
        markedCoefficient (n := n - F.length) σ
          (removeFactorContent k F) (r - F.selected.card) := by
  classical
  rw [← clusterExpansionLists_eq_clusterHead σ hm k r]
  unfold clusterExpansionLists
  rw [Finset.card_image_of_injective _ clusterPairToList_injective]
  unfold clusterTailPairs
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro F hF
  exact card_factorCoefficientLists σ hm
    (removeFactorContent k F) (r - F.selected.card)

/-- Successor-degree coefficient form of the manuscript's marked
decomposition identity.  The first sum is exactly the e1 contribution and the
second is the convolution with actual compatible cluster heads. -/
theorem markedCoefficient_succ_literal_recurrence {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n + 1) σ k r =
      (∑ a : Fin d,
        if 0 < k a then
          markedCoefficient (n := n) σ (removeSingletonContent k a) r
        else 0) +
      ∑ F ∈ clusterFactorsInCoefficient (n := n + 1) σ hm k r,
        markedCoefficient (n := n + 1 - F.length) σ
          (removeFactorContent k F) (r - F.selected.card) := by
  rw [markedCoefficient_three_way_recurrence σ hm k r]
  rw [card_singletonHeadCoefficientLists σ hm k r]
  rw [card_clusterHeadCoefficientLists σ hm k r]
  simp

end

/-! ### Cluster Coefficient -/

section

/-- All physical cluster start sets at fixed length and selected-mark count.
The powerset is taken inside the proven finite physical range. -/
noncomputable def clusterStartSets (m N r : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (N + 1)).powerset.filter fun S =>
    ClusterStarts m N S ∧ S.card = r

theorem mem_clusterStartSets_iff {m N r : ℕ} (S : Finset ℕ) :
    S ∈ clusterStartSets m N r ↔
      ClusterStarts m N S ∧ S.card = r := by
  classical
  constructor
  · intro hS
    exact (Finset.mem_filter.mp hS).2
  · intro hS
    rcases hS with ⟨hstarts, hcard⟩
    unfold clusterStartSets
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro i hi
      rw [Finset.mem_range]
      have hibound := hstarts.2.2.2.1 i hi
      omega
    · exact ⟨hstarts, hcard⟩

/-- Independent fixed-(N,d,content,mark-count) carrier for the manuscript's
cluster series C_sigma.  Different physical start sets remain distinct. -/
noncomputable def clusterCoefficientPairs {m : ℕ} (σ : Pattern m)
    (N d : ℕ) (k : Fin d → ℕ) (r : ℕ) :
    Finset (Σ _S : Finset ℕ, Word N d) := by
  classical
  exact (clusterStartSets m N r).sigma fun S =>
    (selectedConstraintWords σ S N d).filter fun w =>
      ∀ j, content w j = k j

/-- The exact finite coefficient of t^r times the prescribed content monomial
in the paper's independent cluster series. -/
noncomputable def clusterCoefficient {m : ℕ} (σ : Pattern m)
    (N d : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  (clusterCoefficientPairs σ N d k r).card

theorem mem_clusterCoefficientPairs_iff {m N d r : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ)
    (q : Σ _S : Finset ℕ, Word N d) :
    q ∈ clusterCoefficientPairs σ N d k r ↔
      ClusterStarts m N q.1 ∧ q.1.card = r ∧
      (∀ i ∈ q.1, OccurrenceAt σ q.2 i) ∧
      ∀ j, content q.2 j = k j := by
  classical
  rw [clusterCoefficientPairs, Finset.mem_sigma]
  rw [mem_clusterStartSets_iff]
  simp only [selectedConstraintWords, Finset.mem_filter,
    Finset.mem_univ, true_and]
  tauto

/-- Coefficientwise identification with the paper's strict-labeling
polynomials K_P, summed over actual physical start sets rather than poset
isomorphism classes. -/
theorem clusterCoefficient_eq_sum_strictWindowLabelContentCount
    {m N d r : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r =
      ∑ S ∈ clusterStartSets m N r,
        strictWindowLabelContentCount σ S N d k := by
  classical
  unfold clusterCoefficient clusterCoefficientPairs
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  have hstarts := (mem_clusterStartSets_iff S).mp hS
  change selectedConstraintContentCount σ S N d k = _
  exact selectedConstraintContentCount_eq_strictWindowLabelContentCount
    σ S k hstarts.1.2.2.2.1

/-- One element of the independent cluster coefficient carrier. -/
abbrev ClusterCoefficientObject {m : ℕ} (σ : Pattern m)
    (N d : ℕ) (k : Fin d → ℕ) (r : ℕ) :=
  {q : Σ _S : Finset ℕ, Word N d //
    q ∈ clusterCoefficientPairs σ N d k r}

/-- Forget the coefficient indexing while retaining the genuine constructor:
physical starts, ClusterStarts proof, literal word, and occurrence proofs. -/
noncomputable def ClusterCoefficientObject.toLocalFactor
    {m N d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : ClusterCoefficientObject σ N d k r) : LocalFactor d σ := by
  classical
  have hq := (mem_clusterCoefficientPairs_iff σ k q.1).mp q.2
  exact LocalFactor.cluster N q.1.1 hq.1 q.1.2 hq.2.2.1

theorem ClusterCoefficientObject.toLocalFactor_length
    {m N d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : ClusterCoefficientObject σ N d k r) :
    q.toLocalFactor.length = N := rfl

theorem ClusterCoefficientObject.toLocalFactor_selected
    {m N d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : ClusterCoefficientObject σ N d k r) :
    q.toLocalFactor.selected = q.1.1 := rfl

theorem ClusterCoefficientObject.toLocalFactor_word
    {m N d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : ClusterCoefficientObject σ N d k r) :
    q.toLocalFactor.word = q.1.2 := rfl

theorem ClusterCoefficientObject.toLocalFactor_spec
    {m N d r : ℕ} {σ : Pattern m} {k : Fin d → ℕ}
    (q : ClusterCoefficientObject σ N d k r) :
    IsClusterFactor q.toLocalFactor ∧
    q.toLocalFactor.length = N ∧
    q.toLocalFactor.selected.card = r ∧
    ∀ j, content q.toLocalFactor.word j = k j := by
  classical
  have hq := (mem_clusterCoefficientPairs_iff σ k q.1).mp q.2
  exact ⟨trivial, rfl, by simpa [ClusterCoefficientObject.toLocalFactor] using! hq.2.1,
    by simpa [ClusterCoefficientObject.toLocalFactor] using! hq.2.2.2⟩

/-- Every genuine cluster head that appears in the marked recurrence is an
object of the independent C_sigma coefficient at its own exact length,
content, and selected-start count. -/
theorem clusterFactor_has_independentCoefficientObject
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) {F : LocalFactor d σ}
    (hF : F ∈ clusterFactorsInCoefficient (n := n) σ hm k r) :
    ∃ q : ClusterCoefficientObject σ F.length d
        (fun j => content F.word j) F.selected.card,
      q.toLocalFactor = F := by
  classical
  have hcluster := clusterFactor_of_mem σ hm k r hF
  cases F with
  | singleton a => exact False.elim hcluster
  | cluster N starts hstarts word hocc =>
      let pair : Σ _S : Finset ℕ, Word N d := ⟨starts, word⟩
      have hpair : pair ∈ clusterCoefficientPairs σ N d
          (fun j => content word j) starts.card := by
        apply (mem_clusterCoefficientPairs_iff σ
          (fun j => content word j) pair).mpr
        exact ⟨hstarts, rfl, hocc, fun j => rfl⟩
      let q : ClusterCoefficientObject σ N d
          (fun j => content word j) starts.card := ⟨pair, hpair⟩
      refine ⟨q, ?_⟩
      rfl

end

/-! ### Cluster Convolution -/

section

/-- All genuine cluster heads whose length, content and mark count fit inside
one target coefficient. -/
noncomputable def boundedClusterPairs {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) :
    Finset (Σ N : ℕ, Σ _S : Finset ℕ, Word N d) := by
  classical
  exact (Finset.range (n + 1)).sigma fun N =>
    ((Finset.range (N + 1)).powerset).sigma fun S =>
      (Finset.univ : Finset (Word N d)).filter fun w =>
        ClusterStarts m N S ∧ S.card ≤ r ∧
        (∀ i ∈ S, OccurrenceAt σ w i) ∧
        ∀ j, content w j ≤ k j

theorem mem_boundedClusterPairs_iff {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ)
    (q : Σ N : ℕ, Σ _S : Finset ℕ, Word N d) :
    q ∈ boundedClusterPairs (n := n) σ k r ↔
      q.1 ≤ n ∧ q.2.1 ⊆ Finset.range (q.1 + 1) ∧
      ClusterStarts m q.1 q.2.1 ∧ q.2.1.card ≤ r ∧
      (∀ i ∈ q.2.1, OccurrenceAt σ q.2.2 i) ∧
      ∀ j, content q.2.2 j ≤ k j := by
  classical
  unfold boundedClusterPairs
  rw [Finset.mem_sigma, Finset.mem_sigma]
  simp only [Finset.mem_range, Finset.mem_powerset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp

abbrev BoundedClusterObject {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) :=
  {q : Σ N : ℕ, Σ _S : Finset ℕ, Word N d //
    q ∈ boundedClusterPairs (n := n) σ k r}

noncomputable def BoundedClusterObject.toLocalFactor
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ}
    (q : BoundedClusterObject (n := n) σ k r) : LocalFactor d σ := by
  classical
  have hq := (mem_boundedClusterPairs_iff σ k r q.1).mp q.2
  exact LocalFactor.cluster q.1.1 q.1.2.1 hq.2.2.1
    q.1.2.2 hq.2.2.2.2.1

theorem BoundedClusterObject.toLocalFactor_spec
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ}
    (q : BoundedClusterObject (n := n) σ k r) :
    q.toLocalFactor.length ≤ n ∧
    (∀ j, content q.toLocalFactor.word j ≤ k j) ∧
    q.toLocalFactor.selected.card ≤ r ∧
    IsClusterFactor q.toLocalFactor := by
  classical
  have hq := (mem_boundedClusterPairs_iff σ k r q.1).mp q.2
  exact ⟨hq.1, hq.2.2.2.2.2, hq.2.2.2.1, trivial⟩

theorem BoundedClusterObject.toLocalFactor_injective
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ} :
    Function.Injective
      (BoundedClusterObject.toLocalFactor
        (n := n) (σ := σ) (k := k) (r := r)) := by
  rintro ⟨⟨N, S, w⟩, hq⟩ ⟨⟨N', S', w'⟩, hq'⟩ h
  simp only [BoundedClusterObject.toLocalFactor] at h
  injection h with hN hS hw
  subst N'
  subst S'
  have hw' : w = w' := eq_of_heq hw
  subst w'
  rfl

/-- Every bounded cluster object is an element of the independent C_sigma
coefficient carrier at its own exact statistics. -/
noncomputable def BoundedClusterObject.toCoefficientObject
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ}
    (q : BoundedClusterObject (n := n) σ k r) :
    ClusterCoefficientObject σ q.1.1 d
      (fun j => content q.1.2.2 j) q.1.2.1.card := by
  classical
  refine ⟨⟨q.1.2.1, q.1.2.2⟩, ?_⟩
  apply (mem_clusterCoefficientPairs_iff σ
    (fun j => content q.1.2.2 j) ⟨q.1.2.1, q.1.2.2⟩).mpr
  have hq := (mem_boundedClusterPairs_iff σ k r q.1).mp q.2
  exact ⟨hq.2.2.1, rfl, hq.2.2.2.2.1, fun j => rfl⟩

theorem BoundedClusterObject.toCoefficientObject_toLocalFactor
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ}
    (q : BoundedClusterObject (n := n) σ k r) :
    q.toCoefficientObject.toLocalFactor = q.toLocalFactor := rfl

/-- Independent cluster heads paired with all residual marked tails. -/
noncomputable def independentClusterTailPairs {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (Σ _q : BoundedClusterObject (n := n) σ k r,
      List (LocalFactor d σ)) := by
  classical
  exact (boundedClusterPairs (n := n) σ k r).attach.sigma fun q =>
    factorCoefficientLists
      (n := n - (BoundedClusterObject.toLocalFactor q).length) σ hm
      (removeFactorContent k (BoundedClusterObject.toLocalFactor q))
      (r - (BoundedClusterObject.toLocalFactor q).selected.card)

noncomputable def independentClusterPairToList {m n d : ℕ} {σ : Pattern m}
    {k : Fin d → ℕ} {r : ℕ} :
    (Σ _q : BoundedClusterObject (n := n) σ k r,
      List (LocalFactor d σ)) → List (LocalFactor d σ)
  | ⟨q, Fs⟩ => q.toLocalFactor :: Fs

theorem independentClusterPairToList_injective
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ} :
    Function.Injective
      (independentClusterPairToList
        (n := n) (σ := σ) (k := k) (r := r)) := by
  rintro ⟨q, Fs⟩ ⟨q', Fs'⟩ h
  simp only [independentClusterPairToList] at h
  injection h with hq hFs
  have hqq' := BoundedClusterObject.toLocalFactor_injective hq
  subst q'
  subst Fs'
  rfl

noncomputable def independentClusterExpansionLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (List (LocalFactor d σ)) := by
  classical
  exact (independentClusterTailPairs (n := n) σ hm k r).image
    (independentClusterPairToList (σ := σ))

theorem independentClusterExpansionLists_eq_clusterHead {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    independentClusterExpansionLists (n := n) σ hm k r =
      clusterHeadCoefficientLists (n := n) σ hm k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨pair, hpair, rfl⟩
    rcases pair with ⟨q, Fs⟩
    have htail := (Finset.mem_sigma.mp hpair).2
    have hspec := q.toLocalFactor_spec
    have hcoeff :=
      (cons_mem_factorCoefficientLists_iff_residual σ hm k r
        q.toLocalFactor Fs).mpr ⟨hspec.1, hspec.2.1, hspec.2.2.1, htail⟩
    refine Finset.mem_filter.mpr ⟨hcoeff, ?_⟩
    rcases q with ⟨⟨N, S, w⟩, hq⟩
    simp [independentClusterPairToList, BoundedClusterObject.toLocalFactor,
      ClusterHead]
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [ClusterHead] at hhead
    | cons F Fs =>
        cases F with
        | singleton a => simp [ClusterHead] at hhead
        | cluster N S hstarts w hocc =>
            rcases (cons_mem_factorCoefficientLists_iff_residual σ hm k r
              (LocalFactor.cluster N S hstarts w hocc) Fs).mp hcoeff with
              ⟨hN, hk, hr, htail⟩
            let raw : Σ N : ℕ, Σ _S : Finset ℕ, Word N d := ⟨N, S, w⟩
            have hraw : raw ∈ boundedClusterPairs (n := n) σ k r := by
              apply (mem_boundedClusterPairs_iff σ k r raw).mpr
              refine ⟨hN, ?_, hstarts, hr, hocc, hk⟩
              change S ⊆ Finset.range (N + 1)
              intro i hi
              rw [Finset.mem_range]
              have hibound := hstarts.2.2.2.1 i hi
              omega
            let q : BoundedClusterObject (n := n) σ k r := ⟨raw, hraw⟩
            apply Finset.mem_image.mpr
            refine ⟨⟨q, Fs⟩, ?_, rfl⟩
            apply Finset.mem_sigma.mpr
            exact ⟨by simp [q], htail⟩

/-- Exact coefficient of the independent manuscript product C_sigma times
F_sigma, indexed by genuine cluster coefficient objects. -/
theorem card_independentClusterExpansionLists {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (clusterHeadCoefficientLists (n := n) σ hm k r).card =
      ∑ q : BoundedClusterObject (n := n) σ k r,
        markedCoefficient
          (n := n - (BoundedClusterObject.toLocalFactor q).length) σ
          (removeFactorContent k (BoundedClusterObject.toLocalFactor q))
          (r - (BoundedClusterObject.toLocalFactor q).selected.card) := by
  classical
  rw [← independentClusterExpansionLists_eq_clusterHead σ hm k r]
  unfold independentClusterExpansionLists
  rw [Finset.card_image_of_injective _ independentClusterPairToList_injective]
  unfold independentClusterTailPairs
  rw [Finset.card_sigma]
  simp_rw [card_factorCoefficientLists σ hm]
  rfl

/-- Successor-degree recurrence with the cluster summation now taken over an
independent finite carrier for C_sigma rather than heads extracted from F. -/
theorem markedCoefficient_succ_independent_cluster_recurrence
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n + 1) σ k r =
      (∑ a : Fin d,
        if 0 < k a then
          markedCoefficient (n := n) σ (removeSingletonContent k a) r
        else 0) +
      ∑ q : BoundedClusterObject (n := n + 1) σ k r,
        markedCoefficient
          (n := n + 1 - (BoundedClusterObject.toLocalFactor q).length) σ
          (removeFactorContent k (BoundedClusterObject.toLocalFactor q))
          (r - (BoundedClusterObject.toLocalFactor q).selected.card) := by
  rw [markedCoefficient_three_way_recurrence σ hm k r]
  rw [card_singletonHeadCoefficientLists σ hm k r]
  rw [card_independentClusterExpansionLists σ hm k r]
  simp

end

/-! ### The geometric series recurrence -/

section

/-- Coefficient of the singleton-letter product e1 times F. -/
noncomputable def e1ConvolutionCoefficient {m d : ℕ} (σ : Pattern m)
    (n : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n + 1 => ∑ a : Fin d,
      if 0 < k a then
        markedCoefficient (n := n) σ (removeSingletonContent k a) r
      else 0

theorem card_singletonHeadCoefficientLists_zero {m d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (singletonHeadCoefficientLists (n := 0) σ hm k r).card = 0 := by
  classical
  unfold singletonHeadCoefficientLists
  rw [Finset.card_filter_eq_zero_iff]
  intro G hcoeff hhead
  cases G with
  | nil => simp [SingletonHead] at hhead
  | cons F Fs =>
      cases F with
      | singleton a =>
          have hspec :=
            (mem_factorCoefficientLists_cons_iff σ hm k r
              (LocalFactor.singleton a) Fs).mp hcoeff
          simp only [LocalFactor.length] at hspec
          omega
      | cluster N starts hstarts word hocc =>
          simp [SingletonHead] at hhead

theorem card_singletonHeadCoefficientLists_eq_e1ConvolutionCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    (singletonHeadCoefficientLists (n := n) σ hm k r).card =
      e1ConvolutionCoefficient σ n k r := by
  cases n with
  | zero =>
      exact card_singletonHeadCoefficientLists_zero σ hm k r
  | succ n =>
      exact card_singletonHeadCoefficientLists σ hm k r

/-- Coefficient of the independent cluster product C_sigma times F. -/
noncomputable def clusterConvolutionCoefficient {m d : ℕ}
    (σ : Pattern m)
    (n : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  ∑ q : BoundedClusterObject (n := n) σ k r,
    markedCoefficient
      (n := n - (BoundedClusterObject.toLocalFactor q).length) σ
      (removeFactorContent k (BoundedClusterObject.toLocalFactor q))
      (r - (BoundedClusterObject.toLocalFactor q).selected.card)

theorem card_clusterHeadCoefficientLists_eq_clusterConvolutionCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    (clusterHeadCoefficientLists (n := n) σ hm k r).card =
      clusterConvolutionCoefficient σ n k r := by
  exact card_independentClusterExpansionLists σ hm k r

/-- Exact coefficientwise geometric-series recursion
F_sigma = 1 + (e1 + C_sigma) F_sigma. -/
theorem markedCoefficient_geometric_recurrence {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) +
      e1ConvolutionCoefficient σ n k r +
      clusterConvolutionCoefficient σ n k r := by
  rw [markedCoefficient_three_way_recurrence σ hm k r]
  rw [card_singletonHeadCoefficientLists_eq_e1ConvolutionCoefficient σ hm k r]
  rw [card_clusterHeadCoefficientLists_eq_clusterConvolutionCoefficient σ hm k r]

/-- Integer coefficient form of
(1 - e1 - C_sigma) F_sigma(x,1+t) = 1.
This is the exact formal inverse equation degree by degree. -/
theorem markedCoefficient_formal_inverse_coefficient {m n d : ℕ}
    (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    (markedCoefficient (n := n) σ k r : ℤ) -
      (e1ConvolutionCoefficient σ n k r : ℤ) -
      (clusterConvolutionCoefficient σ n k r : ℤ) =
      if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0 := by
  have h := markedCoefficient_geometric_recurrence (n := n) σ hm k r
  split <;> rename_i hbase
  · rw [ite_eq_left hbase] at h
    have hz : (markedCoefficient (n := n) σ k r : ℤ) =
        1 + (e1ConvolutionCoefficient σ n k r : ℤ) +
          (clusterConvolutionCoefficient σ n k r : ℤ) := by
      exact_mod_cast h
    omega
  · rw [ite_eq_right hbase] at h
    have hz : (markedCoefficient (n := n) σ k r : ℤ) =
        0 + (e1ConvolutionCoefficient σ n k r : ℤ) +
          (clusterConvolutionCoefficient σ n k r : ℤ) := by
      exact_mod_cast h
    omega

end

/-! ## Single-repeat contents -/

section

/-- Number of literal words of exact content and exact total occurrence count. -/
noncomputable def occurrenceContentCount {m : ℕ} (σ : Pattern m)
    (n d : ℕ) (k : Fin d → ℕ) (s : ℕ) : ℕ :=
  ((wordsWithContent n d k).filter fun w => occurrenceCount σ w = s).card

theorem occurrenceContentCount_eq_card_filter {m n d s : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    occurrenceContentCount σ n d k s =
      ((wordsWithContent n d k).filter
        fun w => occurrenceCount σ w = s).card := rfl

/-- A word of physical length n has fewer than n+2 occurrence starts.  This
uniform finite range is deliberately loose by one and remains valid at m=0. -/
theorem occurrenceCount_lt_length_add_two {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) :
    occurrenceCount σ w < n + 2 := by
  classical
  have hocc : occurrenceStarts σ w ⊆ availableStarts n m := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have havail : availableStarts n m ⊆ Finset.range (n + 1) := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have h₁ := Finset.card_le_card hocc
  have h₂ := Finset.card_le_card havail
  simp only [occurrenceCount, Finset.card_range] at h₁ h₂ ⊢
  omega

/-- Coefficientwise form of substituting u=1+t, now grouped by the exact
occurrence total s.  This is the literal finite binomial transform used in the
proof of Lemma lem:quotient. -/
theorem markedCoefficient_eq_sum_occurrenceContentCount_choose
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      ∑ s ∈ Finset.range (n + 2),
        occurrenceContentCount σ n d k s * Nat.choose s r := by
  classical
  rw [markedCoefficient_eq_sum_choose]
  let W := wordsWithContent n d k
  have hmaps : ∀ w ∈ W,
      occurrenceCount σ w ∈ Finset.range (n + 2) := by
    intro w _
    exact Finset.mem_range.mpr (occurrenceCount_lt_length_add_two σ w)
  calc
    (∑ w ∈ W, Nat.choose (occurrenceCount σ w) r) =
        ∑ s ∈ Finset.range (n + 2),
          ∑ w ∈ W with occurrenceCount σ w = s,
            Nat.choose (occurrenceCount σ w) r := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps
        (fun w => Nat.choose (occurrenceCount σ w) r)
    _ = ∑ s ∈ Finset.range (n + 2),
          occurrenceContentCount σ n d k s * Nat.choose s r := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_const_nat]
      · rfl
      · intro w hw
        exact congrArg (fun q => Nat.choose q r)
          (Finset.mem_filter.mp hw).2

/-- Equality of every exact occurrence-count fiber implies equality after
marking at every selected-mark degree. -/
theorem markedCoefficient_eq_of_occurrenceContentCount_eq
    {m n d : ℕ} (σ : Pattern m) (k l : Fin d → ℕ)
    (hcount : ∀ s,
      occurrenceContentCount σ n d k s =
        occurrenceContentCount σ n d l s)
    (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      markedCoefficient (n := n) σ l r := by
  rw [markedCoefficient_eq_sum_occurrenceContentCount_choose,
    markedCoefficient_eq_sum_occurrenceContentCount_choose]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hcount s]

/-- Content with every alphabet letter used once except one specified letter,
which is used twice. -/
def singleRepeatContent {d : ℕ} (a : Fin d) : Fin d → ℕ :=
  fun j => if j = a then 2 else 1

@[simp] theorem singleRepeatContent_self {d : ℕ} (a : Fin d) :
    singleRepeatContent a a = 2 := by
  simp [singleRepeatContent]

theorem singleRepeatContent_other {d : ℕ} {a j : Fin d} (hja : j ≠ a) :
    singleRepeatContent a j = 1 := by
  simp [singleRepeatContent, hja]

/-- Exact formal version of condition (ii) in Theorem thm:main.  Host length
is explicit, as in IsStable; inconsistent lengths contribute zero on both
sides rather than being silently removed. -/
def SatisfiesSingleRepeatTest {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ (d n s : ℕ), 1 ≤ d → ∀ a b : Fin d,
    occurrenceContentCount σ n d (singleRepeatContent a) s =
      occurrenceContentCount σ n d (singleRepeatContent b) s

/-- The manuscript's substitution u=1+t applied to condition (ii): every
marked coefficient of a full-support single-repeat content is independent of
which ordered alphabet letter is doubled. -/
theorem singleRepeatTest_markedCoefficient
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    {d n : ℕ} (hd : 1 ≤ d) (a b : Fin d) (r : ℕ) :
    markedCoefficient (n := n) σ (singleRepeatContent a) r =
      markedCoefficient (n := n) σ (singleRepeatContent b) r := by
  apply markedCoefficient_eq_of_occurrenceContentCount_eq σ
  intro s
  exact htest d n s hd a b

end

/-! ## Merging incomparable positions -/

namespace FinitePosetMerge

abbrev PosetLess {n : ℕ} (rel : Fin n → Fin n → Prop)
    (p q : Fin n) : Prop := rel p q

def PosetIsChain {n : ℕ} (rel : Fin n → Fin n → Prop) : Prop :=
  ∀ p q : Fin n, p ≠ q → rel p q ∨ rel q p

def IsStrictPosetLabeling {n d : ℕ} (rel : Fin n → Fin n → Prop)
    (w : Word n d) : Prop := ∀ p q, rel p q → w p < w q

noncomputable def strictPosetLabelWords {n : ℕ}
    (rel : Fin n → Fin n → Prop) (d : ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter (IsStrictPosetLabeling rel)

noncomputable def strictPosetLabelContentCount {n : ℕ}
    (rel : Fin n → Fin n → Prop) (_n d : ℕ) (k : Fin d → ℕ) : ℕ := by
  classical
  exact ((strictPosetLabelWords rel d).filter fun w => ∀ j, content w j = k j).card

noncomputable def posetLowerSet {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (p : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun q => PosetLess rel q p

theorem mem_posetLowerSet_iff {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (p q : Fin n) :
    q ∈ posetLowerSet rel p ↔ PosetLess rel q p := by
  classical
  simp [posetLowerSet]

theorem posetLess_trans {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] {p q r : Fin n}
    (hpq : PosetLess rel p q)
    (hqr : PosetLess rel q r) :
    PosetLess rel p r :=
  IsTrans.trans p q r hpq hqr

theorem posetLowerSet_ssubset_of_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    {p q : Fin n} (hpq : PosetLess rel p q) :
    posetLowerSet rel p ⊂ posetLowerSet rel q := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro r hr
    exact (mem_posetLowerSet_iff rel q r).mpr
      (posetLess_trans rel
        ((mem_posetLowerSet_iff rel p r).mp hr) hpq)
  · intro heq
    have hpInQ : p ∈ posetLowerSet rel q :=
      (mem_posetLowerSet_iff rel q p).mpr hpq
    have hpInP : p ∈ posetLowerSet rel p := heq ▸ hpInQ
    exact hirr p ((mem_posetLowerSet_iff rel p p).mp hpInP)

theorem posetLowerSet_card_lt_of_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    {p q : Fin n} (hpq : PosetLess rel p q) :
    (posetLowerSet rel p).card < (posetLowerSet rel q).card := by
  exact Finset.card_lt_card
    (posetLowerSet_ssubset_of_less rel hirr hpq)

theorem posetLowerSet_card_lt_length
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (p : Fin n) : (posetLowerSet rel p).card < n := by
  classical
  have hsub : posetLowerSet rel p ⊆ (Finset.univ : Finset (Fin n)) :=
    fun q hq => Finset.mem_univ q
  have hne : posetLowerSet rel p ≠ (Finset.univ : Finset (Fin n)) := by
    intro heq
    have hp : p ∈ posetLowerSet rel p := heq.symm ▸ Finset.mem_univ p
    exact hirr p ((mem_posetLowerSet_iff rel p p).mp hp)
  have hss : posetLowerSet rel p ⊂ (Finset.univ : Finset (Fin n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hcard := Finset.card_lt_card hss
  simpa using hcard

/-- A deterministic key refining the finite poset-poset order. -/
noncomputable def posetTopoKey {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (p : Fin n) : ℕ :=
  (posetLowerSet rel p).card * n + p.val

theorem posetTopoKey_injective {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] : Function.Injective (posetTopoKey (n := n) rel) := by
  intro p q h
  have hmod := congrArg (fun x => x % n) h
  simp [posetTopoKey, Nat.add_mod,
    Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt] at hmod
  exact Fin.ext hmod

theorem posetTopoKey_lt_of_posetLess
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    {p q : Fin n} (hpq : PosetLess rel p q) :
    posetTopoKey rel p < posetTopoKey rel q := by
  have hc := posetLowerSet_card_lt_of_less rel hirr hpq
  unfold posetTopoKey
  calc
    (posetLowerSet rel p).card * n + p.val <
        (posetLowerSet rel p).card * n + n :=
      Nat.add_lt_add_left p.isLt _
    _ = ((posetLowerSet rel p).card + 1) * n := by
      rw [Nat.add_mul]
      simp
    _ ≤ (posetLowerSet rel q).card * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hc)
    _ ≤ (posetLowerSet rel q).card * n + q.val :=
      Nat.le_add_right _ _

/-- Failure of chain comparability gives two distinct incomparable elements of the actual poset relation. -/
theorem exists_incomparable_of_not_posetIsChain
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hnot : ¬ PosetIsChain (n := n) rel) :
    ∃ a b : Fin n, a ≠ b ∧ ¬ PosetLess rel a b ∧
      ¬ PosetLess rel b a := by
  classical
  by_contra hnone
  apply hnot
  intro p q hpq
  by_cases hpq' : PosetLess rel p q
  · exact Or.inl hpq'
  · by_cases hqp' : PosetLess rel q p
    · exact Or.inr hqp'
    · exact (hnone ⟨p, q, hpq, hpq', hqp'⟩).elim

/-- The initial ideal used by the paper: all strict predecessors of either
chosen incomparable position. -/
noncomputable def mergePredecessors {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b : Fin n) : Finset (Fin n) :=
  posetLowerSet rel a ∪ posetLowerSet rel b

theorem mem_mergePredecessors_iff {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b p : Fin n) :
    p ∈ mergePredecessors rel a b ↔
      PosetLess rel p a ∨ PosetLess rel p b := by
  classical
  simp [mergePredecessors, mem_posetLowerSet_iff]

theorem mergePredecessors_isOrderIdeal
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b : Fin n)
    {p q : Fin n} (hpq : PosetLess rel p q)
    (hq : q ∈ mergePredecessors rel a b) :
    p ∈ mergePredecessors rel a b := by
  rw [mem_mergePredecessors_iff] at hq ⊢
  rcases hq with hqa | hqb
  · exact Or.inl (posetLess_trans rel hpq hqa)
  · exact Or.inr (posetLess_trans rel hpq hqb)

theorem left_not_mem_mergePredecessors
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hab : ¬ PosetLess rel a b) :
    a ∉ mergePredecessors rel a b := by
  rw [mem_mergePredecessors_iff]
  exact fun h => h.elim (hirr a) hab

theorem right_not_mem_mergePredecessors
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hba : ¬ PosetLess rel b a) :
    b ∉ mergePredecessors rel a b := by
  rw [mem_mergePredecessors_iff]
  exact fun h => h.elim hba (hirr b)

@[reducible] noncomputable def posetTopoLinearOrder {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] : LinearOrder (Fin n) :=
  LinearOrder.lift' (posetTopoKey rel) (posetTopoKey_injective rel)

noncomputable def mergeMiddle {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b : Fin n) : Finset (Fin n) :=
  mergePredecessors rel a b ∪ {a, b}

noncomputable def mergeRemaining {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b : Fin n) : Finset (Fin n) :=
  Finset.univ \ mergeMiddle rel a b

theorem mergePredecessors_disjoint_pair
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    Disjoint (mergePredecessors rel a b) ({a, b} : Finset (Fin n)) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpab
  rcases hpab with hpa | hpb
  · rw [hpa] at hp
    exact left_not_mem_mergePredecessors rel hirr a b hab hp
  · rw [hpb] at hp
    exact right_not_mem_mergePredecessors rel hirr a b hba hp

theorem mergeMiddle_card
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    (mergeMiddle rel a b).card =
      (mergePredecessors rel a b).card + 2 := by
  classical
  unfold mergeMiddle
  rw [Finset.card_union_of_disjoint
    (mergePredecessors_disjoint_pair rel hirr a b hab hba)]
  simp [hne]

theorem merge_card_decomposition
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    (mergePredecessors rel a b).card + 2 +
        (mergeRemaining rel a b).card = n := by
  classical
  have hmiddle := mergeMiddle_card rel hirr a b hne hab hba
  have hsub : mergeMiddle rel a b ⊆ (Finset.univ : Finset (Fin n)) :=
    fun p hp => Finset.mem_univ p
  have hrem : (mergeRemaining rel a b).card =
      n - (mergeMiddle rel a b).card := by
    unfold mergeRemaining
    rw [Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr hsub]
  have hle : (mergeMiddle rel a b).card ≤ n := by
    simpa using Finset.card_le_card hsub
  rw [hrem, hmiddle]
  omega

theorem mem_mergeRemaining_iff
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (a b p : Fin n) :
    p ∈ mergeRemaining rel a b ↔
      p ∉ mergePredecessors rel a b ∧ p ≠ a ∧ p ≠ b := by
  classical
  simp only [mergeRemaining, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mergeMiddle, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]

noncomputable def posetKeyRank {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) (p : Fin n) : ℕ :=
  (A.filter fun q => posetTopoKey rel q < posetTopoKey rel p).card

theorem posetKeyRank_lt_card {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) (p : Fin n) (hp : p ∈ A) :
    posetKeyRank rel A p < A.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro q hq
    exact (Finset.mem_filter.mp hq).1
  · intro heq
    have hpin : p ∈ A.filter fun q =>
        posetTopoKey rel q < posetTopoKey rel p := by
      rw [heq]
      exact hp
    exact (lt_irrefl _ (Finset.mem_filter.mp hpin).2)

theorem posetKeyRank_lt_of_key_lt {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) (p q : Fin n)
    (hp : p ∈ A) (hkey : posetTopoKey rel p < posetTopoKey rel q) :
    posetKeyRank rel A p < posetKeyRank rel A q := by
  classical
  unfold posetKeyRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrA, hrp⟩
    exact Finset.mem_filter.mpr ⟨hrA, lt_trans hrp hkey⟩
  · intro heq
    have hpq : p ∈ A.filter fun r =>
        posetTopoKey rel r < posetTopoKey rel q :=
      Finset.mem_filter.mpr ⟨hp, hkey⟩
    have hpp : p ∈ A.filter fun r =>
        posetTopoKey rel r < posetTopoKey rel p := by
      rw [heq]
      exact hpq
    exact lt_irrefl _ (Finset.mem_filter.mp hpp).2

noncomputable def posetKeyRankFin {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) (p : A) : Fin A.card :=
  ⟨posetKeyRank rel A p.1, posetKeyRank_lt_card rel A p.1 p.2⟩

theorem posetKeyRankFin_injective {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) :
    Function.Injective (posetKeyRankFin rel A) := by
  intro p q hpq
  apply Subtype.ext
  by_contra hpne
  have hkeyne : posetTopoKey rel p.1 ≠ posetTopoKey rel q.1 := by
    intro hkey
    exact hpne (posetTopoKey_injective rel hkey)
  have hval := congrArg Fin.val hpq
  rcases lt_or_gt_of_ne hkeyne with hlt | hgt
  · have hrank := posetKeyRank_lt_of_key_lt rel A p.1 q.1 p.2 hlt
    exact (ne_of_lt hrank) hval
  · have hrank := posetKeyRank_lt_of_key_lt rel A q.1 p.1 q.2 hgt
    exact (ne_of_gt hrank) hval

theorem posetKeyRankFin_surjective {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (A : Finset (Fin n)) :
    Function.Surjective (posetKeyRankFin rel A) := by
  exact (Fintype.bijective_iff_injective_and_card
    (posetKeyRankFin rel A)).mpr
      ⟨posetKeyRankFin_injective rel A, by simp⟩ |>.2

noncomputable def mergePredecessorRank
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b p : Fin n) : ℕ :=
  posetKeyRank rel (mergePredecessors rel a b) p

noncomputable def mergeRemainingRank
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (a b p : Fin n) : ℕ :=
  posetKeyRank rel (mergeRemaining rel a b) p

theorem mergePredecessorRank_lt_card
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (a b p : Fin n) (hp : p ∈ mergePredecessors rel a b) :
    mergePredecessorRank rel a b p <
      (mergePredecessors rel a b).card :=
  posetKeyRank_lt_card rel _ p hp

theorem mergeRemainingRank_lt_card
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (a b p : Fin n) (hp : p ∈ mergeRemaining rel a b) :
    mergeRemainingRank rel a b p < (mergeRemaining rel a b).card :=
  posetKeyRank_lt_card rel _ p hp

theorem mergePredecessorRank_lt
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b p q : Fin n) (hp : p ∈ mergePredecessors rel a b)
    (_hq : q ∈ mergePredecessors rel a b)
    (hpq : PosetLess rel p q) :
    mergePredecessorRank rel a b p <
      mergePredecessorRank rel a b q := by
  exact posetKeyRank_lt_of_key_lt rel _ p q hp
    (posetTopoKey_lt_of_posetLess rel hirr hpq)

theorem mergeRemainingRank_lt
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b p q : Fin n) (hp : p ∈ mergeRemaining rel a b)
    (_hq : q ∈ mergeRemaining rel a b)
    (hpq : PosetLess rel p q) :
    mergeRemainingRank rel a b p <
      mergeRemainingRank rel a b q := by
  exact posetKeyRank_lt_of_key_lt rel _ p q hp
    (posetTopoKey_lt_of_posetLess rel hirr hpq)

theorem mergeRemaining_of_left_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b q : Fin n) (hab : ¬ PosetLess rel a b)
    (haq : PosetLess rel a q) :
    q ∈ mergeRemaining rel a b := by
  apply (mem_mergeRemaining_iff rel a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hirr a (posetLess_trans rel haq hqa)
    · exact hab (posetLess_trans rel haq hqb)
  · intro hqa
    subst q
    exact hirr a haq
  · intro hqb
    subst q
    exact hab haq

theorem mergeRemaining_of_right_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b q : Fin n) (hba : ¬ PosetLess rel b a)
    (hbq : PosetLess rel b q) :
    q ∈ mergeRemaining rel a b := by
  apply (mem_mergeRemaining_iff rel a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hba (posetLess_trans rel hbq hqa)
    · exact hirr b (posetLess_trans rel hbq hqb)
  · intro hqa
    subst q
    exact hba hbq
  · intro hqb
    subst q
    exact hirr b hbq

theorem mergeRemaining_upward
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (a b p q : Fin n) (hp : p ∈ mergeRemaining rel a b)
    (hpq : PosetLess rel p q) :
    q ∈ mergeRemaining rel a b := by
  rcases (mem_mergeRemaining_iff rel a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  apply (mem_mergeRemaining_iff rel a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hqD
    exact hpD (mergePredecessors_isOrderIdeal rel a b hpq hqD)
  · intro hqa
    subst q
    exact hpD ((mem_mergePredecessors_iff rel a b p).mpr (Or.inl hpq))
  · intro hqb
    subst q
    exact hpD ((mem_mergePredecessors_iff rel a b p).mpr (Or.inr hpq))

/-- The literal one-double word in the proof of Lemma `lem:merge`. -/
noncomputable def nonChainMergeWord
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) : Word n (n - 1) :=
  fun p => by
    let D := mergePredecessors rel a b
    let R := mergeRemaining rel a b
    have hdecomp : D.card + 2 + R.card = n := by
      simpa [D, R] using merge_card_decomposition rel hirr a b hne hab hba
    by_cases hpD : p ∈ D
    · exact ⟨mergePredecessorRank rel a b p, by
        have hr : mergePredecessorRank rel a b p < D.card := by
          simpa [D] using mergePredecessorRank_lt_card rel a b p hpD
        omega⟩
    · by_cases hpAB : p = a ∨ p = b
      · exact ⟨D.card, by omega⟩
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff rel a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        exact ⟨D.card + 1 + mergeRemainingRank rel a b p, by
          have hr : mergeRemainingRank rel a b p < R.card := by
            simpa [R] using mergeRemainingRank_lt_card rel a b p hpR
          omega⟩

theorem nonChainMergeWord_of_mem_predecessors
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a)
    (p : Fin n) (hp : p ∈ mergePredecessors rel a b) :
    (nonChainMergeWord rel hirr a b hne hab hba p).val =
      mergePredecessorRank rel a b p := by
  simp [nonChainMergeWord, hp]

theorem nonChainMergeWord_left
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    (nonChainMergeWord rel hirr a b hne hab hba a).val =
      (mergePredecessors rel a b).card := by
  have ha := left_not_mem_mergePredecessors rel hirr a b hab
  simp [nonChainMergeWord, ha]

theorem nonChainMergeWord_right
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    (nonChainMergeWord rel hirr a b hne hab hba b).val =
      (mergePredecessors rel a b).card := by
  have hb := right_not_mem_mergePredecessors rel hirr a b hba
  simp [nonChainMergeWord, hb]

theorem nonChainMergeWord_of_mem_remaining
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a)
    (p : Fin n) (hp : p ∈ mergeRemaining rel a b) :
    (nonChainMergeWord rel hirr a b hne hab hba p).val =
      (mergePredecessors rel a b).card + 1 +
        mergeRemainingRank rel a b p := by
  rcases (mem_mergeRemaining_iff rel a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  simp [nonChainMergeWord, hpD, hpa, hpb]

theorem nonChainMergeWord_strict_labeling
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    IsStrictPosetLabeling rel
      (nonChainMergeWord rel hirr a b hne hab hba) := by
  intro p q hpq
  change (nonChainMergeWord rel hirr a b hne hab hba p).val <
    (nonChainMergeWord rel hirr a b hne hab hba q).val
  let D := mergePredecessors rel a b
  let R := mergeRemaining rel a b
  by_cases hqD : q ∈ D
  · have hpD : p ∈ D := by
      exact mergePredecessors_isOrderIdeal rel a b hpq hqD
    rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD,
      nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba q hqD]
    exact mergePredecessorRank_lt rel hirr a b p q hpD hqD hpq
  · by_cases hpD : p ∈ D
    · have hpRank : mergePredecessorRank rel a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card rel a b p hpD
      rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD]
      by_cases hqAB : q = a ∨ q = b
      · rcases hqAB with hqa | hqb
        · rw [hqa, nonChainMergeWord_left rel hirr a b hne hab hba]
          exact hpRank
        · rw [hqb, nonChainMergeWord_right rel hirr a b hne hab hba]
          exact hpRank
      · have hqR : q ∈ R := by
          apply (mem_mergeRemaining_iff rel a b q).mpr
          exact ⟨hqD, fun h => hqAB (Or.inl h),
            fun h => hqAB (Or.inr h)⟩
        rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba q hqR]
        have hpRank' : mergePredecessorRank rel a b p <
            (mergePredecessors rel a b).card := by
          simpa [D] using hpRank
        omega
    · by_cases hpAB : p = a ∨ p = b
      · rcases hpAB with hpa | hpb
        · have haq := hpq
          rw [hpa] at haq
          have hqR : q ∈ R :=
            mergeRemaining_of_left_less rel hirr a b q hab haq
          rw [hpa,
            nonChainMergeWord_left rel hirr a b hne hab hba,
            nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba q hqR]
          omega
        · have hbq := hpq
          rw [hpb] at hbq
          have hqR : q ∈ R :=
            mergeRemaining_of_right_less rel hirr a b q hba hbq
          rw [hpb,
            nonChainMergeWord_right rel hirr a b hne hab hba,
            nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba q hqR]
          omega
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff rel a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        have hqR : q ∈ R := mergeRemaining_upward rel a b p q hpR hpq
        rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p hpR,
          nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba q hqR]
        exact Nat.add_lt_add_left
          (mergeRemainingRank_lt rel hirr a b p q hpR hqR hpq) _

noncomputable def nonChainMergeRepeatedLetter
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) : Fin (n - 1) :=
  ⟨(mergePredecessors rel a b).card, by
    have hdecomp := merge_card_decomposition rel hirr a b hne hab hba
    omega⟩

theorem nonChainMergeWord_surjective
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    Function.Surjective (nonChainMergeWord rel hirr a b hne hab hba) := by
  intro j
  let D := mergePredecessors rel a b
  let R := mergeRemaining rel a b
  have hdecomp : D.card + 2 + R.card = n := by
    simpa [D, R] using merge_card_decomposition rel hirr a b hne hab hba
  rcases lt_trichotomy j.val D.card with hj | hj | hj
  · let r : Fin D.card := ⟨j.val, hj⟩
    rcases posetKeyRankFin_surjective rel D r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p.1 p.2]
    exact congrArg Fin.val hp
  · refine ⟨a, Fin.ext ?_⟩
    rw [nonChainMergeWord_left rel hirr a b hne hab hba]
    exact hj.symm
  · have hrlt : j.val - (D.card + 1) < R.card := by omega
    let r : Fin R.card := ⟨j.val - (D.card + 1), hrlt⟩
    rcases posetKeyRankFin_surjective rel R r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p.1 p.2]
    have hval : mergeRemainingRank rel a b p.1 =
        j.val - ((mergePredecessors rel a b).card + 1) := by
      simpa [posetKeyRankFin, mergeRemainingRank, R, D] using
        congrArg Fin.val hp
    have hj' : (mergePredecessors rel a b).card < j.val := by
      simpa [D] using hj
    omega

theorem nonChainMergeWord_eq_repeated_iff
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) (p : Fin n) :
    nonChainMergeWord rel hirr a b hne hab hba p =
        nonChainMergeRepeatedLetter rel hirr a b hne hab hba ↔
      p = a ∨ p = b := by
  let D := mergePredecessors rel a b
  let R := mergeRemaining rel a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · have hr : mergePredecessorRank rel a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card rel a b p hpD
      have hval := congrArg Fin.val hp
      rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD] at hval
      change mergePredecessorRank rel a b p = D.card at hval
      omega
    · by_cases hpAB : p = a ∨ p = b
      · exact hpAB
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff rel a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
        have hval := congrArg Fin.val hp
        rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p hpR] at hval
        change D.card + 1 + mergeRemainingRank rel a b p = D.card at hval
        omega
  · rintro (hpa | hpb)
    · apply Fin.ext
      rw [hpa]
      exact nonChainMergeWord_left rel hirr a b hne hab hba
    · apply Fin.ext
      rw [hpb]
      exact nonChainMergeWord_right rel hirr a b hne hab hba

theorem nonChainMergeWord_repeated_content
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) :
    content (nonChainMergeWord rel hirr a b hne hab hba)
      (nonChainMergeRepeatedLetter rel hirr a b hne hab hba) = 2 := by
  classical
  unfold content
  have hfilter :
      (Finset.univ.filter fun p : Fin n =>
        nonChainMergeWord rel hirr a b hne hab hba p =
          nonChainMergeRepeatedLetter rel hirr a b hne hab hba) = {a, b} := by
    ext p
    simp [nonChainMergeWord_eq_repeated_iff rel hirr a b hne hab hba]
  rw [hfilter]
  exact Finset.card_pair hne

theorem nonChainMergeWord_lt_repeated_iff
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) (p : Fin n) :
    nonChainMergeWord rel hirr a b hne hab hba p <
        nonChainMergeRepeatedLetter rel hirr a b hne hab hba ↔
      p ∈ mergePredecessors rel a b := by
  let D := mergePredecessors rel a b
  let R := mergeRemaining rel a b
  constructor
  · intro hp
    by_contra hpD
    by_cases hpAB : p = a ∨ p = b
    · have heq := (nonChainMergeWord_eq_repeated_iff
        rel hirr a b hne hab hba p).mpr hpAB
      exact (lt_irrefl _ (heq ▸ hp))
    · have hpR : p ∈ R := by
        apply (mem_mergeRemaining_iff rel a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
      change (nonChainMergeWord rel hirr a b hne hab hba p).val <
        (mergePredecessors rel a b).card at hp
      rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p hpR] at hp
      omega
  · intro hpD
    change (nonChainMergeWord rel hirr a b hne hab hba p).val < D.card
    rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD]
    simpa [D] using mergePredecessorRank_lt_card rel a b p hpD

theorem nonChainMergeWord_repeated_lt_iff
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) (p : Fin n) :
    nonChainMergeRepeatedLetter rel hirr a b hne hab hba <
        nonChainMergeWord rel hirr a b hne hab hba p ↔
      p ∈ mergeRemaining rel a b := by
  let D := mergePredecessors rel a b
  let R := mergeRemaining rel a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · change D.card < (nonChainMergeWord rel hirr a b hne hab hba p).val at hp
      rw [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD] at hp
      have hr : mergePredecessorRank rel a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card rel a b p hpD
      omega
    · by_cases hpAB : p = a ∨ p = b
      · have heq := (nonChainMergeWord_eq_repeated_iff
          rel hirr a b hne hab hba p).mpr hpAB
        exact (lt_irrefl _ (heq ▸ hp)).elim
      · apply (mem_mergeRemaining_iff rel a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
  · intro hpR
    change (mergePredecessors rel a b).card <
      (nonChainMergeWord rel hirr a b hne hab hba p).val
    rw [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p hpR]
    omega

theorem nonChainMergeWord_injective_away_from_repeated
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) {p q : Fin n}
    (hp : nonChainMergeWord rel hirr a b hne hab hba p ≠
      nonChainMergeRepeatedLetter rel hirr a b hne hab hba)
    (hpq : nonChainMergeWord rel hirr a b hne hab hba p =
      nonChainMergeWord rel hirr a b hne hab hba q) : p = q := by
  let w := nonChainMergeWord rel hirr a b hne hab hba
  let c := nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  rcases lt_trichotomy (w p) c with hpc | hpc | hcp
  · have hpD := (nonChainMergeWord_lt_repeated_iff
      rel hirr a b hne hab hba p).mp hpc
    have hqD := (nonChainMergeWord_lt_repeated_iff
      rel hirr a b hne hab hba q).mp (hpq ▸ hpc)
    have hrank : posetKeyRankFin rel (mergePredecessors rel a b) ⟨p, hpD⟩ =
        posetKeyRankFin rel (mergePredecessors rel a b) ⟨q, hqD⟩ := by
      apply Fin.ext
      change mergePredecessorRank rel a b p = mergePredecessorRank rel a b q
      have hval := congrArg Fin.val hpq
      simpa [nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba p hpD,
        nonChainMergeWord_of_mem_predecessors rel hirr a b hne hab hba q hqD] using hval
    exact congrArg Subtype.val
      (posetKeyRankFin_injective rel (mergePredecessors rel a b) hrank)
  · exact (hp hpc).elim
  · have hpR := (nonChainMergeWord_repeated_lt_iff
      rel hirr a b hne hab hba p).mp hcp
    have hqR := (nonChainMergeWord_repeated_lt_iff
      rel hirr a b hne hab hba q).mp (hpq ▸ hcp)
    have hrank : posetKeyRankFin rel (mergeRemaining rel a b) ⟨p, hpR⟩ =
        posetKeyRankFin rel (mergeRemaining rel a b) ⟨q, hqR⟩ := by
      apply Fin.ext
      change mergeRemainingRank rel a b p = mergeRemainingRank rel a b q
      have hval := congrArg Fin.val hpq
      simpa [nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba p hpR,
        nonChainMergeWord_of_mem_remaining rel hirr a b hne hab hba q hqR] using hval
    exact congrArg Subtype.val
      (posetKeyRankFin_injective rel (mergeRemaining rel a b) hrank)

theorem nonChainMergeWord_other_content
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a)
    (j : Fin (n - 1))
    (hj : j ≠ nonChainMergeRepeatedLetter rel hirr a b hne hab hba) :
    content (nonChainMergeWord rel hirr a b hne hab hba) j = 1 := by
  classical
  let w := nonChainMergeWord rel hirr a b hne hab hba
  let c := nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  rcases nonChainMergeWord_surjective rel hirr a b hne hab hba j with ⟨p, hpj⟩
  have hpc : w p ≠ c := by
    intro hpc
    apply hj
    exact hpj.symm.trans hpc
  unfold content
  have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hq
      exact (nonChainMergeWord_injective_away_from_repeated
        rel hirr a b hne hab hba (p := p) (q := q)
          hpc (hpj.trans hq.symm)).symm
    · intro hq
      subst q
      exact hpj
  rw [hfilter]
  exact Finset.card_singleton p

theorem nonChainMergeWord_content
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ PosetLess rel a b)
    (hba : ¬ PosetLess rel b a) (j : Fin (n - 1)) :
    content (nonChainMergeWord rel hirr a b hne hab hba) j =
      singleRepeatContent
        (nonChainMergeRepeatedLetter rel hirr a b hne hab hba) j := by
  by_cases hj : j = nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  · subst j
    rw [nonChainMergeWord_repeated_content rel hirr a b hne hab hba]
    exact (singleRepeatContent_self _).symm
  · rw [nonChainMergeWord_other_content rel hirr a b hne hab hba j hj]
    exact (singleRepeatContent_other hj).symm

/-- Manuscript Lemma `lem:merge`: every acyclic non-chain finite poset
poset has a positive coefficient on alphabet `[n-1]` with exactly one doubled
letter. -/
theorem strictPosetLabelContentCount_pos_singleRepeat_of_not_chain
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hnot : ¬ PosetIsChain (n := n) rel) :
    ∃ c : Fin (n - 1),
      0 < strictPosetLabelContentCount rel n (n - 1)
        (singleRepeatContent c) := by
  classical
  rcases exists_incomparable_of_not_posetIsChain rel hnot with
    ⟨a, b, hne, hab, hba⟩
  let c := nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  refine ⟨c, ?_⟩
  unfold strictPosetLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨nonChainMergeWord rel hirr a b hne hab hba, ?_⟩
  simp only [Finset.mem_filter, strictPosetLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨nonChainMergeWord_strict_labeling rel hirr a b hne hab hba,
    nonChainMergeWord_content rel hirr a b hne hab hba⟩

/-- Literal form of the manuscript's unique-minimum hypothesis. -/
def PosetHasUniqueMinimum {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] : Prop :=
  ∃ z : Fin n, ∀ p : Fin n, p ≠ z → PosetLess rel z p

/-- Second sentence of Lemma `lem:merge`: with a unique minimum, the positive
one-double coefficient can be chosen with doubled letter different from the
smallest alphabet letter (index `0` in Lean). -/
theorem strictPosetLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hmin : PosetHasUniqueMinimum (n := n) rel)
    (hnot : ¬ PosetIsChain (n := n) rel) :
    ∃ c : Fin (n - 1), c.val ≠ 0 ∧
      0 < strictPosetLabelContentCount rel n (n - 1)
        (singleRepeatContent c) := by
  classical
  rcases hmin with ⟨z, hz⟩
  rcases exists_incomparable_of_not_posetIsChain rel hnot with
    ⟨a, b, hne, hab, hba⟩
  have hza : z ≠ a := by
    intro hza
    have hbz : b ≠ z := by
      intro hbz
      exact hne (hza.symm.trans hbz.symm)
    have hzab := hz b hbz
    exact hab (by simpa [hza] using hzab)
  have hzb : z ≠ b := by
    intro hzb
    have haz : a ≠ z := by
      intro haz
      exact hne (haz.trans hzb)
    have hzba := hz a haz
    exact hba (by simpa [hzb] using hzba)
  have hzD : z ∈ mergePredecessors rel a b :=
    (mem_mergePredecessors_iff rel a b z).mpr (Or.inl (hz a hza.symm))
  let c := nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  have hcne : c.val ≠ 0 := by
    change (mergePredecessors rel a b).card ≠ 0
    exact Finset.card_ne_zero.mpr ⟨z, hzD⟩
  refine ⟨c, hcne, ?_⟩
  unfold strictPosetLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨nonChainMergeWord rel hirr a b hne hab hba, ?_⟩
  simp only [Finset.mem_filter, strictPosetLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨nonChainMergeWord_strict_labeling rel hirr a b hne hab hba,
    nonChainMergeWord_content rel hirr a b hne hab hba⟩

end FinitePosetMerge

/-! ### Non Chain Merge Labeling -/

section

@[reducible] noncomputable def windowTopoLinearOrder {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) : LinearOrder (Fin n) :=
  LinearOrder.lift' (windowTopoKey σ S) (windowTopoKey_injective σ S)

noncomputable def mergeMiddle {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (a b : Fin n) : Finset (Fin n) :=
  mergePredecessors σ S a b ∪ {a, b}

noncomputable def mergeRemaining {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ \ mergeMiddle σ S a b

theorem mergePredecessors_disjoint_pair
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    Disjoint (mergePredecessors σ S a b) ({a, b} : Finset (Fin n)) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpab
  rcases hpab with hpa | hpb
  · rw [hpa] at hp
    exact left_not_mem_mergePredecessors σ S hirr a b hab hp
  · rw [hpb] at hp
    exact right_not_mem_mergePredecessors σ S hirr a b hba hp

theorem mergeMiddle_card
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    (mergeMiddle σ S a b).card =
      (mergePredecessors σ S a b).card + 2 := by
  classical
  unfold mergeMiddle
  rw [Finset.card_union_of_disjoint
    (mergePredecessors_disjoint_pair σ S hirr a b hab hba)]
  simp [hne]

theorem merge_card_decomposition
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    (mergePredecessors σ S a b).card + 2 +
        (mergeRemaining σ S a b).card = n := by
  classical
  have hmiddle := mergeMiddle_card σ S hirr a b hne hab hba
  have hsub : mergeMiddle σ S a b ⊆ (Finset.univ : Finset (Fin n)) :=
    fun p hp => Finset.mem_univ p
  have hrem : (mergeRemaining σ S a b).card =
      n - (mergeMiddle σ S a b).card := by
    unfold mergeRemaining
    rw [Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr hsub]
  have hle : (mergeMiddle σ S a b).card ≤ n := by
    simpa using Finset.card_le_card hsub
  rw [hrem, hmiddle]
  omega

theorem mem_mergeRemaining_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (a b p : Fin n) :
    p ∈ mergeRemaining σ S a b ↔
      p ∉ mergePredecessors σ S a b ∧ p ≠ a ∧ p ≠ b := by
  classical
  simp only [mergeRemaining, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mergeMiddle, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]

noncomputable def windowKeyRank {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) (p : Fin n) : ℕ :=
  (A.filter fun q => windowTopoKey σ S q < windowTopoKey σ S p).card

theorem windowKeyRank_lt_card {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) (p : Fin n) (hp : p ∈ A) :
    windowKeyRank σ S A p < A.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro q hq
    exact (Finset.mem_filter.mp hq).1
  · intro heq
    have hpin : p ∈ A.filter fun q =>
        windowTopoKey σ S q < windowTopoKey σ S p := by
      rw [heq]
      exact hp
    exact (lt_irrefl _ (Finset.mem_filter.mp hpin).2)

theorem windowKeyRank_lt_of_key_lt {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) (p q : Fin n)
    (hp : p ∈ A) (hkey : windowTopoKey σ S p < windowTopoKey σ S q) :
    windowKeyRank σ S A p < windowKeyRank σ S A q := by
  classical
  unfold windowKeyRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrA, hrp⟩
    exact Finset.mem_filter.mpr ⟨hrA, lt_trans hrp hkey⟩
  · intro heq
    have hpq : p ∈ A.filter fun r =>
        windowTopoKey σ S r < windowTopoKey σ S q :=
      Finset.mem_filter.mpr ⟨hp, hkey⟩
    have hpp : p ∈ A.filter fun r =>
        windowTopoKey σ S r < windowTopoKey σ S p := by
      rw [heq]
      exact hpq
    exact lt_irrefl _ (Finset.mem_filter.mp hpp).2

noncomputable def windowKeyRankFin {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) (p : A) : Fin A.card :=
  ⟨windowKeyRank σ S A p.1, windowKeyRank_lt_card σ S A p.1 p.2⟩

theorem windowKeyRankFin_injective {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) :
    Function.Injective (windowKeyRankFin σ S A) := by
  intro p q hpq
  apply Subtype.ext
  by_contra hpne
  have hkeyne : windowTopoKey σ S p.1 ≠ windowTopoKey σ S q.1 := by
    intro hkey
    exact hpne (windowTopoKey_injective σ S hkey)
  have hval := congrArg Fin.val hpq
  rcases lt_or_gt_of_ne hkeyne with hlt | hgt
  · have hrank := windowKeyRank_lt_of_key_lt σ S A p.1 q.1 p.2 hlt
    exact (ne_of_lt hrank) hval
  · have hrank := windowKeyRank_lt_of_key_lt σ S A q.1 p.1 q.2 hgt
    exact (ne_of_gt hrank) hval

theorem windowKeyRankFin_surjective {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (A : Finset (Fin n)) :
    Function.Surjective (windowKeyRankFin σ S A) := by
  exact (Fintype.bijective_iff_injective_and_card
    (windowKeyRankFin σ S A)).mpr
      ⟨windowKeyRankFin_injective σ S A, by simp⟩ |>.2

noncomputable def mergePredecessorRank
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (a b p : Fin n) : ℕ :=
  windowKeyRank σ S (mergePredecessors σ S a b) p

noncomputable def mergeRemainingRank
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (a b p : Fin n) : ℕ :=
  windowKeyRank σ S (mergeRemaining σ S a b) p

theorem mergePredecessorRank_lt_card
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (a b p : Fin n) (hp : p ∈ mergePredecessors σ S a b) :
    mergePredecessorRank σ S a b p <
      (mergePredecessors σ S a b).card :=
  windowKeyRank_lt_card σ S _ p hp

theorem mergeRemainingRank_lt_card
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (a b p : Fin n) (hp : p ∈ mergeRemaining σ S a b) :
    mergeRemainingRank σ S a b p < (mergeRemaining σ S a b).card :=
  windowKeyRank_lt_card σ S _ p hp

theorem mergePredecessorRank_lt
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b p q : Fin n) (hp : p ∈ mergePredecessors σ S a b)
    (_hq : q ∈ mergePredecessors σ S a b)
    (hpq : WindowPosetLess σ S p q) :
    mergePredecessorRank σ S a b p <
      mergePredecessorRank σ S a b q := by
  exact windowKeyRank_lt_of_key_lt σ S _ p q hp
    (windowTopoKey_lt_of_windowPosetLess σ S hirr hpq)

theorem mergeRemainingRank_lt
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b p q : Fin n) (hp : p ∈ mergeRemaining σ S a b)
    (_hq : q ∈ mergeRemaining σ S a b)
    (hpq : WindowPosetLess σ S p q) :
    mergeRemainingRank σ S a b p <
      mergeRemainingRank σ S a b q := by
  exact windowKeyRank_lt_of_key_lt σ S _ p q hp
    (windowTopoKey_lt_of_windowPosetLess σ S hirr hpq)

theorem mergeRemaining_of_left_less
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b q : Fin n) (hab : ¬ WindowPosetLess σ S a b)
    (haq : WindowPosetLess σ S a q) :
    q ∈ mergeRemaining σ S a b := by
  apply (mem_mergeRemaining_iff σ S a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hirr a (windowPosetLess_trans σ S haq hqa)
    · exact hab (windowPosetLess_trans σ S haq hqb)
  · intro hqa
    subst q
    exact hirr a haq
  · intro hqb
    subst q
    exact hab haq

theorem mergeRemaining_of_right_less
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b q : Fin n) (hba : ¬ WindowPosetLess σ S b a)
    (hbq : WindowPosetLess σ S b q) :
    q ∈ mergeRemaining σ S a b := by
  apply (mem_mergeRemaining_iff σ S a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hba (windowPosetLess_trans σ S hbq hqa)
    · exact hirr b (windowPosetLess_trans σ S hbq hqb)
  · intro hqa
    subst q
    exact hba hbq
  · intro hqb
    subst q
    exact hirr b hbq

theorem mergeRemaining_upward
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (a b p q : Fin n) (hp : p ∈ mergeRemaining σ S a b)
    (hpq : WindowPosetLess σ S p q) :
    q ∈ mergeRemaining σ S a b := by
  rcases (mem_mergeRemaining_iff σ S a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  apply (mem_mergeRemaining_iff σ S a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hqD
    exact hpD (mergePredecessors_isOrderIdeal σ S a b hpq hqD)
  · intro hqa
    subst q
    exact hpD ((mem_mergePredecessors_iff σ S a b p).mpr (Or.inl hpq))
  · intro hqb
    subst q
    exact hpD ((mem_mergePredecessors_iff σ S a b p).mpr (Or.inr hpq))

/-- The literal one-double word in the proof of Lemma `lem:merge`. -/
noncomputable def nonChainMergeWord
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) : Word n (n - 1) :=
  fun p => by
    let D := mergePredecessors σ S a b
    let R := mergeRemaining σ S a b
    have hdecomp : D.card + 2 + R.card = n := by
      simpa [D, R] using merge_card_decomposition σ S hirr a b hne hab hba
    by_cases hpD : p ∈ D
    · exact ⟨mergePredecessorRank σ S a b p, by
        have hr : mergePredecessorRank σ S a b p < D.card := by
          simpa [D] using mergePredecessorRank_lt_card σ S a b p hpD
        omega⟩
    · by_cases hpAB : p = a ∨ p = b
      · exact ⟨D.card, by omega⟩
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff σ S a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        exact ⟨D.card + 1 + mergeRemainingRank σ S a b p, by
          have hr : mergeRemainingRank σ S a b p < R.card := by
            simpa [R] using mergeRemainingRank_lt_card σ S a b p hpR
          omega⟩

theorem nonChainMergeWord_of_mem_predecessors
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a)
    (p : Fin n) (hp : p ∈ mergePredecessors σ S a b) :
    (nonChainMergeWord σ S hirr a b hne hab hba p).val =
      mergePredecessorRank σ S a b p := by
  simp [nonChainMergeWord, hp]

theorem nonChainMergeWord_left
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    (nonChainMergeWord σ S hirr a b hne hab hba a).val =
      (mergePredecessors σ S a b).card := by
  have ha := left_not_mem_mergePredecessors σ S hirr a b hab
  simp [nonChainMergeWord, ha]

theorem nonChainMergeWord_right
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    (nonChainMergeWord σ S hirr a b hne hab hba b).val =
      (mergePredecessors σ S a b).card := by
  have hb := right_not_mem_mergePredecessors σ S hirr a b hba
  simp [nonChainMergeWord, hb]

theorem nonChainMergeWord_of_mem_remaining
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a)
    (p : Fin n) (hp : p ∈ mergeRemaining σ S a b) :
    (nonChainMergeWord σ S hirr a b hne hab hba p).val =
      (mergePredecessors σ S a b).card + 1 +
        mergeRemainingRank σ S a b p := by
  rcases (mem_mergeRemaining_iff σ S a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  simp [nonChainMergeWord, hpD, hpa, hpb]

theorem nonChainMergeWord_strict_labeling
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    IsStrictWindowLabeling σ S
      (nonChainMergeWord σ S hirr a b hne hab hba) := by
  intro p q hpq
  change (nonChainMergeWord σ S hirr a b hne hab hba p).val <
    (nonChainMergeWord σ S hirr a b hne hab hba q).val
  let D := mergePredecessors σ S a b
  let R := mergeRemaining σ S a b
  by_cases hqD : q ∈ D
  · have hpD : p ∈ D := by
      exact mergePredecessors_isOrderIdeal σ S a b hpq hqD
    rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD,
      nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba q hqD]
    exact mergePredecessorRank_lt σ S hirr a b p q hpD hqD hpq
  · by_cases hpD : p ∈ D
    · have hpRank : mergePredecessorRank σ S a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card σ S a b p hpD
      rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD]
      by_cases hqAB : q = a ∨ q = b
      · rcases hqAB with hqa | hqb
        · rw [hqa, nonChainMergeWord_left σ S hirr a b hne hab hba]
          exact hpRank
        · rw [hqb, nonChainMergeWord_right σ S hirr a b hne hab hba]
          exact hpRank
      · have hqR : q ∈ R := by
          apply (mem_mergeRemaining_iff σ S a b q).mpr
          exact ⟨hqD, fun h => hqAB (Or.inl h),
            fun h => hqAB (Or.inr h)⟩
        rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba q hqR]
        have hpRank' : mergePredecessorRank σ S a b p <
            (mergePredecessors σ S a b).card := by
          simpa [D] using hpRank
        omega
    · by_cases hpAB : p = a ∨ p = b
      · rcases hpAB with hpa | hpb
        · have haq := hpq
          rw [hpa] at haq
          have hqR : q ∈ R :=
            mergeRemaining_of_left_less σ S hirr a b q hab haq
          rw [hpa,
            nonChainMergeWord_left σ S hirr a b hne hab hba,
            nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba q hqR]
          omega
        · have hbq := hpq
          rw [hpb] at hbq
          have hqR : q ∈ R :=
            mergeRemaining_of_right_less σ S hirr a b q hba hbq
          rw [hpb,
            nonChainMergeWord_right σ S hirr a b hne hab hba,
            nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba q hqR]
          omega
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff σ S a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        have hqR : q ∈ R := mergeRemaining_upward σ S a b p q hpR hpq
        rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p hpR,
          nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba q hqR]
        exact Nat.add_lt_add_left
          (mergeRemainingRank_lt σ S hirr a b p q hpR hqR hpq) _

noncomputable def nonChainMergeRepeatedLetter
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) : Fin (n - 1) :=
  ⟨(mergePredecessors σ S a b).card, by
    have hdecomp := merge_card_decomposition σ S hirr a b hne hab hba
    omega⟩

theorem nonChainMergeWord_surjective
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    Function.Surjective (nonChainMergeWord σ S hirr a b hne hab hba) := by
  intro j
  let D := mergePredecessors σ S a b
  let R := mergeRemaining σ S a b
  have hdecomp : D.card + 2 + R.card = n := by
    simpa [D, R] using merge_card_decomposition σ S hirr a b hne hab hba
  rcases lt_trichotomy j.val D.card with hj | hj | hj
  · let r : Fin D.card := ⟨j.val, hj⟩
    rcases windowKeyRankFin_surjective σ S D r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p.1 p.2]
    exact congrArg Fin.val hp
  · refine ⟨a, Fin.ext ?_⟩
    rw [nonChainMergeWord_left σ S hirr a b hne hab hba]
    exact hj.symm
  · have hrlt : j.val - (D.card + 1) < R.card := by omega
    let r : Fin R.card := ⟨j.val - (D.card + 1), hrlt⟩
    rcases windowKeyRankFin_surjective σ S R r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p.1 p.2]
    have hval : mergeRemainingRank σ S a b p.1 =
        j.val - ((mergePredecessors σ S a b).card + 1) := by
      simpa [windowKeyRankFin, mergeRemainingRank, R, D] using
        congrArg Fin.val hp
    have hj' : (mergePredecessors σ S a b).card < j.val := by
      simpa [D] using hj
    omega

theorem nonChainMergeWord_eq_repeated_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) (p : Fin n) :
    nonChainMergeWord σ S hirr a b hne hab hba p =
        nonChainMergeRepeatedLetter σ S hirr a b hne hab hba ↔
      p = a ∨ p = b := by
  let D := mergePredecessors σ S a b
  let R := mergeRemaining σ S a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · have hr : mergePredecessorRank σ S a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card σ S a b p hpD
      have hval := congrArg Fin.val hp
      rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD] at hval
      change mergePredecessorRank σ S a b p = D.card at hval
      omega
    · by_cases hpAB : p = a ∨ p = b
      · exact hpAB
      · have hpR : p ∈ R := by
          apply (mem_mergeRemaining_iff σ S a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
        have hval := congrArg Fin.val hp
        rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p hpR] at hval
        change D.card + 1 + mergeRemainingRank σ S a b p = D.card at hval
        omega
  · rintro (hpa | hpb)
    · apply Fin.ext
      rw [hpa]
      exact nonChainMergeWord_left σ S hirr a b hne hab hba
    · apply Fin.ext
      rw [hpb]
      exact nonChainMergeWord_right σ S hirr a b hne hab hba

theorem nonChainMergeWord_repeated_content
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) :
    content (nonChainMergeWord σ S hirr a b hne hab hba)
      (nonChainMergeRepeatedLetter σ S hirr a b hne hab hba) = 2 := by
  classical
  unfold content
  have hfilter :
      (Finset.univ.filter fun p : Fin n =>
        nonChainMergeWord σ S hirr a b hne hab hba p =
          nonChainMergeRepeatedLetter σ S hirr a b hne hab hba) = {a, b} := by
    ext p
    simp [nonChainMergeWord_eq_repeated_iff σ S hirr a b hne hab hba]
  rw [hfilter]
  exact Finset.card_pair hne

theorem nonChainMergeWord_lt_repeated_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) (p : Fin n) :
    nonChainMergeWord σ S hirr a b hne hab hba p <
        nonChainMergeRepeatedLetter σ S hirr a b hne hab hba ↔
      p ∈ mergePredecessors σ S a b := by
  let D := mergePredecessors σ S a b
  let R := mergeRemaining σ S a b
  constructor
  · intro hp
    by_contra hpD
    by_cases hpAB : p = a ∨ p = b
    · have heq := (nonChainMergeWord_eq_repeated_iff
        σ S hirr a b hne hab hba p).mpr hpAB
      exact (lt_irrefl _ (heq ▸ hp))
    · have hpR : p ∈ R := by
        apply (mem_mergeRemaining_iff σ S a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
      change (nonChainMergeWord σ S hirr a b hne hab hba p).val <
        (mergePredecessors σ S a b).card at hp
      rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p hpR] at hp
      omega
  · intro hpD
    change (nonChainMergeWord σ S hirr a b hne hab hba p).val < D.card
    rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD]
    simpa [D] using mergePredecessorRank_lt_card σ S a b p hpD

theorem nonChainMergeWord_repeated_lt_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) (p : Fin n) :
    nonChainMergeRepeatedLetter σ S hirr a b hne hab hba <
        nonChainMergeWord σ S hirr a b hne hab hba p ↔
      p ∈ mergeRemaining σ S a b := by
  let D := mergePredecessors σ S a b
  let R := mergeRemaining σ S a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · change D.card < (nonChainMergeWord σ S hirr a b hne hab hba p).val at hp
      rw [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD] at hp
      have hr : mergePredecessorRank σ S a b p < D.card := by
        simpa [D] using mergePredecessorRank_lt_card σ S a b p hpD
      omega
    · by_cases hpAB : p = a ∨ p = b
      · have heq := (nonChainMergeWord_eq_repeated_iff
          σ S hirr a b hne hab hba p).mpr hpAB
        exact (lt_irrefl _ (heq ▸ hp)).elim
      · apply (mem_mergeRemaining_iff σ S a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
  · intro hpR
    change (mergePredecessors σ S a b).card <
      (nonChainMergeWord σ S hirr a b hne hab hba p).val
    rw [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p hpR]
    omega

theorem nonChainMergeWord_injective_away_from_repeated
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) {p q : Fin n}
    (hp : nonChainMergeWord σ S hirr a b hne hab hba p ≠
      nonChainMergeRepeatedLetter σ S hirr a b hne hab hba)
    (hpq : nonChainMergeWord σ S hirr a b hne hab hba p =
      nonChainMergeWord σ S hirr a b hne hab hba q) : p = q := by
  let w := nonChainMergeWord σ S hirr a b hne hab hba
  let c := nonChainMergeRepeatedLetter σ S hirr a b hne hab hba
  rcases lt_trichotomy (w p) c with hpc | hpc | hcp
  · have hpD := (nonChainMergeWord_lt_repeated_iff
      σ S hirr a b hne hab hba p).mp hpc
    have hqD := (nonChainMergeWord_lt_repeated_iff
      σ S hirr a b hne hab hba q).mp (hpq ▸ hpc)
    have hrank : windowKeyRankFin σ S (mergePredecessors σ S a b) ⟨p, hpD⟩ =
        windowKeyRankFin σ S (mergePredecessors σ S a b) ⟨q, hqD⟩ := by
      apply Fin.ext
      change mergePredecessorRank σ S a b p = mergePredecessorRank σ S a b q
      have hval := congrArg Fin.val hpq
      simpa [nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba p hpD,
        nonChainMergeWord_of_mem_predecessors σ S hirr a b hne hab hba q hqD] using hval
    exact congrArg Subtype.val
      (windowKeyRankFin_injective σ S (mergePredecessors σ S a b) hrank)
  · exact (hp hpc).elim
  · have hpR := (nonChainMergeWord_repeated_lt_iff
      σ S hirr a b hne hab hba p).mp hcp
    have hqR := (nonChainMergeWord_repeated_lt_iff
      σ S hirr a b hne hab hba q).mp (hpq ▸ hcp)
    have hrank : windowKeyRankFin σ S (mergeRemaining σ S a b) ⟨p, hpR⟩ =
        windowKeyRankFin σ S (mergeRemaining σ S a b) ⟨q, hqR⟩ := by
      apply Fin.ext
      change mergeRemainingRank σ S a b p = mergeRemainingRank σ S a b q
      have hval := congrArg Fin.val hpq
      simpa [nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba p hpR,
        nonChainMergeWord_of_mem_remaining σ S hirr a b hne hab hba q hqR] using hval
    exact congrArg Subtype.val
      (windowKeyRankFin_injective σ S (mergeRemaining σ S a b) hrank)

theorem nonChainMergeWord_other_content
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a)
    (j : Fin (n - 1))
    (hj : j ≠ nonChainMergeRepeatedLetter σ S hirr a b hne hab hba) :
    content (nonChainMergeWord σ S hirr a b hne hab hba) j = 1 := by
  classical
  let w := nonChainMergeWord σ S hirr a b hne hab hba
  let c := nonChainMergeRepeatedLetter σ S hirr a b hne hab hba
  rcases nonChainMergeWord_surjective σ S hirr a b hne hab hba j with ⟨p, hpj⟩
  have hpc : w p ≠ c := by
    intro hpc
    apply hj
    exact hpj.symm.trans hpc
  unfold content
  have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hq
      exact (nonChainMergeWord_injective_away_from_repeated
        σ S hirr a b hne hab hba (p := p) (q := q)
          hpc (hpj.trans hq.symm)).symm
    · intro hq
      subst q
      exact hpj
  rw [hfilter]
  exact Finset.card_singleton p

theorem nonChainMergeWord_content
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ WindowPosetLess σ S a b)
    (hba : ¬ WindowPosetLess σ S b a) (j : Fin (n - 1)) :
    content (nonChainMergeWord σ S hirr a b hne hab hba) j =
      singleRepeatContent
        (nonChainMergeRepeatedLetter σ S hirr a b hne hab hba) j := by
  by_cases hj : j = nonChainMergeRepeatedLetter σ S hirr a b hne hab hba
  · subst j
    rw [nonChainMergeWord_repeated_content σ S hirr a b hne hab hba]
    exact (singleRepeatContent_self _).symm
  · rw [nonChainMergeWord_other_content σ S hirr a b hne hab hba j hj]
    exact (singleRepeatContent_other hj).symm

/-- Manuscript Lemma `lem:merge`: every acyclic non-chain literal window
poset has a positive coefficient on alphabet `[n-1]` with exactly one doubled
letter. -/
theorem strictWindowLabelContentCount_pos_singleRepeat_of_not_chain
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hnot : ¬ WindowPosetIsChain (n := n) σ S) :
    ∃ c : Fin (n - 1),
      0 < strictWindowLabelContentCount σ S n (n - 1)
        (singleRepeatContent c) := by
  let : IsTrans (Fin n) (WindowPosetLess σ S) :=
    ⟨fun _ _ _ hpq hqr => Relation.TransGen.trans hpq hqr⟩
  exact FinitePosetMerge.strictPosetLabelContentCount_pos_singleRepeat_of_not_chain
    (WindowPosetLess σ S) hirr hnot

/-- Literal form of the manuscript's unique-minimum hypothesis. -/
def WindowPosetHasUniqueMinimum {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) : Prop :=
  ∃ z : Fin n, ∀ p : Fin n, p ≠ z → WindowPosetLess σ S z p

/-- Second sentence of Lemma `lem:merge`: with a unique minimum, the positive
one-double coefficient can be chosen with doubled letter different from the
smallest alphabet letter (index `0` in Lean). -/
theorem strictWindowLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hmin : WindowPosetHasUniqueMinimum (n := n) σ S)
    (hnot : ¬ WindowPosetIsChain (n := n) σ S) :
    ∃ c : Fin (n - 1), c.val ≠ 0 ∧
      0 < strictWindowLabelContentCount σ S n (n - 1)
        (singleRepeatContent c) := by
  let : IsTrans (Fin n) (WindowPosetLess σ S) :=
    ⟨fun _ _ _ hpq hqr => Relation.TransGen.trans hpq hqr⟩
  exact FinitePosetMerge.strictPosetLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
    (WindowPosetLess σ S) hirr hmin hnot

end

/-! ### Fixed Rank Obstruction -/

section

noncomputable def positionsBelowLabel {n d : ℕ} (w : Word n d)
    (j : Fin d) : Finset (Fin n) :=
  Finset.univ.filter fun p => w p < j

theorem positionsBelowLabel_card_eq_sum_content
    {n d : ℕ} (w : Word n d) (j : Fin d) :
    (positionsBelowLabel w j).card =
      ∑ l : Fin d, if l < j then content w l else 0 := by
  classical
  unfold positionsBelowLabel
  rw [Finset.card_eq_sum_ones]
  rw [← Finset.sum_fiberwise
    (Finset.univ.filter fun p => w p < j) w (fun _ => 1)]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hlj : l < j
  · rw [ite_eq_left hlj]
    simp only [content, Finset.card_eq_sum_ones]
    apply Finset.sum_congr
    · ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hp => hp.2
      · exact fun hpl => ⟨hpl ▸ hlj, hpl⟩
    · intro p hp
      rfl
  · rw [ite_eq_right hlj]
    have hempty : (Finset.univ.filter fun p : Fin n => w p < j).filter
        (fun p => w p = l) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpj, hpl⟩
        exact (hlj (hpl ▸ hpj)).elim
      · simp
    rw [hempty]
    simp

theorem sum_singleRepeatContent_below
    {d : ℕ} (z j : Fin d) :
    (∑ l : Fin d, if l < j then singleRepeatContent z l else 0) =
      j.val + if z < j then 1 else 0 := by
  classical
  have hone : (∑ l : Fin d, if l < j then 1 else 0) = j.val := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter fun l : Fin d => l < j) =
        Finset.Iio j := by
      ext l
      simp
    rw [hset]
    simp [Fin.card_Iio]
  calc
    (∑ l : Fin d, if l < j then singleRepeatContent z l else 0) =
        (∑ l : Fin d, if l < j then 1 else 0) +
        (∑ l : Fin d, if l = z ∧ l < j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hlz : l = z
      · subst l
        by_cases hzj : z < j <;> simp [hzj, singleRepeatContent]
      · by_cases hlj : l < j <;> simp [hlj, hlz, singleRepeatContent]
    _ = j.val + if z < j then 1 else 0 := by
      rw [hone]
      by_cases hzj : z < j
      · rw [ite_eq_left hzj]
        have hsum : (∑ l : Fin d,
            if l = z ∧ l < j then 1 else 0) = 1 := by
          calc
            _ = ∑ l : Fin d, if l = z then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro l hl
              by_cases hlz : l = z
              · subst l
                simp [hzj]
              · simp [hlz]
            _ = 1 := by simp
        rw [hsum]
      · rw [ite_eq_right hzj]
        have hsum : (∑ l : Fin d,
            if l = z ∧ l < j then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          by_cases hlz : l = z
          · subst l
            simp [hzj]
          · simp [hlz]
        rw [hsum]

/-- The literal physical element `c` is comparable with every other element. -/
def WindowPosetComparableAt {m n : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (c : Fin n) : Prop :=
  ∀ p : Fin n, p ≠ c →
    WindowPosetLess σ S p c ∨ WindowPosetLess σ S c p

theorem positionsBelowLabel_eq_windowLowerSet_of_comparable
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w) :
    positionsBelowLabel w (w c) = windowLowerSet σ S c := by
  classical
  ext p
  rw [mem_windowLowerSet_iff]
  simp only [positionsBelowLabel, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    have hne : p ≠ c := by
      intro hpc
      subst p
      exact lt_irrefl _ hp
    rcases hcomp p hne with hpc | hcp
    · exact hpc
    · exact (lt_asymm hp (hlabel c p hcp)).elim
  · intro hpc
    exact hlabel p c hpc

theorem comparable_label_fiber_singleton
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w) :
    (Finset.univ.filter fun p : Fin n => w p = w c) = {c} := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hp
    by_contra hne
    rcases hcomp p hne with hpc | hcp
    · exact (ne_of_lt (hlabel p c hpc)) hp
    · exact (ne_of_gt (hlabel c p hcp)) hp
  · intro hp
    subst p
    rfl

theorem comparable_label_content_one
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w) :
    content w (w c) = 1 := by
  classical
  unfold content
  rw [comparable_label_fiber_singleton σ S c hcomp w hlabel]
  exact Finset.card_singleton c

theorem comparable_rank_equation_of_singleRepeat
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w)
    (z : Fin d) (hcontent : ∀ j, content w j = singleRepeatContent z j) :
    (windowLowerSet σ S c).card =
      (w c).val + if z < w c then 1 else 0 := by
  rw [← positionsBelowLabel_eq_windowLowerSet_of_comparable
    σ S c hcomp w hlabel]
  rw [positionsBelowLabel_card_eq_sum_content]
  simp_rw [hcontent]
  exact sum_singleRepeatContent_below z (w c)

theorem comparable_label_ne_doubled
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n d) (hlabel : IsStrictWindowLabeling σ S w)
    (z : Fin d) (hcontent : ∀ j, content w j = singleRepeatContent z j) :
    w c ≠ z := by
  intro hcz
  have hone := comparable_label_content_one σ S c hcomp w hlabel
  have htwo := hcontent z
  rw [singleRepeatContent_self] at htwo
  rw [hcz] at hone
  omega

/-- Lean's zero-based form of the manuscript's forbidden doubled letter:
letter `1` when the fixed rank is `1`, and letter `r-1` otherwise. -/
noncomputable def fixedRankForbiddenLetter {n : ℕ} (L : ℕ)
    (hn : 2 ≤ n) (hL : L < n) : Fin (n - 1) := by
  by_cases hzero : L = 0
  · exact ⟨0, by omega⟩
  · exact ⟨L - 1, by omega⟩

theorem fixedRankForbiddenLetter_val {n : ℕ} (L : ℕ)
    (hn : 2 ≤ n) (hL : L < n) :
    (fixedRankForbiddenLetter L hn hL).val = if L = 0 then 0 else L - 1 := by
  unfold fixedRankForbiddenLetter
  split <;> rfl

theorem no_strict_labeling_at_fixedRankForbiddenLetter
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hn : 2 ≤ n) (c : Fin n) (hcomp : WindowPosetComparableAt σ S c)
    (w : Word n (n - 1)) (hlabel : IsStrictWindowLabeling σ S w) :
    ¬ (∀ j, content w j = singleRepeatContent
      (fixedRankForbiddenLetter (windowLowerSet σ S c).card hn
        (windowLowerSet_card_lt_length σ S hirr c)) j) := by
  intro hcontent
  let L := (windowLowerSet σ S c).card
  have hL : L < n := windowLowerSet_card_lt_length σ S hirr c
  let z : Fin (n - 1) := fixedRankForbiddenLetter L hn hL
  have hrank := comparable_rank_equation_of_singleRepeat
    σ S c hcomp w hlabel z (by simpa [z, L] using hcontent)
  have hne := comparable_label_ne_doubled
    σ S c hcomp w hlabel z (by simpa [z, L] using hcontent)
  have hvalne : (w c).val ≠ z.val := by
    intro hval
    exact hne (Fin.ext hval)
  by_cases hzero : L = 0
  · have hzval : z.val = 0 := by
      simp [z, fixedRankForbiddenLetter_val, hzero]
    have hwpos : 0 < (w c).val := by omega
    have hzlt : z < w c := by
      change z.val < (w c).val
      omega
    rw [ite_eq_left hzlt] at hrank
    change L = (w c).val + 1 at hrank
    omega
  · have hzval : z.val = L - 1 := by
      simp [z, fixedRankForbiddenLetter_val, hzero]
    by_cases hzlt : z < w c
    · rw [ite_eq_left hzlt] at hrank
      change L = (w c).val + 1 at hrank
      have hzlt' : z.val < (w c).val := hzlt
      omega
    · rw [ite_eq_right hzlt] at hrank
      change L = (w c).val at hrank
      have hwle : (w c).val ≤ z.val := by
        exact le_of_not_gt hzlt
      omega

/-- The fixed-rank missing monomial coefficient in the manuscript. -/
theorem strictWindowLabelContentCount_fixedRankForbidden_eq_zero
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p)
    (hn : 2 ≤ n) (c : Fin n) (hcomp : WindowPosetComparableAt σ S c) :
    strictWindowLabelContentCount σ S n (n - 1)
      (singleRepeatContent
        (fixedRankForbiddenLetter (windowLowerSet σ S c).card hn
          (windowLowerSet_card_lt_length σ S hirr c))) = 0 := by
  classical
  unfold strictWindowLabelContentCount
  rw [Finset.card_eq_zero]
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, strictWindowLabelWords,
      Finset.mem_univ, true_and] at hw
    exact (no_strict_labeling_at_fixedRankForbiddenLetter
      σ S hirr hn c hcomp w hw.1 hw.2).elim
  · intro hw
    simp at hw

end

/-! ## Two windows meeting at a single position -/

section

def twoWindowLength (m : ℕ) : ℕ := 2 * m - 1

def twoWindowStarts (m : ℕ) : Finset ℕ := {0, m - 1}

theorem successiveClusterStarts_single_endpointShift {m : ℕ} :
    successiveClusterStarts [m - 1] = twoWindowStarts m := by
  ext i
  simp [successiveClusterStarts, extendSuccessiveStarts, twoWindowStarts,
    or_comm]

theorem endpointOverlapShift_compatible {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) : IsCompatibleOverlapShift σ (m - 1) := by
  refine ⟨by omega, ?_⟩
  refine ⟨by omega, ?_⟩
  intro a b
  have hab : a = b := by
    apply Fin.ext
    omega
  subst b
  constructor <;> intro h <;> exact (lt_irrefl _ h).elim

theorem twoWindow_windowPosetLess_irrefl {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) :
    ∀ p : Fin (twoWindowLength m),
      ¬ WindowPosetLess σ (twoWindowStarts m) p p := by
  have hshift : ∀ shift ∈ [m - 1], IsCompatibleOverlapShift σ shift := by
    intro shift hmem
    simp only [List.mem_singleton] at hmem
    subst shift
    exact endpointOverlapShift_compatible σ hm
  simpa [successiveClusterStarts_single_endpointShift] using
    (compatibleOverlapShiftSequence_windowPosetLess_irrefl
      (n := twoWindowLength m) σ [m - 1] hshift)

theorem twoWindowStarts_clusterStarts {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) :
    ClusterStarts m (twoWindowLength m) (twoWindowStarts m) := by
  have hshift : ∀ shift ∈ [m - 1], IsCompatibleOverlapShift σ shift := by
    intro shift hmem
    simp only [List.mem_singleton] at hmem
    subst shift
    exact endpointOverlapShift_compatible σ hm
  have hstarts := successiveClusterStarts_clusterStarts σ [m - 1] hshift
  rw [successiveClusterStarts_single_endpointShift] at hstarts
  have hlen : m + (m - 1) = twoWindowLength m := by
    simp [twoWindowLength]
    omega
  rw [← hlen]
  exact hstarts

/-- At length `2m-1`, a cluster with exactly two actual physical marks has
the manuscript's unique start set `{0,m-1}`. -/
theorem clusterStarts_twoWindow_card_two_unique {m : ℕ}
    (hm : 2 ≤ m) {S : Finset ℕ}
    (hS : ClusterStarts m (twoWindowLength m) S)
    (hcard : S.card = 2) :
    S = twoWindowStarts m := by
  have hlast : m - 1 ∈ S := by
    have h := hS.2.2.1
    have hlastIndex : twoWindowLength m - m = m - 1 := by
      simp [twoWindowLength]
      omega
    simpa [hlastIndex] using h
  have hsub : twoWindowStarts m ⊆ S := by
    intro i hi
    simp only [twoWindowStarts, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hS.2.1
    · exact hlast
  have hpairCard : (twoWindowStarts m).card = 2 := by
    have hne : 0 ≠ m - 1 := by omega
    simp [twoWindowStarts, hne]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

def twoWindowSharedPosition {m : ℕ} (hm : 2 ≤ m) :
    Fin (twoWindowLength m) :=
  ⟨m - 1, by simp [twoWindowLength]; omega⟩

/-- The shared element is comparable with every literal physical position,
as stated in the proof of Lemma `lem:endpoints`. -/
theorem twoWindowSharedPosition_comparable {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) :
    WindowPosetComparableAt σ (twoWindowStarts m)
      (twoWindowSharedPosition hm) := by
  intro p hp
  have hpval : p.val ≠ m - 1 := by
    intro hval
    apply hp
    exact Fin.ext hval
  rcases lt_or_gt_of_ne hpval with hleft | hright
  · let a : Fin m := ⟨p.val, by omega⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    have hne : σ a ≠ σ last := by
      intro heq
      have hal := σ.injective heq
      have hval := congrArg Fin.val hal
      exact hpval (by simpa [a, last] using hval)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact Relation.TransGen.single
        ⟨0, by simp [twoWindowStarts], a, last,
          by simp [a], by simp [twoWindowSharedPosition, last], hlt⟩
    · right
      exact Relation.TransGen.single
        ⟨0, by simp [twoWindowStarts], last, a,
          by simp [twoWindowSharedPosition, last], by simp [a], hgt⟩
  · let first : Fin m := ⟨0, by omega⟩
    let a : Fin m := ⟨p.val - (m - 1), by
      have hpbound := p.isLt
      have hlen : twoWindowLength m = (m - 1) + m := by
        simp [twoWindowLength]
        omega
      have hpbound' : p.val < (m - 1) + m := by omega
      omega⟩
    have hapos : 0 < a.val := by simp [a]; omega
    have hne : σ first ≠ σ a := by
      intro heq
      have hfa := σ.injective heq
      have hval := congrArg Fin.val hfa
      simp [first, a] at hval
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      exact Relation.TransGen.single
        ⟨m - 1, by simp [twoWindowStarts], first, a,
          by simp [twoWindowSharedPosition, first], by simp [a]; omega, hlt⟩
    · left
      exact Relation.TransGen.single
        ⟨m - 1, by simp [twoWindowStarts], a, first,
          by simp [a]; omega, by simp [twoWindowSharedPosition, first], hgt⟩

end

/-! ### Two Window Endpoint Coefficient -/

section

theorem clusterStartSets_twoWindow_two {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) :
    clusterStartSets m (twoWindowLength m) 2 = {twoWindowStarts m} := by
  classical
  ext S
  rw [mem_clusterStartSets_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hstarts, hcard⟩
    exact clusterStarts_twoWindow_card_two_unique hm hstarts hcard
  · intro hS
    subst S
    refine ⟨twoWindowStarts_clusterStarts σ hm, ?_⟩
    have hne : 0 ≠ m - 1 := by omega
    simp [twoWindowStarts, hne]

theorem clusterCoefficient_twoWindow_two_eq_strictWindowLabelContentCount
    {m d : ℕ} (σ : Pattern m) (hm : 2 ≤ m) (k : Fin d → ℕ) :
    clusterCoefficient σ (twoWindowLength m) d k 2 =
      strictWindowLabelContentCount σ (twoWindowStarts m)
        (twoWindowLength m) d k := by
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount]
  rw [clusterStartSets_twoWindow_two σ hm]
  simp

theorem clusterCoefficient_pos_singleRepeat_of_twoWindow_not_chain
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hnot : ¬ WindowPosetIsChain (n := twoWindowLength m)
      σ (twoWindowStarts m)) :
    ∃ c : Fin (twoWindowLength m - 1),
      0 < clusterCoefficient σ (twoWindowLength m)
        (twoWindowLength m - 1) (singleRepeatContent c) 2 := by
  rcases strictWindowLabelContentCount_pos_singleRepeat_of_not_chain
      σ (twoWindowStarts m)
      (twoWindow_windowPosetLess_irrefl σ hm) hnot with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [clusterCoefficient_twoWindow_two_eq_strictWindowLabelContentCount
    σ hm]
  exact hc

noncomputable def twoWindowFixedRankForbiddenLetter {m : ℕ}
    (σ : Pattern m) (hm : 2 ≤ m) : Fin (twoWindowLength m - 1) :=
  fixedRankForbiddenLetter
    (windowLowerSet σ (twoWindowStarts m)
      (twoWindowSharedPosition hm)).card
    (by simp [twoWindowLength]; omega)
    (windowLowerSet_card_lt_length σ (twoWindowStarts m)
      (twoWindow_windowPosetLess_irrefl σ hm)
      (twoWindowSharedPosition hm))

theorem clusterCoefficient_twoWindow_fixedRankForbidden_eq_zero
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    clusterCoefficient σ (twoWindowLength m)
      (twoWindowLength m - 1)
      (singleRepeatContent (twoWindowFixedRankForbiddenLetter σ hm)) 2 = 0 := by
  rw [clusterCoefficient_twoWindow_two_eq_strictWindowLabelContentCount
    σ hm]
  exact strictWindowLabelContentCount_fixedRankForbidden_eq_zero
    σ (twoWindowStarts m) (twoWindow_windowPosetLess_irrefl σ hm)
    (by simp [twoWindowLength]; omega) (twoWindowSharedPosition hm)
    (twoWindowSharedPosition_comparable σ hm)

end

/-! ### Order-preserving relabeling of the support -/

section

/-- Positive coordinates of a content vector. -/
def contentSupport {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < k j

@[simp] theorem mem_contentSupport_iff {d : ℕ} {k : Fin d → ℕ}
    {j : Fin d} :
    j ∈ contentSupport k ↔ 0 < k j := by
  simp [contentSupport]

/-- Every letter actually occurring at a physical word position has positive
content. -/
theorem content_pos_at_word_value {n d : ℕ} (w : Word n d) (p : Fin n) :
    0 < content w (w p) := by
  unfold content
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩

theorem word_value_mem_contentSupport_of_content_eq
    {n d : ℕ} {w : Word n d} {k : Fin d → ℕ}
    (hcontent : ∀ j, content w j = k j) (p : Fin n) :
    w p ∈ contentSupport k := by
  rw [mem_contentSupport_iff, ← hcontent]
  exact content_pos_at_word_value w p

/-- Rank-standardize a literal word whose every value lies in A. -/
noncomputable def standardizeWord {n d : ℕ} (A : Finset (Fin d))
    (w : Word n d) (hw : ∀ p, w p ∈ A) : Word n A.card :=
  fun p => (A.orderIsoOfFin rfl).symm ⟨w p, hw p⟩

/-- Return a rank-alphabet word to the original ordered support A. -/
noncomputable def destandardizeWord {n d : ℕ} (A : Finset (Fin d))
    (v : Word n A.card) : Word n d :=
  fun p => ((A.orderIsoOfFin rfl) (v p)).val

theorem destandardize_standardizeWord {n d : ℕ}
    (A : Finset (Fin d)) (w : Word n d) (hw : ∀ p, w p ∈ A) :
    destandardizeWord A (standardizeWord A w hw) = w := by
  funext p
  exact congrArg Subtype.val
    ((A.orderIsoOfFin rfl).apply_symm_apply ⟨w p, hw p⟩)

theorem standardize_destandardizeWord {n d : ℕ}
    (A : Finset (Fin d)) (v : Word n A.card) :
    standardizeWord A (destandardizeWord A v)
      (fun p => (A.orderIsoOfFin rfl (v p)).property) = v := by
  funext p
  exact (A.orderIsoOfFin rfl).symm_apply_apply (v p)

/-- Increasing standardization preserves every strict contiguous occurrence
at the same physical start. -/
theorem occurrenceAt_standardizeWord_iff
    {m n d i : ℕ} (σ : Pattern m) (A : Finset (Fin d))
    (w : Word n d) (hw : ∀ p, w p ∈ A) :
    OccurrenceAt σ (standardizeWord A w hw) i ↔ OccurrenceAt σ w i := by
  constructor
  · rintro ⟨hbound, hcmp⟩
    refine ⟨hbound, ?_⟩
    intro a b
    calc
      w ⟨i + a.val, by omega⟩ < w ⟨i + b.val, by omega⟩ ↔
          (⟨w ⟨i + a.val, by omega⟩, hw _⟩ : A) <
            ⟨w ⟨i + b.val, by omega⟩, hw _⟩ := Iff.rfl
      _ ↔ standardizeWord A w hw ⟨i + a.val, by omega⟩ <
          standardizeWord A w hw ⟨i + b.val, by omega⟩ :=
        (A.orderIsoOfFin rfl).symm.lt_iff_lt.symm
      _ ↔ σ a < σ b := hcmp a b
  · rintro ⟨hbound, hcmp⟩
    refine ⟨hbound, ?_⟩
    intro a b
    calc
      standardizeWord A w hw ⟨i + a.val, by omega⟩ <
          standardizeWord A w hw ⟨i + b.val, by omega⟩ ↔
          (⟨w ⟨i + a.val, by omega⟩, hw _⟩ : A) <
            ⟨w ⟨i + b.val, by omega⟩, hw _⟩ :=
        (A.orderIsoOfFin rfl).symm.lt_iff_lt
      _ ↔ w ⟨i + a.val, by omega⟩ < w ⟨i + b.val, by omega⟩ := Iff.rfl
      _ ↔ σ a < σ b := hcmp a b

theorem occurrenceStarts_standardizeWord
    {m n d : ℕ} (σ : Pattern m) (A : Finset (Fin d))
    (w : Word n d) (hw : ∀ p, w p ∈ A) :
    occurrenceStarts σ (standardizeWord A w hw) = occurrenceStarts σ w := by
  ext i
  rw [mem_occurrenceStarts_iff, mem_occurrenceStarts_iff]
  exact occurrenceAt_standardizeWord_iff σ A w hw

theorem occurrenceCount_standardizeWord
    {m n d : ℕ} (σ : Pattern m) (A : Finset (Fin d))
    (w : Word n d) (hw : ∀ p, w p ∈ A) :
    occurrenceCount σ (standardizeWord A w hw) = occurrenceCount σ w := by
  unfold occurrenceCount
  rw [occurrenceStarts_standardizeWord σ A w hw]

/-- Standardization transports each rank-letter multiplicity to the
corresponding original support letter. -/
theorem content_standardizeWord {n d : ℕ} (A : Finset (Fin d))
    (w : Word n d) (hw : ∀ p, w p ∈ A) (a : Fin A.card) :
    content (standardizeWord A w hw) a =
      content w ((A.orderIsoOfFin rfl) a).val := by
  classical
  unfold content
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    have := congrArg (A.orderIsoOfFin rfl) hp
    simpa [standardizeWord] using congrArg Subtype.val this
  · intro hp
    apply (A.orderIsoOfFin rfl).injective
    apply Subtype.ext
    simpa [standardizeWord] using hp

/-- Destandardization has the matching content on support letters. -/
theorem content_destandardizeWord {n d : ℕ} (A : Finset (Fin d))
    (v : Word n A.card) (a : Fin A.card) :
    content (destandardizeWord A v) ((A.orderIsoOfFin rfl) a).val =
      content v a := by
  classical
  unfold content
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change ((A.orderIsoOfFin rfl) (v p)).val =
      ((A.orderIsoOfFin rfl) a).val ↔ v p = a
  constructor
  · intro hp
    apply (A.orderIsoOfFin rfl).injective
    exact Subtype.ext hp
  · intro hp
    subst a
    rfl

/-- The content vector seen on the rank-standardized support alphabet. -/
noncomputable def supportStandardContent {d : ℕ} (k : Fin d → ℕ) :
    Fin (contentSupport k).card → ℕ :=
  fun a => k (((contentSupport k).orderIsoOfFin rfl) a).val

theorem content_standardizeWord_of_content_eq
    {n d : ℕ} {w : Word n d} {k : Fin d → ℕ}
    (hcontent : ∀ j, content w j = k j)
    (a : Fin (contentSupport k).card) :
    content (standardizeWord (contentSupport k) w
      (word_value_mem_contentSupport_of_content_eq hcontent)) a =
      supportStandardContent k a := by
  rw [content_standardizeWord]
  exact hcontent _

theorem content_destandardizeWord_supportStandardContent
    {n d : ℕ} (k : Fin d → ℕ)
    (v : Word n (contentSupport k).card)
    (hcontent : ∀ a, content v a = supportStandardContent k a)
    (j : Fin d) :
    content (destandardizeWord (contentSupport k) v) j = k j := by
  classical
  by_cases hj : j ∈ contentSupport k
  · let a : Fin (contentSupport k).card :=
      ((contentSupport k).orderIsoOfFin rfl).symm ⟨j, hj⟩
    have haj : (((contentSupport k).orderIsoOfFin rfl) a).val = j := by
      exact congrArg Subtype.val
        (((contentSupport k).orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    calc
      content (destandardizeWord (contentSupport k) v) j =
          content (destandardizeWord (contentSupport k) v)
            (((contentSupport k).orderIsoOfFin rfl) a).val := by rw [haj]
      _ = content v a := content_destandardizeWord _ _ _
      _ = supportStandardContent k a := hcontent a
      _ = k j := by simp [supportStandardContent, haj]
  · have hkj : k j = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      exact hj (mem_contentSupport_iff.mpr hpos)
    rw [hkj]
    unfold content
    rw [Finset.card_eq_zero]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpval
      have hmem : destandardizeWord (contentSupport k) v p ∈
          contentSupport k :=
        ((contentSupport k).orderIsoOfFin rfl (v p)).property
      exact (hj (hpval ▸ hmem)).elim
    · intro hpempty
      simp at hpempty

theorem occurrenceCount_destandardizeWord {m n d : ℕ}
    (σ : Pattern m) (A : Finset (Fin d)) (v : Word n A.card) :
    occurrenceCount σ (destandardizeWord A v) = occurrenceCount σ v := by
  let hw : ∀ p, destandardizeWord A v p ∈ A :=
    fun p => (A.orderIsoOfFin rfl (v p)).property
  have hcount := occurrenceCount_standardizeWord σ A
    (destandardizeWord A v) hw
  have hword := standardize_destandardizeWord A v
  rw [hword] at hcount
  exact hcount.symm

/-- Exact order-preserving support relabeling of occurrence-count fibers.
This is the finite carrier version of the first two sentences in the proof of
Lemma lem:quotient. -/
theorem occurrenceContentCount_eq_supportStandard
    {m n d s : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    occurrenceContentCount σ n d k s =
      occurrenceContentCount σ n (contentSupport k).card
        (supportStandardContent k) s := by
  classical
  unfold occurrenceContentCount
  apply Finset.card_bij
    (fun w hw =>
      standardizeWord (contentSupport k) w
        (word_value_mem_contentSupport_of_content_eq
          ((Finset.mem_filter.mp
            (Finset.mem_filter.mp hw).1).2)))
  · intro w hw
    have hwContent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hwCount : occurrenceCount σ w = s :=
      (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,
        content_standardizeWord_of_content_eq hwContent⟩
    · rw [occurrenceCount_standardizeWord]
      exact hwCount
  · intro w hw v hv heq
    have hwContent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hvContent : ∀ j, content v j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    calc
      w = destandardizeWord (contentSupport k)
          (standardizeWord (contentSupport k) w
            (word_value_mem_contentSupport_of_content_eq hwContent)) :=
        (destandardize_standardizeWord _ _ _).symm
      _ = destandardizeWord (contentSupport k)
          (standardizeWord (contentSupport k) v
            (word_value_mem_contentSupport_of_content_eq hvContent)) := by
        rw [heq]
      _ = v := destandardize_standardizeWord _ _ _
  · intro v hv
    have hvContent : ∀ a, content v a = supportStandardContent k a :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvCount : occurrenceCount σ v = s :=
      (Finset.mem_filter.mp hv).2
    let w := destandardizeWord (contentSupport k) v
    have hwContent : ∀ j, content w j = k j :=
      content_destandardizeWord_supportStandardContent k v hvContent
    have hwCount : occurrenceCount σ w = s := by
      rw [occurrenceCount_destandardizeWord]
      exact hvCount
    have hw : w ∈ (wordsWithContent n d k).filter
        (fun u => occurrenceCount σ u = s) := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hwContent⟩
      · exact hwCount
    refine ⟨w, hw, ?_⟩
    exact standardize_destandardizeWord (contentSupport k) v

end

/-! ### Quotient Survivors -/

section

def permuteContent {d : ℕ} (π : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) : Fin d → ℕ :=
  fun j => k (π.symm j)

def allOneContent (d : ℕ) : Fin d → ℕ := fun _ => 1

def IsSquarefreeContent {d : ℕ} (k : Fin d → ℕ) : Prop :=
  ∀ j, k j ≤ 1

def IsOneDoubleContent {d : ℕ} (k : Fin d → ℕ) : Prop :=
  ∃ a, k a = 2 ∧ ∀ j, j ≠ a → k j ≤ 1

/-- Exact exponent vectors surviving modulo I_d. -/
def IsQuotientSurvivingContent {d : ℕ} (k : Fin d → ℕ) : Prop :=
  IsSquarefreeContent k ∨ IsOneDoubleContent k

theorem contentSupport_permuteContent {d : ℕ} (π : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) :
    contentSupport (permuteContent π k) =
      (contentSupport k).image π := by
  classical
  ext j
  simp only [mem_contentSupport_iff, permuteContent, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨π.symm j, hj, π.apply_symm_apply j⟩
  · rintro ⟨i, hi, rfl⟩
    simpa using hi

theorem contentSupport_card_permuteContent {d : ℕ}
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    (contentSupport (permuteContent π k)).card =
      (contentSupport k).card := by
  classical
  rw [contentSupport_permuteContent]
  exact Finset.card_image_of_injective _ π.injective

theorem squarefree_permuteContent {d : ℕ} (π : Equiv.Perm (Fin d))
    {k : Fin d → ℕ} (hk : IsSquarefreeContent k) :
    IsSquarefreeContent (permuteContent π k) := by
  intro j
  exact hk (π.symm j)

theorem oneDouble_permuteContent {d : ℕ} (π : Equiv.Perm (Fin d))
    {k : Fin d → ℕ} (hk : IsOneDoubleContent k) :
    IsOneDoubleContent (permuteContent π k) := by
  rcases hk with ⟨a, ha, hother⟩
  refine ⟨π a, ?_, ?_⟩
  · simp [permuteContent, ha]
  · intro j hja
    apply hother (π.symm j)
    intro heq
    apply hja
    simpa using congrArg π heq

theorem quotientSurviving_permuteContent {d : ℕ}
    (π : Equiv.Perm (Fin d)) {k : Fin d → ℕ}
    (hk : IsQuotientSurvivingContent k) :
    IsQuotientSurvivingContent (permuteContent π k) := by
  rcases hk with hk | hk
  · exact Or.inl (squarefree_permuteContent π hk)
  · exact Or.inr (oneDouble_permuteContent π hk)

theorem supportStandardContent_eq_allOne_of_squarefree
    {d : ℕ} {k : Fin d → ℕ} (hk : IsSquarefreeContent k) :
    supportStandardContent k = allOneContent (contentSupport k).card := by
  funext a
  let j := (((contentSupport k).orderIsoOfFin rfl) a).val
  have hjmem : j ∈ contentSupport k :=
    ((contentSupport k).orderIsoOfFin rfl a).property
  have hjpos : 0 < k j := mem_contentSupport_iff.mp hjmem
  have hjle : k j ≤ 1 := hk j
  change k j = 1
  omega

theorem supportStandardContent_eq_singleRepeat_of_oneDouble
    {d : ℕ} {k : Fin d → ℕ} (hk : IsOneDoubleContent k) :
    ∃ a : Fin (contentSupport k).card,
      supportStandardContent k = singleRepeatContent a := by
  rcases hk with ⟨j, hjtwo, hother⟩
  have hjmem : j ∈ contentSupport k :=
    mem_contentSupport_iff.mpr (by omega)
  let a : Fin (contentSupport k).card :=
    ((contentSupport k).orderIsoOfFin rfl).symm ⟨j, hjmem⟩
  refine ⟨a, ?_⟩
  funext b
  by_cases hba : b = a
  · subst b
    have haj : (((contentSupport k).orderIsoOfFin rfl) a).val = j :=
      congrArg Subtype.val
        (((contentSupport k).orderIsoOfFin rfl).apply_symm_apply ⟨j, hjmem⟩)
    simp [supportStandardContent, singleRepeatContent, haj, hjtwo]
  · have hcoord : (((contentSupport k).orderIsoOfFin rfl) b).val ≠ j := by
      intro hbj
      apply hba
      apply (contentSupport k).orderIsoOfFin rfl |>.injective
      apply Subtype.ext
      have haj : (((contentSupport k).orderIsoOfFin rfl) a).val = j :=
        congrArg Subtype.val
          (((contentSupport k).orderIsoOfFin rfl).apply_symm_apply ⟨j, hjmem⟩)
      exact hbj.trans haj.symm
    have hbmem : (((contentSupport k).orderIsoOfFin rfl) b).val ∈
        contentSupport k :=
      ((contentSupport k).orderIsoOfFin rfl b).property
    have hbpos := mem_contentSupport_iff.mp hbmem
    have hble := hother _ hcoord
    simp only [singleRepeatContent, hba, ite_false]
    change k (((contentSupport k).orderIsoOfFin rfl b).val) = 1
    omega

/-- Transporting only the finite alphabet cardinal does not change the literal
occurrence-count carrier. -/
theorem occurrenceContentCount_castAlphabet
    {m n s d e : ℕ} (σ : Pattern m) (hde : d = e)
    (k : Fin d → ℕ) :
    occurrenceContentCount σ n d k s =
      occurrenceContentCount σ n e
        (fun j => k (Fin.cast hde.symm j)) s := by
  subst e
  rfl

/-- Condition (ii) makes every exact occurrence-count coefficient surviving
modulo I_d invariant under arbitrary coordinate permutations. -/
theorem singleRepeatTest_occurrenceContentCount_permute_of_surviving
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    {d n s : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k) :
    occurrenceContentCount σ n d k s =
      occurrenceContentCount σ n d (permuteContent π k) s := by
  let l := permuteContent π k
  have hkstd := occurrenceContentCount_eq_supportStandard
    (n := n) (s := s) σ k
  have hlstd := occurrenceContentCount_eq_supportStandard
    (n := n) (s := s) σ l
  have hcard : (contentSupport l).card = (contentSupport k).card :=
    contentSupport_card_permuteContent π k
  rcases hk with hk | hk
  · have hl : IsSquarefreeContent l := squarefree_permuteContent π hk
    have hkone := supportStandardContent_eq_allOne_of_squarefree hk
    have hlone := supportStandardContent_eq_allOne_of_squarefree hl
    calc
      occurrenceContentCount σ n d k s =
          occurrenceContentCount σ n (contentSupport k).card
            (supportStandardContent k) s := hkstd
      _ = occurrenceContentCount σ n (contentSupport k).card
            (allOneContent (contentSupport k).card) s := by rw [hkone]
      _ = occurrenceContentCount σ n (contentSupport l).card
            (allOneContent (contentSupport l).card) s := by rw [hcard]
      _ = occurrenceContentCount σ n (contentSupport l).card
            (supportStandardContent l) s := by rw [hlone]
      _ = occurrenceContentCount σ n d l s := hlstd.symm
  · have hl : IsOneDoubleContent l := oneDouble_permuteContent π hk
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hk with
      ⟨a, hka⟩
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hl with
      ⟨b, hlb⟩
    have hpos : 1 ≤ (contentSupport k).card := by
      rcases hk with ⟨j, hjtwo, -⟩
      apply Finset.card_pos.mpr
      exact ⟨j, mem_contentSupport_iff.mpr (by omega)⟩
    let b' : Fin (contentSupport k).card :=
      Fin.cast hcard b
    have htestab := htest (contentSupport k).card n s hpos a b'
    calc
      occurrenceContentCount σ n d k s =
          occurrenceContentCount σ n (contentSupport k).card
            (supportStandardContent k) s := hkstd
      _ = occurrenceContentCount σ n (contentSupport k).card
            (singleRepeatContent a) s := by rw [hka]
      _ = occurrenceContentCount σ n (contentSupport k).card
            (singleRepeatContent b') s := htestab
      _ = occurrenceContentCount σ n (contentSupport l).card
            (singleRepeatContent b) s := by
        rw [occurrenceContentCount_castAlphabet σ hcard.symm]
        congr 2
        funext j
        simp [singleRepeatContent, b']
      _ = occurrenceContentCount σ n (contentSupport l).card
            (supportStandardContent l) s := by rw [hlb]
      _ = occurrenceContentCount σ n d l s := hlstd.symm

/-- The surviving coefficients of F_sigma(x,1+t) are symmetric, exactly the
first conclusion needed before applying the coefficientwise formal inverse. -/
theorem singleRepeatTest_markedCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      markedCoefficient (n := n) σ (permuteContent π k) r := by
  apply markedCoefficient_eq_of_occurrenceContentCount_eq σ
  intro s
  exact singleRepeatTest_occurrenceContentCount_permute_of_surviving
    htest k π hk

end

/-! ### Recovering cluster coefficients by induction on word length -/

section

/-- The constant coefficient of the literal marked-word series.  Positivity
of the pattern length is used to exclude a selected occurrence in the empty
host word. -/
theorem markedCoefficient_zero {m d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := 0) σ k r =
      if (∀ j, k j = 0) ∧ r = 0 then 1 else 0 := by
  classical
  rw [markedCoefficient_eq_sum_choose]
  by_cases hk : ∀ j, k j = 0
  · have hk' : ∀ j, 0 = k j := fun j => (hk j).symm
    have hocc : occurrenceCount σ (default : Word 0 d) = 0 := by
      rw [occurrenceCount, occurrenceStarts_eq_empty_of_short σ default hm]
      simp
    simp only [wordsWithContent, content, Finset.card_filter,
      Finset.sum_filter]
    simp [hk, hocc]
    cases r <;> simp
  · have hempty : wordsWithContent 0 d k = ∅ := by
      ext w
      constructor
      · intro hw
        have hcontent := (Finset.mem_filter.mp hw).2
        exfalso
        apply hk
        intro j
        have hz : 0 = k j := by
          simpa [content] using hcontent j
        exact hz.symm
      · intro hw
        simp at hw
    rw [hempty]
    simp [hk]

/-- The part of `C_sigma F_sigma` whose literal cluster head already has the
full target host length. -/
noncomputable def fullLengthClusterConvolutionCoefficient {m d : ℕ}
    (σ : Pattern m) (n : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  ∑ q : BoundedClusterObject (n := n) σ k r,
    if q.toLocalFactor.length = n then
      markedCoefficient
        (n := n - q.toLocalFactor.length) σ
        (removeFactorContent k q.toLocalFactor)
        (r - q.toLocalFactor.selected.card)
    else 0

/-- The strict-lower-head part of `C_sigma F_sigma`.  This is the induction
tail in coefficientwise inverse uniqueness. -/
noncomputable def lowerClusterConvolutionCoefficient {m d : ℕ}
    (σ : Pattern m) (n : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  ∑ q : BoundedClusterObject (n := n) σ k r,
    if q.toLocalFactor.length < n then
      markedCoefficient
        (n := n - q.toLocalFactor.length) σ
        (removeFactorContent k q.toLocalFactor)
        (r - q.toLocalFactor.selected.card)
    else 0

/-- The existing literal cluster convolution splits into its full-length
cluster coefficient contribution and a strict-lower-length tail. -/
theorem clusterConvolutionCoefficient_eq_full_add_lower
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    clusterConvolutionCoefficient σ n k r =
      fullLengthClusterConvolutionCoefficient σ n k r +
      lowerClusterConvolutionCoefficient σ n k r := by
  classical
  unfold clusterConvolutionCoefficient
    fullLengthClusterConvolutionCoefficient
    lowerClusterConvolutionCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hle := q.toLocalFactor_spec.1
  by_cases heq : q.toLocalFactor.length = n
  · simp [heq]
  · have hlt : q.toLocalFactor.length < n := by omega
    simp [heq, hlt]

/-- Exact statistics that make a bounded cluster object the target
coefficient itself rather than a shorter head followed by a nonempty tail. -/
def IsExactBoundedClusterObject {m n d : ℕ} {σ : Pattern m}
    {k : Fin d → ℕ} {r : ℕ}
    (q : BoundedClusterObject (n := n) σ k r) : Prop :=
  q.toLocalFactor.length = n ∧
    (∀ j, content q.toLocalFactor.word j = k j) ∧
    q.toLocalFactor.selected.card = r

/-- The finite full-length exact-statistics slice of the bounded literal
cluster-head carrier. -/
noncomputable def exactBoundedClusterObjects {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    Finset (BoundedClusterObject (n := n) σ k r) := by
  classical
  exact Finset.univ.filter IsExactBoundedClusterObject

theorem removeFactorContent_eq_zero_iff_of_le
    {m d : ℕ} {σ : Pattern m} (k : Fin d → ℕ)
    (F : LocalFactor d σ) (hle : ∀ j, content F.word j ≤ k j) :
    (∀ j, removeFactorContent k F j = 0) ↔
      ∀ j, content F.word j = k j := by
  constructor
  · intro hz j
    have hzero := hz j
    have hbound := hle j
    simp only [removeFactorContent] at hzero
    omega
  · intro heq j
    simp [removeFactorContent, heq j]

/-- A full-length literal cluster-head summand is exactly the indicator of
the independent cluster coefficient carrier. -/
theorem fullLengthClusterSummand_eq_indicator
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ)
    (q : BoundedClusterObject (n := n) σ k r) :
    (if q.toLocalFactor.length = n then
      markedCoefficient
        (n := n - q.toLocalFactor.length) σ
        (removeFactorContent k q.toLocalFactor)
        (r - q.toLocalFactor.selected.card)
    else 0) =
      if q ∈ exactBoundedClusterObjects σ k r then 1 else 0 := by
  classical
  have hspec := q.toLocalFactor_spec
  by_cases hlen : q.toLocalFactor.length = n
  · rw [ite_eq_left hlen, hlen, Nat.sub_self]
    rw [markedCoefficient_zero σ hm]
    have hcontent := removeFactorContent_eq_zero_iff_of_le
      k q.toLocalFactor hspec.2.1
    have hmarks :
        r - q.toLocalFactor.selected.card = 0 ↔
          q.toLocalFactor.selected.card = r := by
      omega
    simp only [exactBoundedClusterObjects, Finset.mem_filter,
      Finset.mem_univ, true_and, IsExactBoundedClusterObject, hlen]
    simp only [hcontent, hmarks]
  · have hnot : ¬ IsExactBoundedClusterObject q := by
      intro h
      exact hlen h.1
    simp [hlen, exactBoundedClusterObjects, hnot]

/-- Forget the outer target bounds from an exact bounded object.  The result
is literally one element of the pre-existing independent cluster coefficient
carrier. -/
noncomputable def exactBoundedClusterObjectToCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (q : ↥(exactBoundedClusterObjects (n := n) σ k r)) :
    ClusterCoefficientObject σ n d k r := by
  classical
  rcases q with ⟨⟨⟨N, S, w⟩, hbound⟩, hmem⟩
  have hexact : IsExactBoundedClusterObject
      (⟨⟨N, S, w⟩, hbound⟩ :
        BoundedClusterObject (n := n) σ k r) :=
    (Finset.mem_filter.mp hmem).2
  simp only [IsExactBoundedClusterObject,
    BoundedClusterObject.toLocalFactor, LocalFactor.length,
    LocalFactor.word, LocalFactor.selected] at hexact
  have hN : N = n := hexact.1
  subst N
  refine ⟨⟨S, w⟩, ?_⟩
  apply (mem_clusterCoefficientPairs_iff σ k ⟨S, w⟩).mpr
  have hb := (mem_boundedClusterPairs_iff σ k r ⟨n, S, w⟩).mp hbound
  exact ⟨hb.2.2.1, hexact.2.2, hb.2.2.2.2.1, hexact.2.1⟩

/-- Insert one exact independent cluster coefficient object into the bounded
head carrier at the same target statistics. -/
noncomputable def coefficientToExactBoundedClusterObject
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (q : ClusterCoefficientObject σ n d k r) :
    ↥(exactBoundedClusterObjects (n := n) σ k r) := by
  classical
  rcases q with ⟨⟨S, w⟩, hcoeff⟩
  have hc := (mem_clusterCoefficientPairs_iff σ k ⟨S, w⟩).mp hcoeff
  have hraw : (⟨n, S, w⟩ : Σ N : ℕ, Σ _S : Finset ℕ, Word N d) ∈
      boundedClusterPairs (n := n) σ k r := by
    apply (mem_boundedClusterPairs_iff σ k r ⟨n, S, w⟩).mpr
    refine ⟨le_rfl, ?_, hc.1, hc.2.1.le, hc.2.2.1, ?_⟩
    · intro i hi
      rw [Finset.mem_range]
      change i < n + 1
      have hibound := hc.1.2.2.2.1 i hi
      omega
    · intro j
      rw [hc.2.2.2 j]
  let raw : Σ N : ℕ, Σ _S : Finset ℕ, Word N d := ⟨n, S, w⟩
  let bq : BoundedClusterObject (n := n) σ k r := ⟨raw, hraw⟩
  refine ⟨bq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨rfl, hc.2.2.2, hc.2.1⟩

/-- Exact full-length bounded heads and independent cluster coefficient
objects are the same finite literal carrier. -/
noncomputable def exactBoundedClusterObjectEquiv
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    ↥(exactBoundedClusterObjects (n := n) σ k r) ≃
      ClusterCoefficientObject σ n d k r where
  toFun := exactBoundedClusterObjectToCoefficient σ k r
  invFun := coefficientToExactBoundedClusterObject σ k r
  left_inv := by
    classical
    rintro ⟨⟨⟨N, S, w⟩, hbound⟩, hexact⟩
    have hstats : IsExactBoundedClusterObject
        (⟨⟨N, S, w⟩, hbound⟩ :
          BoundedClusterObject (n := n) σ k r) :=
      (Finset.mem_filter.mp hexact).2
    simp only [IsExactBoundedClusterObject,
      BoundedClusterObject.toLocalFactor, LocalFactor.length,
      LocalFactor.word, LocalFactor.selected] at hstats
    rcases hstats with ⟨hN, -, -⟩
    subst N
    apply Subtype.ext
    apply Subtype.ext
    dsimp [coefficientToExactBoundedClusterObject,
      exactBoundedClusterObjectToCoefficient]
  right_inv := by
    rintro ⟨⟨S, w⟩, hcoeff⟩
    apply Subtype.ext
    dsimp [coefficientToExactBoundedClusterObject,
      exactBoundedClusterObjectToCoefficient]

/-- The exact bounded slice has the cardinality of the actual manuscript
cluster coefficient. -/
theorem card_exactBoundedClusterObjects_eq_clusterCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    (exactBoundedClusterObjects (n := n) σ k r).card =
      clusterCoefficient σ n d k r := by
  classical
  calc
    (exactBoundedClusterObjects (n := n) σ k r).card =
        Fintype.card ↥(exactBoundedClusterObjects (n := n) σ k r) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (ClusterCoefficientObject σ n d k r) :=
      Fintype.card_congr (exactBoundedClusterObjectEquiv σ k r)
    _ = (clusterCoefficientPairs σ n d k r).card := Fintype.card_coe _
    _ = clusterCoefficient σ n d k r := rfl

/-- The full-length part of the literal product `C_sigma F_sigma` is exactly
the actual coefficient of `C_sigma`, not an abstract inverse coefficient. -/
theorem fullLengthClusterConvolutionCoefficient_eq_clusterCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    fullLengthClusterConvolutionCoefficient σ n k r =
      clusterCoefficient σ n d k r := by
  classical
  unfold fullLengthClusterConvolutionCoefficient
  calc
    (∑ q : BoundedClusterObject (n := n) σ k r,
      if q.toLocalFactor.length = n then
        markedCoefficient
          (n := n - q.toLocalFactor.length) σ
          (removeFactorContent k q.toLocalFactor)
          (r - q.toLocalFactor.selected.card)
      else 0) =
        ∑ q : BoundedClusterObject (n := n) σ k r,
          if q ∈ exactBoundedClusterObjects (n := n) σ k r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      exact fullLengthClusterSummand_eq_indicator σ hm k r q
    _ = (exactBoundedClusterObjects (n := n) σ k r).card := by
      simp
      rw [Finset.inter_eq_right.mpr (fun q _ => Finset.mem_attach _ q)]
    _ = clusterCoefficient σ n d k r :=
      card_exactBoundedClusterObjects_eq_clusterCoefficient σ k r

/-- Coefficientwise inverse uniqueness begins with the exact triangular
identity: the actual cluster coefficient plus only strict-lower-length cluster
heads equals the existing `C_sigma F_sigma` coefficient. -/
theorem clusterConvolutionCoefficient_eq_clusterCoefficient_add_lower
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    clusterConvolutionCoefficient σ n k r =
      clusterCoefficient σ n d k r +
      lowerClusterConvolutionCoefficient σ n k r := by
  rw [clusterConvolutionCoefficient_eq_full_add_lower]
  rw [fullLengthClusterConvolutionCoefficient_eq_clusterCoefficient σ hm]

/-- Triangular coefficient recurrence with the manuscript's actual
`clusterCoefficient` isolated from all strictly shorter cluster heads. -/
theorem markedCoefficient_cluster_triangular_recurrence
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) +
      e1ConvolutionCoefficient σ n k r +
      clusterCoefficient σ n d k r +
      lowerClusterConvolutionCoefficient σ n k r := by
  rw [markedCoefficient_geometric_recurrence σ hm]
  rw [clusterConvolutionCoefficient_eq_clusterCoefficient_add_lower σ hm]
  omega

/-- Recover a cluster count from the marked count and shorter clusters. -/
theorem clusterCoefficient_eq_marked_sub_lower
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m)
    (k : Fin d → ℕ) (r : ℕ) :
    clusterCoefficient σ n d k r =
      markedCoefficient (n := n) σ k r -
        (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) -
        e1ConvolutionCoefficient σ n k r -
        lowerClusterConvolutionCoefficient σ n k r := by
  have h := markedCoefficient_cluster_triangular_recurrence
    (n := n) σ hm k r
  omega

end

/-! ### Lower Convolution Grouping -/

section

/-- A content vector bounded coordinatewise by a target content. -/
abbrev BoundedContent {d : ℕ} (k : Fin d → ℕ) :=
  ∀ j, Fin (k j + 1)

/-- Forget only the coordinatewise bound proof. -/
def BoundedContent.toContent {d : ℕ} {k : Fin d → ℕ}
    (h : BoundedContent k) : Fin d → ℕ :=
  fun j => (h j).val

/-- The residual target content after removing one bounded content. -/
def BoundedContent.residual {d : ℕ} (k : Fin d → ℕ)
    (h : BoundedContent k) : Fin d → ℕ :=
  fun j => k j - h.toContent j

/-- Literal bounded cluster heads whose length is strictly below the target
host length. -/
abbrev LowerBoundedClusterObject {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) :=
  {q : BoundedClusterObject (n := n) σ k r //
    q.toLocalFactor.length < n}

/-- The three actual bounded statistics of one strict-lower cluster head. -/
abbrev LowerClusterStatistics {n d : ℕ} (k : Fin d → ℕ) (r : ℕ) :=
  Fin n × BoundedContent k × Fin (r + 1)

/-- Read the exact length, content and selected-start count of a literal
strict-lower bounded head. -/
noncomputable def lowerBoundedClusterStatistics
    {m n d : ℕ} {σ : Pattern m} {k : Fin d → ℕ} {r : ℕ}
    (q : LowerBoundedClusterObject (n := n) σ k r) :
    LowerClusterStatistics (n := n) k r := by
  classical
  have hspec := q.1.toLocalFactor_spec
  exact
    (⟨q.1.toLocalFactor.length, q.2⟩,
      (fun j =>
        ⟨content q.1.toLocalFactor.word j,
          Nat.lt_succ_of_le (hspec.2.1 j)⟩),
      ⟨q.1.toLocalFactor.selected.card,
        Nat.lt_succ_of_le hspec.2.2.1⟩)

/-- The same literal carrier grouped into the fibers of its three actual
statistics.  No coefficient array or surrogate carrier is introduced. -/
abbrev GroupedLowerClusterObject {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) :=
  Σ stats : LowerClusterStatistics (n := n) k r,
    {q : LowerBoundedClusterObject (n := n) σ k r //
      lowerBoundedClusterStatistics q = stats}

/-- The literal strict-lower bounded carrier is exactly the sigma of the
fibers of its actual length/content/selected-count map. -/
noncomputable def lowerBoundedClusterObjectEquivGrouped
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    LowerBoundedClusterObject (n := n) σ k r ≃
      GroupedLowerClusterObject (n := n) σ k r :=
  (Equiv.sigmaFiberEquiv
    (lowerBoundedClusterStatistics
      (σ := σ) (k := k) (r := r))).symm

/-- One fixed fiber of the exact lower-head statistics map. -/
abbrev LowerClusterStatisticsFiber {m n d : ℕ} (σ : Pattern m)
    (k : Fin d → ℕ) (r : ℕ) (N : Fin n)
    (h : BoundedContent k) (s : Fin (r + 1)) :=
  {q : LowerBoundedClusterObject (n := n) σ k r //
    lowerBoundedClusterStatistics q = (N, h, s)}

/-- Forget the target bounds from one fixed statistics fiber.  The result is
literally the pre-existing independent cluster coefficient carrier. -/
noncomputable def lowerStatisticsFiberToCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (N : Fin n) (h : BoundedContent k) (s : Fin (r + 1))
    (q : LowerClusterStatisticsFiber σ k r N h s) :
    ClusterCoefficientObject σ N.val d h.toContent s.val := by
  classical
  rcases q with ⟨⟨⟨⟨L, S, w⟩, hbound⟩, hlt⟩, hstats⟩
  have hNfin := congrArg Prod.fst hstats
  have htail := congrArg Prod.snd hstats
  have hh := congrArg Prod.fst htail
  have hsfin := congrArg Prod.snd htail
  dsimp [lowerBoundedClusterStatistics,
    BoundedClusterObject.toLocalFactor,
    LocalFactor.length, LocalFactor.word, LocalFactor.selected]
      at hNfin hh hsfin
  have hN : L = N.val := congrArg Fin.val hNfin
  subst L
  have hcontent : ∀ j, content w j = h.toContent j := by
    intro j
    exact congrArg Fin.val (congrFun hh j)
  have hselected : S.card = s.val := congrArg Fin.val hsfin
  refine ⟨⟨S, w⟩, ?_⟩
  apply (mem_clusterCoefficientPairs_iff σ h.toContent ⟨S, w⟩).mpr
  have hb := (mem_boundedClusterPairs_iff σ k r
    ⟨N.val, S, w⟩).mp hbound
  exact ⟨hb.2.2.1, hselected, hb.2.2.2.2.1, hcontent⟩

/-- Reinsert an independent coefficient object into the fixed strict-lower
fiber with the same actual statistics. -/
noncomputable def coefficientToLowerStatisticsFiber
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (N : Fin n) (h : BoundedContent k) (s : Fin (r + 1))
    (q : ClusterCoefficientObject σ N.val d h.toContent s.val) :
    LowerClusterStatisticsFiber σ k r N h s := by
  classical
  rcases q with ⟨⟨S, w⟩, hcoeff⟩
  have hc := (mem_clusterCoefficientPairs_iff σ h.toContent
    ⟨S, w⟩).mp hcoeff
  have hraw :
      (⟨N.val, S, w⟩ : Σ L : ℕ, Σ _S : Finset ℕ, Word L d) ∈
        boundedClusterPairs (n := n) σ k r := by
    apply (mem_boundedClusterPairs_iff σ k r
      ⟨N.val, S, w⟩).mpr
    refine ⟨Nat.le_of_lt N.isLt, ?_, hc.1, ?_, hc.2.2.1, ?_⟩
    · intro i hi
      rw [Finset.mem_range]
      change i < N.val + 1
      have hibound := hc.1.2.2.2.1 i hi
      omega
    · rw [hc.2.1]
      exact Nat.le_of_lt_succ s.isLt
    · intro j
      rw [hc.2.2.2 j]
      exact Nat.le_of_lt_succ (h j).isLt
  let raw : Σ L : ℕ, Σ _S : Finset ℕ, Word L d := ⟨N.val, S, w⟩
  let bq : BoundedClusterObject (n := n) σ k r := ⟨raw, hraw⟩
  let lq : LowerBoundedClusterObject (n := n) σ k r := ⟨bq, N.isLt⟩
  refine ⟨lq, ?_⟩
  apply Prod.ext
  · apply Fin.ext
    rfl
  · apply Prod.ext
    · funext j
      apply Fin.ext
      exact hc.2.2.2 j
    · apply Fin.ext
      exact hc.2.1

/-- Every fixed actual-statistics fiber is the corresponding literal
`clusterCoefficient` carrier. -/
noncomputable def lowerStatisticsFiberEquivCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (N : Fin n) (h : BoundedContent k) (s : Fin (r + 1)) :
    LowerClusterStatisticsFiber σ k r N h s ≃
      ClusterCoefficientObject σ N.val d h.toContent s.val where
  toFun := lowerStatisticsFiberToCoefficient σ k r N h s
  invFun := coefficientToLowerStatisticsFiber σ k r N h s
  left_inv := by
    rintro ⟨⟨⟨⟨L, S, w⟩, hbound⟩, hlt⟩, hstats⟩
    have hNfin := congrArg Prod.fst hstats
    dsimp [lowerBoundedClusterStatistics,
      BoundedClusterObject.toLocalFactor,
      LocalFactor.length] at hNfin
    have hN : L = N.val := congrArg Fin.val hNfin
    subst L
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    dsimp [coefficientToLowerStatisticsFiber,
      lowerStatisticsFiberToCoefficient]
  right_inv := by
    rintro ⟨⟨S, w⟩, hcoeff⟩
    apply Subtype.ext
    dsimp [coefficientToLowerStatisticsFiber,
      lowerStatisticsFiberToCoefficient]

/-- The cardinality of each actual-statistics fiber is the corresponding
manuscript cluster coefficient. -/
theorem card_lowerStatisticsFiber_eq_clusterCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (N : Fin n) (h : BoundedContent k) (s : Fin (r + 1)) :
    Fintype.card (LowerClusterStatisticsFiber σ k r N h s) =
      clusterCoefficient σ N.val d h.toContent s.val := by
  classical
  calc
    Fintype.card (LowerClusterStatisticsFiber σ k r N h s) =
        Fintype.card
          (ClusterCoefficientObject σ N.val d h.toContent s.val) :=
      Fintype.card_congr
        (lowerStatisticsFiberEquivCoefficient σ k r N h s)
    _ = (clusterCoefficientPairs σ N.val d h.toContent s.val).card :=
      Fintype.card_coe _
    _ = clusterCoefficient σ N.val d h.toContent s.val := rfl

/-- Remove the indicator from the definition of the strict-lower convolution
without changing its literal bounded-cluster carrier. -/
theorem lowerClusterConvolutionCoefficient_eq_sum_lowerObjects
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    lowerClusterConvolutionCoefficient σ n k r =
      ∑ q : LowerBoundedClusterObject (n := n) σ k r,
        markedCoefficient
          (n := n - q.1.toLocalFactor.length) σ
          (removeFactorContent k q.1.toLocalFactor)
          (r - q.1.toLocalFactor.selected.card) := by
  classical
  unfold lowerClusterConvolutionCoefficient
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- Reindex the strict-lower convolution by the actual statistics map. -/
theorem lowerClusterConvolutionCoefficient_eq_sum_grouped
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    lowerClusterConvolutionCoefficient σ n k r =
      ∑ g : GroupedLowerClusterObject (n := n) σ k r,
        markedCoefficient
          (n := n - g.1.1.val) σ
          (BoundedContent.residual k g.1.2.1)
          (r - g.1.2.2.val) := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_lowerObjects]
  classical
  apply Fintype.sum_equiv (lowerBoundedClusterObjectEquivGrouped σ k r)
  intro q
  rfl

/-- Exact grouped formula for the strict-lower convolution.  Every coefficient
factor is the manuscript's literal `clusterCoefficient` at the head's actual
statistics; the second factor is the actual residual marked coefficient. -/
theorem lowerClusterConvolutionCoefficient_eq_sum_statistics
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    lowerClusterConvolutionCoefficient σ n k r =
      ∑ stats : LowerClusterStatistics (n := n) k r,
        clusterCoefficient σ stats.1.val d
            stats.2.1.toContent stats.2.2.val *
          markedCoefficient
            (n := n - stats.1.val) σ
            (BoundedContent.residual k stats.2.1)
            (r - stats.2.2.val) := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_grouped]
  classical
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro stats
  rw [show
      (∑ _q : {q : LowerBoundedClusterObject (n := n) σ k r //
          lowerBoundedClusterStatistics q = stats},
        markedCoefficient
          (n := n - stats.1.val) σ
          (BoundedContent.residual k stats.2.1)
          (r - stats.2.2.val)) =
        Fintype.card
            {q : LowerBoundedClusterObject (n := n) σ k r //
              lowerBoundedClusterStatistics q = stats} *
          markedCoefficient
            (n := n - stats.1.val) σ
            (BoundedContent.residual k stats.2.1)
            (r - stats.2.2.val) by simp]
  rcases stats with ⟨N, h, s⟩
  rw [card_lowerStatisticsFiber_eq_clusterCoefficient σ k r N h s]

end

/-! ### Lower Convolution Permutation -/

section

/-- Relabel a coordinatewise bounded content by an alphabet permutation. -/
def permuteBoundedContent {d : ℕ} (π : Equiv.Perm (Fin d))
    {k : Fin d → ℕ} (h : BoundedContent k) :
    BoundedContent (permuteContent π k) :=
  fun j => ⟨(h (π.symm j)).val, by
    simpa [permuteContent] using (h (π.symm j)).isLt⟩

/-- Bounded contents themselves form the expected coordinate-permutation
equivalence. -/
def boundedContentPermEquiv {d : ℕ} (π : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) :
    BoundedContent k ≃ BoundedContent (permuteContent π k) where
  toFun := permuteBoundedContent π
  invFun := fun h j => ⟨(h (π j)).val, by
    simpa [permuteContent] using (h (π j)).isLt⟩
  left_inv := by
    intro h
    funext j
    apply Fin.ext
    simpa [permuteBoundedContent] using
      congrArg (fun x => (h x).val) (π.symm_apply_apply j)
  right_inv := by
    intro h
    funext j
    apply Fin.ext
    simpa [permuteBoundedContent] using
      congrArg (fun x => (h x).val) (π.apply_symm_apply j)

@[simp] theorem permuteBoundedContent_toContent
    {d : ℕ} (π : Equiv.Perm (Fin d)) {k : Fin d → ℕ}
    (h : BoundedContent k) :
    (permuteBoundedContent π h).toContent =
      permuteContent π h.toContent := by
  rfl

@[simp] theorem permuteBoundedContent_residual
    {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ)
    (h : BoundedContent k) :
    BoundedContent.residual (permuteContent π k)
        (permuteBoundedContent π h) =
      permuteContent π (BoundedContent.residual k h) := by
  rfl

/-- The quotient-surviving exponent vectors are downward closed under
coordinatewise comparison. -/
theorem quotientSurviving_of_le
    {d : ℕ} {k h : Fin d → ℕ}
    (hk : IsQuotientSurvivingContent k)
    (hle : ∀ j, h j ≤ k j) :
    IsQuotientSurvivingContent h := by
  rcases hk with hk | hk
  · exact Or.inl (fun j => (hle j).trans (hk j))
  · rcases hk with ⟨a, ha, hother⟩
    by_cases htwo : h a = 2
    · refine Or.inr ⟨a, htwo, ?_⟩
      intro j hja
      exact (hle j).trans (hother j hja)
    · refine Or.inl ?_
      intro j
      by_cases hja : j = a
      · subst j
        have hha : h a ≤ 2 := by simpa [ha] using hle a
        omega
      · exact (hle j).trans (hother j hja)

/-- Every exact bounded head content below a surviving target also survives
the manuscript ideal. -/
theorem boundedContent_toContent_surviving
    {d : ℕ} {k : Fin d → ℕ}
    (hk : IsQuotientSurvivingContent k) (h : BoundedContent k) :
    IsQuotientSurvivingContent h.toContent := by
  apply quotientSurviving_of_le hk
  intro j
  exact Nat.le_of_lt_succ (h j).isLt

/-- The actual residual target after removing a bounded head also survives
the manuscript ideal. -/
theorem boundedContent_residual_surviving
    {d : ℕ} {k : Fin d → ℕ}
    (hk : IsQuotientSurvivingContent k) (h : BoundedContent k) :
    IsQuotientSurvivingContent (BoundedContent.residual k h) := by
  apply quotientSurviving_of_le hk
  intro j
  exact Nat.sub_le _ _

/-- Removing a singleton letter commutes with the same coordinate
permutation. -/
theorem removeSingletonContent_permute
    {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (a : Fin d) :
    removeSingletonContent (permuteContent π k) (π a) =
      permuteContent π (removeSingletonContent k a) := by
  funext j
  by_cases hj : j = π a
  · subst j
    simp [removeSingletonContent, permuteContent]
  · have hsymm : π.symm j ≠ a := by
      intro h
      apply hj
      simpa using congrArg π h
    simp [removeSingletonContent, permuteContent, hj, hsymm]

/-- The literal singleton-head convolution is symmetric on every surviving
target content. -/
theorem singleRepeatTest_e1ConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k) (r : ℕ) :
    e1ConvolutionCoefficient σ n k r =
      e1ConvolutionCoefficient σ n (permuteContent π k) r := by
  cases n with
  | zero => rfl
  | succ n =>
      simp only [e1ConvolutionCoefficient]
      nth_rewrite 2 [← Equiv.sum_comp π]
      apply Fintype.sum_congr
      intro a
      simp only [permuteContent, Equiv.symm_apply_apply]
      by_cases ha : 0 < k a
      · rw [ite_eq_left ha, ite_eq_left ha]
        rw [removeSingletonContent_permute]
        apply singleRepeatTest_markedCoefficient_permute_of_surviving htest
        apply quotientSurviving_of_le hk
        intro j
        by_cases hja : j = a
        · simp [removeSingletonContent, hja]
        · simp [removeSingletonContent, hja]
      · rw [ite_eq_right ha, ite_eq_right ha]

/-- Coordinate permutation of the complete actual-statistics index used by
the grouped strict-lower convolution. -/
def lowerClusterStatisticsPermEquiv {n d : ℕ}
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (r : ℕ) :
    LowerClusterStatistics (n := n) k r ≃
      LowerClusterStatistics (n := n) (permuteContent π k) r :=
  Equiv.prodCongr (Equiv.refl _) <|
    Equiv.prodCongr (boundedContentPermEquiv π k) (Equiv.refl _)

/-- If all strictly shorter actual cluster coefficients already transport,
then the literal strict-lower convolution at the current host length
transports as well. -/
theorem singleRepeatTest_lowerClusterConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k) (r : ℕ)
    (hcluster : ∀ (N : ℕ), N < n → ∀ (c : Fin d → ℕ) (s : ℕ),
      IsQuotientSurvivingContent c →
      clusterCoefficient σ N d c s =
        clusterCoefficient σ N d (permuteContent π c) s) :
    lowerClusterConvolutionCoefficient σ n k r =
      lowerClusterConvolutionCoefficient σ n (permuteContent π k) r := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_statistics,
    lowerClusterConvolutionCoefficient_eq_sum_statistics]
  classical
  apply Fintype.sum_equiv (lowerClusterStatisticsPermEquiv π k r)
  rintro ⟨N, h, s⟩
  simp only [lowerClusterStatisticsPermEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    boundedContentPermEquiv, Equiv.coe_fn_mk]
  rw [permuteBoundedContent_toContent,
    permuteBoundedContent_residual]
  rw [hcluster N.val N.isLt h.toContent s.val
    (boundedContent_toContent_surviving hk h)]
  rw [singleRepeatTest_markedCoefficient_permute_of_surviving htest
    (BoundedContent.residual k h) π
    (boundedContent_residual_surviving hk h)]

@[simp] theorem allZero_permuteContent_iff
    {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    (∀ j, permuteContent π k j = 0) ↔ ∀ j, k j = 0 := by
  constructor
  · intro h j
    have hj := h (π j)
    simpa [permuteContent] using hj
  · intro h j
    exact h (π.symm j)

/-- Condition (ii) determines every surviving coefficient of the manuscript's
actual cluster series modulo `I_d`.  The proof is triangular induction on the
literal head length, using only strictly shorter cluster heads. -/
theorem singleRepeatTest_clusterCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} (htest : SatisfiesSingleRepeatTest σ)
    (hm : 0 < m) {d n : ℕ} (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : ℕ) :
    clusterCoefficient σ n d k r =
      clusterCoefficient σ n d (permuteContent π k) r := by
  induction n using Nat.strong_induction_on generalizing k r with
  | h n ih =>
      rw [clusterCoefficient_eq_marked_sub_lower σ hm k r,
        clusterCoefficient_eq_marked_sub_lower σ hm
          (permuteContent π k) r]
      rw [singleRepeatTest_markedCoefficient_permute_of_surviving
        htest k π hk r]
      rw [singleRepeatTest_e1ConvolutionCoefficient_permute_of_surviving
        htest k π hk r]
      rw [singleRepeatTest_lowerClusterConvolutionCoefficient_permute_of_surviving
        htest k π hk r]
      · simp
      · intro N hN c s hc
        exact ih N hN c hc s

end

/-! ### Two Window Endpoint Chain -/

section

theorem singleRepeatContent_quotientSurviving {d : ℕ} (a : Fin d) :
    IsQuotientSurvivingContent (singleRepeatContent a) := by
  right
  refine ⟨a, singleRepeatContent_self a, ?_⟩
  intro j hja
  rw [singleRepeatContent_other hja]

theorem permuteContent_swap_singleRepeatContent {d : ℕ} (a b : Fin d) :
    permuteContent (Equiv.swap a b) (singleRepeatContent a) =
      singleRepeatContent b := by
  funext j
  simp [permuteContent, singleRepeatContent, Equiv.swap_apply_eq_iff]

/-- The coefficient contradiction in Lemma `lem:endpoints`, before the final
geometric classification of the two glued chains. -/
theorem twoWindow_windowPosetIsChain_of_singleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) :
    WindowPosetIsChain (n := twoWindowLength m) σ (twoWindowStarts m) := by
  by_contra hnot
  rcases clusterCoefficient_pos_singleRepeat_of_twoWindow_not_chain
      σ hm hnot with ⟨c, hcpos⟩
  let z := twoWindowFixedRankForbiddenLetter σ hm
  let π : Equiv.Perm (Fin (twoWindowLength m - 1)) := Equiv.swap c z
  have hsymm := singleRepeatTest_clusterCoefficient_permute_of_surviving
    (n := twoWindowLength m) htest (by omega) (singleRepeatContent c) π
    (singleRepeatContent_quotientSurviving c) 2
  have hperm : permuteContent π (singleRepeatContent c) =
      singleRepeatContent z := by
    exact permuteContent_swap_singleRepeatContent c z
  rw [hperm] at hsymm
  have hzero := clusterCoefficient_twoWindow_fixedRankForbidden_eq_zero σ hm
  change clusterCoefficient σ (twoWindowLength m)
      (twoWindowLength m - 1) (singleRepeatContent z) 2 = 0 at hzero
  rw [hzero] at hsymm
  omega

end

/-! ### Two Window Endpoint Geometry -/

section

theorem twoWindowStarts_eq_insert_right (m : ℕ) :
    twoWindowStarts m = insert (m - 1) {0} := by
  ext i
  simp [twoWindowStarts, or_comm]

theorem twoWindow_edge_left_or_right {m : ℕ} (σ : Pattern m)
    {p q : Fin (twoWindowLength m)}
    (h : WindowChainLess σ (twoWindowStarts m) p q) :
    (p.val < m ∧ q.val < m) ∨
      (m - 1 ≤ p.val ∧ m - 1 ≤ q.val) := by
  rcases h with ⟨i, hi, a, b, hpa, hqb, hab⟩
  simp only [twoWindowStarts, Finset.mem_insert,
    Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · left
    constructor <;> omega
  · right
    constructor <;> omega

def patternFirst {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩

def patternLast {m : ℕ} (hm : 2 ≤ m) : Fin m := ⟨m - 1, by omega⟩

def twoWindowLeftPosition {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    Fin (twoWindowLength m) :=
  ⟨a.val, by simp [twoWindowLength]; omega⟩

def twoWindowRightPosition {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    Fin (twoWindowLength m) :=
  ⟨m - 1 + a.val, by simp [twoWindowLength]; omega⟩

theorem firstWindow_single_to_poset {m : ℕ} (σ : Pattern m)
    {p q : Fin (twoWindowLength m)}
    (h : SingleWindowLess σ 0 p q) :
    WindowPosetLess σ (twoWindowStarts m) p q := by
  rcases h with ⟨a, b, hpa, hqb, hab⟩
  exact Relation.TransGen.single
    ⟨0, by simp [twoWindowStarts], a, b, hpa, hqb, hab⟩

theorem secondWindow_single_to_poset {m : ℕ} (σ : Pattern m)
    {p q : Fin (twoWindowLength m)}
    (h : SingleWindowLess σ (m - 1) p q) :
    WindowPosetLess σ (twoWindowStarts m) p q := by
  rcases h with ⟨a, b, hpa, hqb, hab⟩
  exact Relation.TransGen.single
    ⟨m - 1, by simp [twoWindowStarts], a, b, hpa, hqb, hab⟩

theorem firstWindow_pattern_comparison {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) {a b : Fin m} (hab : σ a < σ b) :
    WindowPosetLess σ (twoWindowStarts m)
      (twoWindowLeftPosition hm a) (twoWindowLeftPosition hm b) := by
  apply firstWindow_single_to_poset σ
  exact ⟨a, b, by simp [twoWindowLeftPosition],
    by simp [twoWindowLeftPosition], hab⟩

theorem secondWindow_pattern_comparison {m : ℕ} (σ : Pattern m)
    (hm : 2 ≤ m) {a b : Fin m} (hab : σ a < σ b) :
    WindowPosetLess σ (twoWindowStarts m)
      (twoWindowRightPosition hm a) (twoWindowRightPosition hm b) := by
  apply secondWindow_single_to_poset σ
  exact ⟨a, b, by simp [twoWindowRightPosition],
    by simp [twoWindowRightPosition], hab⟩

theorem twoWindow_left_to_right_exit
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    {p q : Fin (twoWindowLength m)}
    (hp : p.val < m - 1) (hq : m - 1 < q.val)
    (hpath : WindowPosetLess σ (twoWindowStarts m) p q) :
    WindowPosetLess σ (twoWindowStarts m) p (twoWindowSharedPosition hm) ∧
      SingleWindowLess σ (m - 1) (twoWindowSharedPosition hm) q := by
  let R := WindowChainLess (n := twoWindowLength m) σ ({0} : Finset ℕ)
  let N := SingleWindowLess (n := twoWindowLength m) σ (m - 1)
  let Old : Fin (twoWindowLength m) → Prop := fun x => x.val < m
  have hset := twoWindowStarts_eq_insert_right m
  have hUnion : Relation.TransGen (fun a b => R a b ∨ N a b) p q := by
    apply transGen_map_edges _ hpath
    intro a b hab
    apply (windowChainLess_insert_iff σ ({0} : Finset ℕ)
      (m - 1) a b).mp
    simpa [hset] using hab
  have hRold : ∀ {a b}, R a b → Old a ∧ Old b := by
    intro a b hab
    rcases hab with ⟨i, hi, u, v, hau, hbv, huv⟩
    have hi0 : i = 0 := by simpa using hi
    subst i
    constructor <;> omega
  have hreplace : ∀ {a b}, Old a → Old b → N a b →
      Relation.TransGen R a b := by
    intro a b ha hb hab
    rcases hab with ⟨u, v, hau, hbv, huv⟩
    have hu0 : u.val = 0 := by omega
    have hv0 : v.val = 0 := by omega
    have huvEq : u = v := Fin.ext (hu0.trans hv0.symm)
    subst v
    exact (lt_irrefl _ huv).elim
  have hqOld : ¬ Old q := by
    intro hq'
    omega
  rcases (transGen_adjoin_from_old R N Old hRold
      (singleWindowLess_transitive σ (m - 1)) hreplace hUnion
      (by simp [Old]; omega)).2 hqOld with ⟨s, hsOld, hps, hsq⟩
  rcases hsq with ⟨u, v, hsu, hqv, huv⟩
  have hu0 : u.val = 0 := by
    change s.val < m at hsOld
    omega
  have hsval : s.val = m - 1 := by omega
  have hs : s = twoWindowSharedPosition hm := by
    apply Fin.ext
    simpa [twoWindowSharedPosition] using hsval
  subst s
  have hpne : p ≠ twoWindowSharedPosition hm := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [twoWindowSharedPosition] at hval
    omega
  have hpSharedR : Relation.TransGen R p (twoWindowSharedPosition hm) := by
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hps
    rcases hps with heq | htrans
    · exact (hpne heq.symm).elim
    · exact htrans
  have hpShared : WindowPosetLess σ (twoWindowStarts m) p
      (twoWindowSharedPosition hm) := by
    apply transGen_map_edges _ hpSharedR
    intro a b hab
    rcases hab with ⟨i, hi, x, y, hax, hby, hxy⟩
    have hi0 : i = 0 := by simpa using hi
    subst i
    exact ⟨0, by simp [twoWindowStarts], x, y, hax, hby, hxy⟩
  exact ⟨hpShared, ⟨u, v, hsu, hqv, huv⟩⟩

theorem twoWindow_right_to_left_exit
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    {p q : Fin (twoWindowLength m)}
    (hp : m - 1 < p.val) (hq : q.val < m - 1)
    (hpath : WindowPosetLess σ (twoWindowStarts m) p q) :
    WindowPosetLess σ (twoWindowStarts m) p (twoWindowSharedPosition hm) ∧
      SingleWindowLess σ 0 (twoWindowSharedPosition hm) q := by
  let R := WindowChainLess (n := twoWindowLength m) σ ({m - 1} : Finset ℕ)
  let N := SingleWindowLess (n := twoWindowLength m) σ 0
  let Old : Fin (twoWindowLength m) → Prop := fun x => m - 1 ≤ x.val
  have hUnion : Relation.TransGen (fun a b => R a b ∨ N a b) p q := by
    apply transGen_map_edges _ hpath
    intro a b hab
    apply (windowChainLess_insert_iff σ ({m - 1} : Finset ℕ) 0 a b).mp
    simpa [twoWindowStarts] using hab
  have hRold : ∀ {a b}, R a b → Old a ∧ Old b := by
    intro a b hab
    rcases hab with ⟨i, hi, u, v, hau, hbv, huv⟩
    have hi0 : i = m - 1 := by simpa using hi
    subst i
    constructor <;> omega
  have hreplace : ∀ {a b}, Old a → Old b → N a b →
      Relation.TransGen R a b := by
    intro a b ha hb hab
    rcases hab with ⟨u, v, hau, hbv, huv⟩
    have hulast : u.val = m - 1 := by omega
    have hvlast : v.val = m - 1 := by omega
    have huvEq : u = v := Fin.ext (hulast.trans hvlast.symm)
    subst v
    exact (lt_irrefl _ huv).elim
  have hqOld : ¬ Old q := by
    intro hq'
    omega
  rcases (transGen_adjoin_from_old R N Old hRold
      (singleWindowLess_transitive σ 0) hreplace hUnion
      (by simp [Old]; omega)).2 hqOld with ⟨s, hsOld, hps, hsq⟩
  rcases hsq with ⟨u, v, hsu, hqv, huv⟩
  have hulast : u.val = m - 1 := by
    change m - 1 ≤ s.val at hsOld
    omega
  have hsval : s.val = m - 1 := by omega
  have hs : s = twoWindowSharedPosition hm := by
    apply Fin.ext
    simpa [twoWindowSharedPosition] using hsval
  subst s
  have hpne : p ≠ twoWindowSharedPosition hm := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [twoWindowSharedPosition] at hval
    omega
  have hpSharedR : Relation.TransGen R p (twoWindowSharedPosition hm) := by
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hps
    rcases hps with heq | htrans
    · exact (hpne heq.symm).elim
    · exact htrans
  have hpShared : WindowPosetLess σ (twoWindowStarts m) p
      (twoWindowSharedPosition hm) := by
    apply transGen_map_edges _ hpSharedR
    intro a b hab
    rcases hab with ⟨i, hi, x, y, hax, hby, hxy⟩
    have hilast : i = m - 1 := by simpa using hi
    subst i
    exact ⟨m - 1, by simp [twoWindowStarts], x, y, hax, hby, hxy⟩
  exact ⟨hpShared, ⟨u, v, hsu, hqv, huv⟩⟩

theorem twoWindow_incomparable_of_both_below_shared
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    {a b : Fin m}
    (ha : σ a < σ (patternLast hm))
    (hb : σ b < σ (patternFirst hm)) :
    let p := twoWindowLeftPosition hm a
    let q := twoWindowRightPosition hm b
    ¬ WindowPosetLess σ (twoWindowStarts m) p q ∧
      ¬ WindowPosetLess σ (twoWindowStarts m) q p := by
  dsimp
  have haVal : a.val < m - 1 := by
    have hane : a ≠ patternLast hm := ne_of_apply_ne σ (ne_of_lt ha)
    have hale : a.val ≤ m - 1 := by omega
    have haneq : a.val ≠ m - 1 := by
      intro hval
      exact hane (Fin.ext hval)
    omega
  have hbVal : 0 < b.val := by
    have hbne : b ≠ patternFirst hm := ne_of_apply_ne σ (ne_of_lt hb)
    have hbneq : b.val ≠ 0 := by
      intro hval
      exact hbne (Fin.ext hval)
    omega
  have hpShared := firstWindow_pattern_comparison σ hm ha
  have hqShared := secondWindow_pattern_comparison σ hm hb
  constructor
  · intro hpq
    have hexit := (twoWindow_left_to_right_exit σ hm
      (by simp [twoWindowLeftPosition]; exact haVal)
      (by simp [twoWindowRightPosition]; omega) hpq).2
    have hSharedQ := secondWindow_single_to_poset σ hexit
    have hcycle := Relation.TransGen.trans hqShared hSharedQ
    exact twoWindow_windowPosetLess_irrefl σ hm _ hcycle
  · intro hqp
    have hexit := (twoWindow_right_to_left_exit σ hm
      (by simp [twoWindowRightPosition]; omega)
      (by simp [twoWindowLeftPosition]; exact haVal) hqp).2
    have hSharedP := firstWindow_single_to_poset σ hexit
    have hcycle := Relation.TransGen.trans hpShared hSharedP
    exact twoWindow_windowPosetLess_irrefl σ hm _ hcycle

theorem twoWindow_incomparable_of_both_above_shared
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    {a b : Fin m}
    (ha : σ (patternLast hm) < σ a)
    (hb : σ (patternFirst hm) < σ b) :
    let p := twoWindowLeftPosition hm a
    let q := twoWindowRightPosition hm b
    ¬ WindowPosetLess σ (twoWindowStarts m) p q ∧
      ¬ WindowPosetLess σ (twoWindowStarts m) q p := by
  dsimp
  have haVal : a.val < m - 1 := by
    have hane : a ≠ patternLast hm := ne_of_apply_ne σ (ne_of_gt ha)
    have hale : a.val ≤ m - 1 := by omega
    have haneq : a.val ≠ m - 1 := by
      intro hval
      exact hane (Fin.ext hval)
    omega
  have hbVal : 0 < b.val := by
    have hbne : b ≠ patternFirst hm := ne_of_apply_ne σ (ne_of_gt hb)
    have hbneq : b.val ≠ 0 := by
      intro hval
      exact hbne (Fin.ext hval)
    omega
  have hSharedP := firstWindow_pattern_comparison σ hm ha
  have hSharedQ := secondWindow_pattern_comparison σ hm hb
  constructor
  · intro hpq
    have hentry := (twoWindow_left_to_right_exit σ hm
      (by simp [twoWindowLeftPosition]; exact haVal)
      (by simp [twoWindowRightPosition]; omega) hpq).1
    have hcycle := Relation.TransGen.trans hSharedP hentry
    exact twoWindow_windowPosetLess_irrefl σ hm _ hcycle
  · intro hqp
    have hentry := (twoWindow_right_to_left_exit σ hm
      (by simp [twoWindowRightPosition]; omega)
      (by simp [twoWindowLeftPosition]; exact haVal) hqp).1
    have hcycle := Relation.TransGen.trans hSharedQ hentry
    exact twoWindow_windowPosetLess_irrefl σ hm _ hcycle

end

/-! ## The endpoint obstruction -/

section

theorem patternFirst_lt_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin m}
    (hx : x ≠ patternFirst hm) : patternFirst hm < x := by
  apply Fin.mk_lt_mk.mpr
  have hxval : x.val ≠ 0 := by
    intro hzero
    exact hx (Fin.ext (by simpa [patternFirst] using hzero))
  omega

theorem lt_patternLast_of_ne {m : ℕ} (hm : 2 ≤ m) {x : Fin m}
    (hx : x ≠ patternLast hm) : x < patternLast hm := by
  apply Fin.mk_lt_mk.mpr
  have hxle : x.val ≤ m - 1 := by omega
  have hxval : x.val ≠ m - 1 := by
    intro hlast
    exact hx (Fin.ext (by simpa [patternLast] using hlast))
  omega

theorem twoWindow_chain_endpoint_min
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hchain : WindowPosetIsChain (n := twoWindowLength m)
      σ (twoWindowStarts m)) :
    σ (patternFirst hm) = patternFirst hm ∨
      σ (patternLast hm) = patternFirst hm := by
  by_cases hfirst : σ (patternFirst hm) = patternFirst hm
  · exact Or.inl hfirst
  by_cases hlast : σ (patternLast hm) = patternFirst hm
  · exact Or.inr hlast
  exfalso
  let a : Fin m := σ.symm (patternFirst hm)
  have haValue : σ a = patternFirst hm := σ.apply_symm_apply _
  have ha : σ a < σ (patternLast hm) := by
    rw [haValue]
    exact patternFirst_lt_of_ne hm hlast
  have hb : σ a < σ (patternFirst hm) := by
    rw [haValue]
    exact patternFirst_lt_of_ne hm hfirst
  have hinc := twoWindow_incomparable_of_both_below_shared σ hm ha hb
  let p := twoWindowLeftPosition hm a
  let q := twoWindowRightPosition hm a
  have haneLast : a ≠ patternLast hm := ne_of_apply_ne σ (ne_of_lt ha)
  have haneFirst : a ≠ patternFirst hm := ne_of_apply_ne σ (ne_of_lt hb)
  have haLt : a.val < m - 1 := by
    have hale : a.val ≤ m - 1 := by omega
    have haneq : a.val ≠ m - 1 := by
      intro hval
      exact haneLast (Fin.ext hval)
    omega
  have haPos : 0 < a.val := by
    have haneq : a.val ≠ 0 := by
      intro hval
      exact haneFirst (Fin.ext hval)
    omega
  have hpq : p ≠ q := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [p, q, twoWindowLeftPosition, twoWindowRightPosition] at hval
    omega
  rcases hchain p q hpq with hpqlt | hqplt
  · exact hinc.1 hpqlt
  · exact hinc.2 hqplt

theorem twoWindow_chain_endpoint_max
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hchain : WindowPosetIsChain (n := twoWindowLength m)
      σ (twoWindowStarts m)) :
    σ (patternFirst hm) = patternLast hm ∨
      σ (patternLast hm) = patternLast hm := by
  by_cases hfirst : σ (patternFirst hm) = patternLast hm
  · exact Or.inl hfirst
  by_cases hlast : σ (patternLast hm) = patternLast hm
  · exact Or.inr hlast
  exfalso
  let a : Fin m := σ.symm (patternLast hm)
  have haValue : σ a = patternLast hm := σ.apply_symm_apply _
  have ha : σ (patternLast hm) < σ a := by
    rw [haValue]
    exact lt_patternLast_of_ne hm hlast
  have hb : σ (patternFirst hm) < σ a := by
    rw [haValue]
    exact lt_patternLast_of_ne hm hfirst
  have hinc := twoWindow_incomparable_of_both_above_shared σ hm ha hb
  let p := twoWindowLeftPosition hm a
  let q := twoWindowRightPosition hm a
  have haneLast : a ≠ patternLast hm := ne_of_apply_ne σ (ne_of_gt ha)
  have haneFirst : a ≠ patternFirst hm := ne_of_apply_ne σ (ne_of_gt hb)
  have haLt : a.val < m - 1 := by
    have hale : a.val ≤ m - 1 := by omega
    have haneq : a.val ≠ m - 1 := by
      intro hval
      exact haneLast (Fin.ext hval)
    omega
  have haPos : 0 < a.val := by
    have haneq : a.val ≠ 0 := by
      intro hval
      exact haneFirst (Fin.ext hval)
    omega
  have hpq : p ≠ q := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [p, q, twoWindowLeftPosition, twoWindowRightPosition] at hval
    omega
  rcases hchain p q hpq with hpqlt | hqplt
  · exact hinc.1 hpqlt
  · exact hinc.2 hqplt

/-- Lemma `lem:endpoints`, in the paper's literal endpoint order with Lean's
zero-based values. -/
theorem extreme_endpoints_of_singleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) :
    ({σ (patternFirst hm), σ (patternLast hm)} : Finset (Fin m)) =
      {patternFirst hm, patternLast hm} := by
  have hchain := twoWindow_windowPosetIsChain_of_singleRepeatTest σ hm htest
  rcases twoWindow_chain_endpoint_min σ hm hchain with hfirstMin | hlastMin
  · rcases twoWindow_chain_endpoint_max σ hm hchain with hfirstMax | hlastMax
    · have hcontra : patternFirst hm = patternLast hm :=
        hfirstMin.symm.trans hfirstMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega
    · simp [hfirstMin, hlastMax]
  · rcases twoWindow_chain_endpoint_max σ hm hchain with hfirstMax | hlastMax
    · simp [hfirstMax, hlastMin, Finset.pair_comm]
    · have hcontra : patternFirst hm = patternLast hm :=
        hlastMin.symm.trans hlastMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega

end

/-! ### Cluster Unique Minimum -/

section

theorem windowStart_lt_laterPosition_of_first_min
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    (S : Finset ℕ) {i p : ℕ}
    (hiS : i ∈ S) (hiN : i < N) (hpN : p < N)
    (hip : i < p) (hpWindow : p < i + m) :
    WindowPosetLess σ S (⟨i, hiN⟩ : Fin N) ⟨p, hpN⟩ := by
  let b : Fin m := ⟨p - i, by omega⟩
  have hbne : b ≠ patternFirst hm := by
    intro hb
    have hval := congrArg Fin.val hb
    simp [b, patternFirst] at hval
    omega
  have hσne : σ b ≠ patternFirst hm := by
    intro hσ
    have : σ b = σ (patternFirst hm) := hσ.trans hfirst.symm
    exact hbne (σ.injective this)
  have hlt : σ (patternFirst hm) < σ b := by
    rw [hfirst]
    exact patternFirst_lt_of_ne hm hσne
  exact Relation.TransGen.single
    ⟨i, hiS, patternFirst hm, b,
      by simp [patternFirst], by simp [b]; omega, hlt⟩

theorem cluster_selectedStart_above_first
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    {S : Finset ℕ} (hS : ClusterStarts m N S)
    (j : ℕ) (hjS : j ∈ S) (hj0 : j ≠ 0) :
    WindowPosetLess σ S
      (⟨0, by have := hS.1; omega⟩ : Fin N)
      ⟨j, by have := hS.2.2.2.1 j hjS; omega⟩ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      have h0j : 0 < j := Nat.pos_of_ne_zero hj0
      let T := S.filter fun i => i < j
      have hT : T.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ?_⟩
        exact ⟨hS.2.1, h0j⟩
      let i := T.max' hT
      have hiT : i ∈ T := T.max'_mem hT
      have hiS : i ∈ S := (Finset.mem_filter.mp hiT).1
      have hij : i < j := (Finset.mem_filter.mp hiT).2
      have hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
        intro k hk ⟨hik, hkj⟩
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, hkj⟩
        have hki : k ≤ i := T.le_max' k hkT
        omega
      have hover : j < i + m :=
        hS.2.2.2.2 i hiS j hjS hij hadj
      have hiN : i < N := by
        have := hS.2.2.2.1 i hiS
        omega
      have hjN : j < N := by
        have := hS.2.2.2.1 j hjS
        omega
      have hijPos : WindowPosetLess σ S
          (⟨i, hiN⟩ : Fin N) ⟨j, hjN⟩ :=
        windowStart_lt_laterPosition_of_first_min σ hm hfirst S
          hiS hiN hjN hij hover
      by_cases hi0 : i = 0
      · have hfin : (⟨i, hiN⟩ : Fin N) =
            (⟨0, by have := hS.1; omega⟩ : Fin N) := Fin.ext hi0
        simpa [hfin] using hijPos
      · have hzeroI := ih i hij hiS hi0
        exact Relation.TransGen.trans hzeroI hijPos

theorem cluster_firstPosition_uniqueMinimum
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    {S : Finset ℕ} (hS : ClusterStarts m N S) :
    WindowPosetHasUniqueMinimum (n := N) σ S := by
  let z : Fin N := ⟨0, by have := hS.1; omega⟩
  refine ⟨z, ?_⟩
  intro p hpz
  have hpPos : 0 < p.val := by
    have hpne : p.val ≠ 0 := by
      intro hp0
      apply hpz
      apply Fin.ext
      simpa [z] using hp0
    omega
  rcases clusterStarts_covers_positions hS p.val p.isLt with
    ⟨i, hiS, hip, hpWindow⟩
  have hiN : i < N := by omega
  by_cases hi0 : i = 0
  · subst i
    have hzp := windowStart_lt_laterPosition_of_first_min σ hm hfirst S
      hiS (by simpa [z] using z.isLt) p.isLt hpPos hpWindow
    simpa [z] using hzp
  · have hzeroI := cluster_selectedStart_above_first σ hm hfirst hS i hiS hi0
    by_cases hipEq : i = p.val
    · have hipFin : (⟨i, hiN⟩ : Fin N) = p := Fin.ext hipEq
      simpa [z, hipFin] using hzeroI
    · have hipLt : i < p.val := by omega
      have hiP := windowStart_lt_laterPosition_of_first_min σ hm hfirst S
        hiS hiN p.isLt hipLt hpWindow
      have htrans := Relation.TransGen.trans hzeroI hiP
      simpa [z] using! htrans

end

/-! ### Oriented Cluster Chain -/

section

theorem strictWindowLabelContentCount_singleRepeat_zero_eq_zero_of_uniqueMinimum
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (hn : 2 ≤ n)
    (hmin : WindowPosetHasUniqueMinimum (n := n) σ S) :
    strictWindowLabelContentCount σ S n (n - 1)
      (singleRepeatContent (⟨0, by omega⟩ : Fin (n - 1))) = 0 := by
  classical
  rcases hmin with ⟨z, hz⟩
  unfold strictWindowLabelContentCount
  rw [Finset.card_eq_zero]
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, strictWindowLabelWords,
      Finset.mem_univ, true_and] at hw
    let zero : Fin (n - 1) := ⟨0, by omega⟩
    have htwo : content w zero = 2 := by
      simpa [zero] using hw.2 zero
    have hsub : (Finset.univ.filter fun p : Fin n => w p = zero) ⊆ {z} := by
      intro p hp
      have hpzero : w p = zero := (Finset.mem_filter.mp hp).2
      by_contra hpz
      have hpne : p ≠ z := by simpa using hpz
      have hzp := hw.1 z p (hz p hpne)
      rw [hpzero] at hzp
      change (w z).val < 0 at hzp
      omega
    have hcard := Finset.card_le_card hsub
    have hfiber : (Finset.univ.filter fun p : Fin n => w p = zero).card = 2 := by
      simpa [content] using htwo
    rw [hfiber, Finset.card_singleton] at hcard
    omega
  · intro hw
    simp at hw

theorem clusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
    {m N r : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hN : 2 ≤ N)
    (hfirst : σ (patternFirst hm) = patternFirst hm) :
    clusterCoefficient σ N (N - 1)
      (singleRepeatContent (⟨0, by omega⟩ : Fin (N - 1))) r = 0 := by
  classical
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  change clusterCoefficient σ N (N - 1)
    (singleRepeatContent zero) r = 0
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount]
  apply Finset.sum_eq_zero
  intro S hS
  have hstarts := (mem_clusterStartSets_iff S).mp hS
  exact strictWindowLabelContentCount_singleRepeat_zero_eq_zero_of_uniqueMinimum
    σ S hN (cluster_firstPosition_uniqueMinimum σ hm hfirst hstarts.1)

theorem clusterCoefficient_pos_of_nonchain_startSet
    {m N r : ℕ} (σ : Pattern m) {S : Finset ℕ}
    (hstarts : ClusterStarts m N S) (hcard : S.card = r)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p)
    (hmin : WindowPosetHasUniqueMinimum (n := N) σ S)
    (hnot : ¬ WindowPosetIsChain (n := N) σ S) :
    ∃ c : Fin (N - 1), c.val ≠ 0 ∧
      0 < clusterCoefficient σ N (N - 1) (singleRepeatContent c) r := by
  classical
  rcases strictWindowLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
      σ S hirr hmin hnot with ⟨c, hc0, hcpos⟩
  refine ⟨c, hc0, ?_⟩
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount]
  have hmem : S ∈ clusterStartSets m N r :=
    (mem_clusterStartSets_iff S).mpr ⟨hstarts, hcard⟩
  have hle := Finset.single_le_sum
    (f := fun T => strictWindowLabelContentCount σ T N (N - 1)
      (singleRepeatContent c))
    (fun T hT => Nat.zero_le _) hmem
  exact lt_of_lt_of_le hcpos hle

theorem cluster_windowPosetIsChain_of_singleRepeatTest_oriented
    {m N r : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ)
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (hcard : S.card = r)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  by_contra hnot
  have hmin := cluster_firstPosition_uniqueMinimum σ hm hfirst hstarts
  rcases clusterCoefficient_pos_of_nonchain_startSet σ hstarts hcard
      hirr hmin hnot with ⟨c, hc0, hcpos⟩
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  let π : Equiv.Perm (Fin (N - 1)) := Equiv.swap c zero
  have hsymm := singleRepeatTest_clusterCoefficient_permute_of_surviving
    (n := N) htest (by omega) (singleRepeatContent c) π
    (singleRepeatContent_quotientSurviving c) r
  have hperm : permuteContent π (singleRepeatContent c) =
      singleRepeatContent zero :=
    permuteContent_swap_singleRepeatContent c zero
  rw [hperm] at hsymm
  have hzero :=
    clusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
      (N := N) (r := r) σ hm (by omega) hfirst
  change clusterCoefficient σ N (N - 1)
      (singleRepeatContent zero) r = 0 at hzero
  rw [hzero] at hsymm
  omega

end

/-! ### Complement -/

section

def complementPattern {m : ℕ} (σ : Pattern m) : Pattern m :=
  σ.trans Fin.revPerm

def complementWord {n d : ℕ} (w : Word n d) : Word n d :=
  fun p => (w p).rev

@[simp] theorem complementWord_apply {n d : ℕ} (w : Word n d)
    (p : Fin n) : complementWord w p = (w p).rev := rfl

@[simp] theorem complementWord_complementWord {n d : ℕ} (w : Word n d) :
    complementWord (complementWord w) = w := by
  funext p
  simp [complementWord]

@[simp] theorem complementPattern_apply {m : ℕ} (σ : Pattern m)
    (a : Fin m) : complementPattern σ a = (σ a).rev := rfl

@[simp] theorem complementPattern_complementPattern {m : ℕ}
    (σ : Pattern m) : complementPattern (complementPattern σ) = σ := by
  ext a
  simp [complementPattern]

theorem occurrenceAt_complement_iff {m n d i : ℕ}
    (σ : Pattern m) (w : Word n d) :
    OccurrenceAt (complementPattern σ) (complementWord w) i ↔
      OccurrenceAt σ w i := by
  constructor
  · rintro ⟨hbound, hcmp⟩
    refine ⟨hbound, ?_⟩
    intro a b
    simpa [complementPattern, complementWord] using hcmp b a
  · rintro ⟨hbound, hcmp⟩
    refine ⟨hbound, ?_⟩
    intro a b
    simpa [complementPattern, complementWord] using hcmp b a

theorem occurrenceStarts_complement {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) :
    occurrenceStarts (complementPattern σ) (complementWord w) =
      occurrenceStarts σ w := by
  classical
  ext i
  simp only [mem_occurrenceStarts_iff]
  exact occurrenceAt_complement_iff σ w

theorem occurrenceCount_complement {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) :
    occurrenceCount (complementPattern σ) (complementWord w) =
      occurrenceCount σ w := by
  simp [occurrenceCount, occurrenceStarts_complement]

theorem content_complementWord {n d : ℕ} (w : Word n d) (j : Fin d) :
    content (complementWord w) j = content w j.rev := by
  classical
  unfold content
  congr 1
  ext p
  simp [complementWord, Fin.rev_eq_iff]

theorem content_complementWord_rev {n d : ℕ} (w : Word n d) (j : Fin d) :
    content (complementWord w) j.rev = content w j := by
  simpa using content_complementWord w j.rev

/-- Complementing values is an actual involutive bijection between the exact
content-and-occurrence fibers.  No word, occurrence start, or multiplicity is
discarded. -/
theorem occurrenceContentCount_complement {m n d s : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    occurrenceContentCount (complementPattern σ) n d k s =
      occurrenceContentCount σ n d (fun j => k j.rev) s := by
  classical
  unfold occurrenceContentCount
  apply Finset.card_bij (fun w _ => complementWord w)
  · intro w hw
    have hwContent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hwCount : occurrenceCount (complementPattern σ) w = s :=
      (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      rw [content_complementWord, hwContent]
    · calc
        occurrenceCount σ (complementWord w) =
            occurrenceCount (complementPattern σ) w := by
          simpa using occurrenceCount_complement (complementPattern σ) w
        _ = s := hwCount
  · intro w hw v hv heq
    calc
      w = complementWord (complementWord w) :=
        (complementWord_complementWord w).symm
      _ = complementWord (complementWord v) := by rw [heq]
      _ = v := complementWord_complementWord v
  · intro v hv
    have hvContent : ∀ j, content v j = k j.rev :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvCount : occurrenceCount σ v = s :=
      (Finset.mem_filter.mp hv).2
    refine ⟨complementWord v, ?_, complementWord_complementWord v⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      rw [content_complementWord]
      simpa using hvContent j.rev
    · exact (occurrenceCount_complement σ v).trans hvCount

theorem singleRepeatContent_rev {d : ℕ} (a j : Fin d) :
    singleRepeatContent a j.rev = singleRepeatContent a.rev j := by
  simp [singleRepeatContent, Fin.rev_eq_iff]

/-- Manuscript line 163: the literal single-repeat test is invariant under
complementing every pattern value. -/
theorem satisfiesSingleRepeatTest_complement {m : ℕ} {σ : Pattern m}
    (htest : SatisfiesSingleRepeatTest σ) :
    SatisfiesSingleRepeatTest (complementPattern σ) := by
  intro d n s hd a b
  rw [occurrenceContentCount_complement,
    occurrenceContentCount_complement]
  simpa only [singleRepeatContent_rev] using
    htest d n s hd a.rev b.rev

end

/-! ### Cluster Chain -/

section

theorem windowChainLess_complement_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (p q : Fin n) :
    WindowChainLess (complementPattern σ) S p q ↔
      WindowChainLess σ S q p := by
  constructor
  · rintro ⟨i, hi, a, b, hpa, hqb, hab⟩
    refine ⟨i, hi, b, a, hqb, hpa, ?_⟩
    simpa [complementPattern] using hab
  · rintro ⟨i, hi, a, b, hqa, hpb, hab⟩
    refine ⟨i, hi, b, a, hpb, hqa, ?_⟩
    simpa [complementPattern] using hab

theorem windowPosetLess_complement_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) (p q : Fin n) :
    WindowPosetLess (complementPattern σ) S p q ↔
      WindowPosetLess σ S q p := by
  constructor
  · intro hpq
    exact transGen_map_edges (fun a b hab =>
      (windowChainLess_complement_iff σ S b a).mp hab) hpq.swap
  · intro hqp
    exact transGen_map_edges (fun a b hab =>
      (windowChainLess_complement_iff σ S a b).mpr hab) hqp.swap

theorem windowPosetIsChain_complement_iff
    {m n : ℕ} (σ : Pattern m) (S : Finset ℕ) :
    WindowPosetIsChain (n := n) (complementPattern σ) S ↔
      WindowPosetIsChain (n := n) σ S := by
  constructor
  · intro hchain p q hpq
    rcases hchain p q hpq with hpq' | hqp'
    · exact Or.inr ((windowPosetLess_complement_iff σ S p q).mp hpq')
    · exact Or.inl ((windowPosetLess_complement_iff σ S q p).mp hqp')
  · intro hchain p q hpq
    rcases hchain p q hpq with hpq' | hqp'
    · exact Or.inr ((windowPosetLess_complement_iff σ S q p).mpr hpq')
    · exact Or.inl ((windowPosetLess_complement_iff σ S p q).mpr hqp')

/-- The endpoint-set conclusion has exactly the two orientations; injectivity
of the literal pattern excludes collapsing both endpoints to one value. -/
theorem endpoint_orientation_of_singleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) :
    (σ (patternFirst hm) = patternFirst hm ∧
        σ (patternLast hm) = patternLast hm) ∨
      (σ (patternFirst hm) = patternLast hm ∧
        σ (patternLast hm) = patternFirst hm) := by
  have hend := extreme_endpoints_of_singleRepeatTest σ hm htest
  have hfirstMem : σ (patternFirst hm) ∈
      ({patternFirst hm, patternLast hm} : Finset (Fin m)) := by
    rw [← hend]
    simp
  have hlastMem : σ (patternLast hm) ∈
      ({patternFirst hm, patternLast hm} : Finset (Fin m)) := by
    rw [← hend]
    simp
  have hfirst : σ (patternFirst hm) = patternFirst hm ∨
      σ (patternFirst hm) = patternLast hm := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hfirstMem
  have hlast : σ (patternLast hm) = patternFirst hm ∨
      σ (patternLast hm) = patternLast hm := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hlastMem
  have hne : patternFirst hm ≠ patternLast hm := by
    intro h
    have hval := congrArg Fin.val h
    simp [patternFirst, patternLast] at hval
    omega
  rcases hfirst with hfirstMin | hfirstMax
  · rcases hlast with hlastMin | hlastMax
    · exfalso
      exact hne (σ.injective (hfirstMin.trans hlastMin.symm))
    · exact Or.inl ⟨hfirstMin, hlastMax⟩
  · rcases hlast with hlastMin | hlastMax
    · exact Or.inr ⟨hfirstMax, hlastMin⟩
    · exfalso
      exact hne (σ.injective (hfirstMax.trans hlastMax.symm))

theorem complementPattern_first_eq_first_of_reversed_endpoints
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hfirst : σ (patternFirst hm) = patternLast hm) :
    complementPattern σ (patternFirst hm) = patternFirst hm := by
  rw [complementPattern_apply, hfirst]
  apply Fin.ext
  simp [patternFirst, patternLast]
  omega

/-- Manuscript lines 163--173 with no orientation premise.  The selected start
set is the original arbitrary cluster and `r` is its actual cardinality. -/
theorem cluster_windowPosetIsChain_of_singleRepeatTest
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  rcases endpoint_orientation_of_singleRepeatTest σ hm htest with
      horiented | hreversed
  · exact cluster_windowPosetIsChain_of_singleRepeatTest_oriented
      σ hm htest horiented.1 hstarts rfl hirr
  · have htestComplement :
        SatisfiesSingleRepeatTest (complementPattern σ) :=
      satisfiesSingleRepeatTest_complement htest
    have hfirstComplement :
        complementPattern σ (patternFirst hm) = patternFirst hm :=
      complementPattern_first_eq_first_of_reversed_endpoints
        σ hm hreversed.1
    have hirrComplement : ∀ p : Fin N,
        ¬ WindowPosetLess (complementPattern σ) S p p := by
      intro p hp
      exact hirr p ((windowPosetLess_complement_iff σ S p p).mp hp)
    have hchainComplement :=
      cluster_windowPosetIsChain_of_singleRepeatTest_oriented
        (complementPattern σ) hm htestComplement hfirstComplement
        hstarts rfl hirrComplement
    exact (windowPosetIsChain_complement_iff σ S).mp hchainComplement

/-- Literal finite formulation of the manuscript's chain-pattern condition:
every compatible connected selected-window system is a total order on all of
its physical positions.  Compatibility is represented by acyclicity of the
actual transitive window relation. -/
def IsChainPattern {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ {N : ℕ} {S : Finset ℕ}, ClusterStarts m N S →
    (∀ p : Fin N, ¬ WindowPosetLess σ S p p) →
      WindowPosetIsChain (n := N) σ S

/-- The complete manuscript implication (ii) -> (iii), after the literal
complement/orientation reduction and coefficient contradiction. -/
theorem isChainPattern_of_singleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) :
    IsChainPattern σ := by
  intro N S hstarts hirr
  exact cluster_windowPosetIsChain_of_singleRepeatTest
    σ hm htest hstarts hirr

end

/-! ### Chain Components -/

section

theorem IsChainPattern.localFactor_windowPosetIsChain
    {m d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (F : LocalFactor d σ)
    (hstarts : ClusterStarts m F.length F.selected) :
    WindowPosetIsChain (n := F.length) σ F.selected := by
  exact hchain hstarts (localFactor_windowPosetLess_irrefl F)

theorem IsChainPattern.componentLocalFactor_windowPosetIsChain
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (M : MarkedWord m n d) (hpattern : M.pattern = σ)
    (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected}) :
    WindowPosetIsChain (n :=
      (localFactorOfMarkedFactor M (.component C)).length)
      σ (localFactorOfMarkedFactor M (.component C)).selected := by
  subst hpattern
  exact hchain.localFactor_windowPosetIsChain
    (localFactorOfMarkedFactor M (.component C))
    (localFactorOfMarkedFactor_component_clusterStarts M C)

/-- The literal covered component contributes exactly `e_ell`: this is the
coefficientwise form of the covered-interval factor in manuscript
equation (eq:product), before multiplying distinct factors. -/
theorem IsChainPattern.component_strictWindowLabelContentCount_eq_elementary
    {m n d e : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (M : MarkedWord m n d) (hpattern : M.pattern = σ)
    (C : {C : Finset ℕ // C ∈ selectedComponents m M.selected})
    (k : Fin e → ℕ) :
    strictWindowLabelContentCount σ
        (localFactorOfMarkedFactor M (.component C)).selected
        (localFactorOfMarkedFactor M (.component C)).length e k =
      elementaryContentCoefficient
        (localFactorOfMarkedFactor M (.component C)).length k := by
  subst hpattern
  let F := localFactorOfMarkedFactor M (.component C)
  exact strictWindowLabelContentCount_eq_elementary
    M.pattern F.selected
    (localFactor_windowPosetLess_irrefl F)
    (hchain.localFactor_windowPosetIsChain F
      (localFactorOfMarkedFactor_component_clusterStarts M C)) k

/-- Every canonical factor of an actual marked host is a chain: singleton
pieces have one physical position, while component pieces consume the literal
chain-pattern hypothesis. -/
theorem IsChainPattern.markedFactor_windowPosetIsChain
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (M : MarkedWord m n d) (hpattern : M.pattern = σ)
    (F : MarkedFactor M) :
    WindowPosetIsChain (n := (localFactorOfMarkedFactor M F).length)
      σ (localFactorOfMarkedFactor M F).selected := by
  subst hpattern
  cases F with
  | singleton p hp =>
      change WindowPosetIsChain (n := 1) M.pattern ∅
      intro a b hab
      exact (hab (Subsingleton.elim a b)).elim
  | component C =>
      exact hchain.localFactor_windowPosetIsChain
        (localFactorOfMarkedFactor M (.component C))
        (localFactorOfMarkedFactor_component_clusterStarts M C)

/-- Uniform factor form of manuscript `eq:product`: every actual canonical
factor, including uncovered singleton positions, contributes exactly the
elementary coefficient of its literal physical length. -/
theorem IsChainPattern.markedFactor_strictWindowLabelContentCount_eq_elementary
    {m n d e : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (M : MarkedWord m n d) (hpattern : M.pattern = σ)
    (F : MarkedFactor M) (k : Fin e → ℕ) :
    strictWindowLabelContentCount σ
        (localFactorOfMarkedFactor M F).selected
        (localFactorOfMarkedFactor M F).length e k =
      elementaryContentCoefficient
        (localFactorOfMarkedFactor M F).length k := by
  subst hpattern
  let L := localFactorOfMarkedFactor M F
  exact strictWindowLabelContentCount_eq_elementary
    M.pattern L.selected
    (localFactor_windowPosetLess_irrefl L)
    (hchain.markedFactor_windowPosetIsChain M rfl F) k

end

/-! ### Elementary Product -/

section

@[simp] theorem permuteContent_symm_apply
    {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    permuteContent π.symm (permuteContent π k) = k := by
  funext j
  simp [permuteContent]

theorem permuteContent_indicator_image
    {d : ℕ} (π : Equiv.Perm (Fin d)) (A : Finset (Fin d)) :
    permuteContent π (fun j => if j ∈ A then 1 else 0) =
      fun j => if j ∈ A.image π then 1 else 0 := by
  funext j
  by_cases hj : π.symm j ∈ A
  · have himage : j ∈ A.image π := by
      apply Finset.mem_image.mpr
      exact ⟨π.symm j, hj, π.apply_symm_apply j⟩
    simp [permuteContent, hj, himage]
  · have himage : j ∉ A.image π := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haj⟩
      apply hj
      have haeq : a = π.symm j := by
        simpa using congrArg π.symm haj
      rw [← haeq]
      exact ha
    simp [permuteContent, hj, himage]

/-- A single elementary coefficient is invariant under every coordinate
permutation, with the support transported by the actual finite-set image. -/
theorem elementaryContentCoefficient_permute
    {d : ℕ} (π : Equiv.Perm (Fin d)) (ell : ℕ)
    (k : Fin d → ℕ) :
    elementaryContentCoefficient ell (permuteContent π k) =
      elementaryContentCoefficient ell k := by
  unfold elementaryContentCoefficient
  have hiff :
      (∃ A : Finset (Fin d), A.card = ell ∧
        permuteContent π k = fun j => if j ∈ A then 1 else 0) ↔
      (∃ A : Finset (Fin d), A.card = ell ∧
        k = fun j => if j ∈ A then 1 else 0) := by
    constructor
    · rintro ⟨A, hcard, hk⟩
      refine ⟨A.image π.symm, ?_, ?_⟩
      · calc
          (A.image π.symm).card = A.card :=
            Finset.card_image_of_injective A π.symm.injective
          _ = ell := hcard
      · calc
          k = permuteContent π.symm (permuteContent π k) :=
            (permuteContent_symm_apply π k).symm
          _ = permuteContent π.symm
              (fun j => if j ∈ A then 1 else 0) := congrArg _ hk
          _ = fun j => if j ∈ A.image π.symm then 1 else 0 :=
            permuteContent_indicator_image π.symm A
    · rintro ⟨A, hcard, hk⟩
      refine ⟨A.image π, ?_, ?_⟩
      · calc
          (A.image π).card = A.card :=
            Finset.card_image_of_injective A π.injective
          _ = ell := hcard
      · calc
          permuteContent π k =
              permuteContent π (fun j => if j ∈ A then 1 else 0) :=
            congrArg _ hk
          _ = fun j => if j ∈ A.image π then 1 else 0 :=
            permuteContent_indicator_image π A
  simp only [hiff]

/-- The exact coefficient of a product of elementary factors with the listed
degrees.  The empty product contributes only at zero content. -/
noncomputable def elementaryProductCoefficient {d : ℕ} :
    List ℕ → (Fin d → ℕ) → ℕ
  | [], k => if ∀ j, k j = 0 then 1 else 0
  | ell :: ells, k =>
      ∑ h : BoundedContent k,
        elementaryContentCoefficient ell h.toContent *
          elementaryProductCoefficient ells
            (BoundedContent.residual k h)

@[simp] theorem elementaryProductCoefficient_nil
    {d : ℕ} (k : Fin d → ℕ) :
    elementaryProductCoefficient [] k =
      if ∀ j, k j = 0 then 1 else 0 := rfl

@[simp] theorem elementaryProductCoefficient_cons
    {d : ℕ} (ell : ℕ) (ells : List ℕ) (k : Fin d → ℕ) :
    elementaryProductCoefficient (ell :: ells) k =
      ∑ h : BoundedContent k,
        elementaryContentCoefficient ell h.toContent *
          elementaryProductCoefficient ells
            (BoundedContent.residual k h) := rfl

/-- Coefficientwise symmetry of the complete elementary product, including
all repeated `e_1` singleton factors and repeated connected-component
lengths. -/
theorem elementaryProductCoefficient_permute
    {d : ℕ} (π : Equiv.Perm (Fin d)) (ells : List ℕ)
    (k : Fin d → ℕ) :
    elementaryProductCoefficient ells (permuteContent π k) =
      elementaryProductCoefficient ells k := by
  induction ells generalizing k with
  | nil =>
      simp [elementaryProductCoefficient, allZero_permuteContent_iff]
  | cons ell ells ih =>
      simp only [elementaryProductCoefficient]
      classical
      symm
      apply Fintype.sum_equiv (boundedContentPermEquiv π k)
      intro h
      dsimp [boundedContentPermEquiv]
      rw [permuteBoundedContent_toContent,
        permuteBoundedContent_residual]
      rw [elementaryContentCoefficient_permute, ih]

/-- The factor degrees in manuscript `eq:product`, in the canonical physical
reading order.  Every uncovered position appears as a separate degree-one
factor and every connected selected component appears with its literal covered
interval length. -/
noncomputable def prescribedFactorLengths
    (n m : ℕ) (S : Finset ℕ) : List ℕ :=
  (orderedGeometryPieces n m S).map orderedGeometryPieceLength

/-- Canonical local-factor extraction from any actual marked host has exactly
the prescribed physical factor degrees.  This preserves repeated component
lengths and repeated singleton factors as separate list occurrences. -/
theorem extractedLocalFactors_lengths_eq_prescribed
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (extractedLocalFactors M hm).map LocalFactor.length =
      prescribedFactorLengths n m M.selected := by
  unfold extractedLocalFactors prescribedFactorLengths
  rw [← orderedMarkedFactors_geometry_map M hm]
  simp only [List.map_map]
  apply List.map_congr_left
  intro F hF
  exact localFactorOfMarkedFactor_length M hm F

/-- The exact prescribed factor degrees partition all physical host
positions. -/
theorem prescribedFactorLengths_sum_eq_host
    {m n d : ℕ} (M : MarkedWord m n d) (hm : 0 < m) :
    (prescribedFactorLengths n m M.selected).sum = n := by
  calc
    (prescribedFactorLengths n m M.selected).sum =
        ((extractedLocalFactors M hm).map LocalFactor.length).sum :=
      congrArg List.sum
        (extractedLocalFactors_lengths_eq_prescribed M hm).symm
    _ = (localFactorSequenceFold (extractedLocalFactors M hm)).1 :=
      (localFactorSequenceFold_length (extractedLocalFactors M hm)).symm
    _ = n := extractedLocalFactors_fold_length_eq_host M hm

/-- Coefficientwise right-hand side of manuscript `eq:product` for the actual
singleton/component geometry of `S`. -/
noncomputable def prescribedElementaryProductCoefficient
    {d : ℕ} (n m : ℕ) (S : Finset ℕ) (k : Fin d → ℕ) : ℕ :=
  elementaryProductCoefficient (prescribedFactorLengths n m S) k

theorem prescribedElementaryProductCoefficient_permute
    {d : ℕ} (π : Equiv.Perm (Fin d))
    (n m : ℕ) (S : Finset ℕ) (k : Fin d → ℕ) :
    prescribedElementaryProductCoefficient n m S
        (permuteContent π k) =
      prescribedElementaryProductCoefficient n m S k := by
  exact elementaryProductCoefficient_permute π
    (prescribedFactorLengths n m S) k

end

/-! ### Factor Relabeling -/

section

/-- A new literal word on the unchanged length and selected-start geometry of
one actual local factor. -/
abbrev FactorRelabeling {m e : ℕ} {σ : Pattern m}
    (F : LocalFactor e σ) (d : ℕ) :=
  {w : Word F.length d // ∀ i ∈ F.selected, OccurrenceAt σ w i}

/-- Relabel every factor in a fixed physical list, without identifying equal
factor shapes or repeated occurrences of the same shape. -/
def FactorSequenceRelabeling {m e : ℕ} {σ : Pattern m} (d : ℕ) :
    List (LocalFactor e σ) → Type
  | [] => PUnit
  | F :: Fs => FactorRelabeling F d × FactorSequenceRelabeling d Fs

noncomputable instance factorRelabelingFintype
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ) :
    Fintype (FactorRelabeling F d) := Fintype.ofFinite _

noncomputable instance factorSequenceRelabelingFintype
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ)) :
    Fintype (FactorSequenceRelabeling d Fs) := by
  induction Fs with
  | nil =>
      simp only [FactorSequenceRelabeling]
      infer_instance
  | cons F Fs ih =>
      simp only [FactorSequenceRelabeling]
      infer_instance

/-- Concatenate the relabeled factor words in the unchanged physical order.
The result length is definitionally the sum of the original factor lengths. -/
def factorSequenceRelabelingWord
    {m e d : ℕ} {σ : Pattern m} :
    (Fs : List (LocalFactor e σ)) → FactorSequenceRelabeling d Fs →
      Word ((Fs.map LocalFactor.length).sum) d
  | [], _ => fun p => Fin.elim0 p
  | _F :: Fs, q =>
      appendWord q.1.1 (factorSequenceRelabelingWord Fs q.2)

/-- The exact global carrier associated with a fixed physical factor list. -/
abbrev FactorSequenceConstraintWord
    {m e : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ)) (d : ℕ) :=
  {w : Word ((Fs.map LocalFactor.length).sum) d //
    ∀ i ∈ localFactorSequenceSelected Fs, OccurrenceAt σ w i}

/-- Restrict a word of the length of `F :: Fs` to its first unchanged factor
interval. -/
def factorSequenceWordHead
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ))
    (w : Word (((F :: Fs).map LocalFactor.length).sum) d) :
    Word F.length d :=
  fun p => w ⟨p.val, by simp; omega⟩

/-- Restrict a word of the length of `F :: Fs` to the suffix occupied by the
unchanged tail factors. -/
def factorSequenceWordTail
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ))
    (w : Word (((F :: Fs).map LocalFactor.length).sum) d) :
    Word ((Fs.map LocalFactor.length).sum) d :=
  fun p => w ⟨F.length + p.val, by simp⟩

theorem append_factorSequenceWordHead_tail
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ))
    (w : Word (((F :: Fs).map LocalFactor.length).sum) d) :
    appendWord (factorSequenceWordHead F Fs w)
        (factorSequenceWordTail F Fs w) = w := by
  funext p
  by_cases hp : p.val < F.length
  · simp [appendWord, factorSequenceWordHead, hp]
    rfl
  · have htail : p.val - F.length <
        (Fs.map LocalFactor.length).sum := by
      have hpLt : p.val < F.length +
          (Fs.map LocalFactor.length).sum := by
        exact p.isLt
      omega
    let q : Fin ((Fs.map LocalFactor.length).sum) :=
      ⟨p.val - F.length, htail⟩
    have hpEq : F.length + q.val = p.val := by
      dsimp [q]
      omega
    rw [show p = ⟨F.length + q.val, by
        have hpLt' := p.isLt
        omega⟩ from Fin.ext hpEq.symm]
    rw [appendWord_right]
    simp [factorSequenceWordTail, q]
    rfl

theorem occurrenceAt_factorSequenceWordHead
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ))
    (w : Word (((F :: Fs).map LocalFactor.length).sum) d)
    (i : ℕ) (hi : i + m ≤ F.length)
    (hocc : OccurrenceAt σ w i) :
    OccurrenceAt σ (factorSequenceWordHead F Fs w) i := by
  have hcmp := hocc.2
  refine ⟨hi, ?_⟩
  intro a b
  simpa [factorSequenceWordHead] using hcmp a b

theorem occurrenceAt_factorSequenceWordTail
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ))
    (w : Word (((F :: Fs).map LocalFactor.length).sum) d)
    (i : ℕ)
    (hocc : OccurrenceAt σ w (F.length + i)) :
    OccurrenceAt σ (factorSequenceWordTail F Fs w) i := by
  have hbound := hocc.1
  have hbound' : F.length + i + m ≤
      F.length + (Fs.map LocalFactor.length).sum := by
    simpa only [List.map_cons, List.sum_cons] using hbound
  refine ⟨by omega, ?_⟩
  intro a b
  have h := hocc.2 a b
  simpa [factorSequenceWordTail, Nat.add_assoc] using h

/-- Split a global constrained word recursively along the unchanged factor
boundaries. -/
noncomputable def factorSequenceRelabelingOfConstraintWord
    {m e d : ℕ} {σ : Pattern m} :
    (Fs : List (LocalFactor e σ)) →
      FactorSequenceConstraintWord Fs d → FactorSequenceRelabeling d Fs
  | [], _ => PUnit.unit
  | F :: Fs, q =>
      let head : FactorRelabeling F d := ⟨factorSequenceWordHead F Fs q.1, by
        intro i hi
        have hiSelected : i ∈ localFactorSequenceSelected (F :: Fs) := by
          simp [localFactorSequenceSelected, hi]
        have hglobal := q.2 i hiSelected
        have hbound := (F.selected_occurs i hi).1
        exact occurrenceAt_factorSequenceWordHead F Fs q.1 i hbound hglobal⟩
      let tail : FactorSequenceConstraintWord Fs d :=
        ⟨factorSequenceWordTail F Fs q.1, by
          intro i hi
          have hiShift : F.length + i ∈
              localFactorSequenceSelected (F :: Fs) := by
            apply Finset.mem_union.mpr
            apply Or.inr
            apply Finset.mem_image.mpr
            exact ⟨i, hi, rfl⟩
          exact occurrenceAt_factorSequenceWordTail F Fs q.1 i
            (q.2 (F.length + i) hiShift)⟩
      (head, factorSequenceRelabelingOfConstraintWord Fs tail)

/-- Every relabeling concatenation satisfies all unchanged selected starts. -/
theorem factorSequenceRelabelingWord_constraints
    {m e d : ℕ} {σ : Pattern m}
    (Fs : List (LocalFactor e σ)) (q : FactorSequenceRelabeling d Fs) :
    ∀ i ∈ localFactorSequenceSelected Fs,
      OccurrenceAt σ (factorSequenceRelabelingWord Fs q) i := by
  induction Fs with
  | nil =>
      intro i hi
      simp [localFactorSequenceSelected] at hi
  | cons F Fs ih =>
      intro i hi
      simp only [localFactorSequenceSelected, Finset.mem_union] at hi
      rcases hi with hi | hi
      · exact occurrenceAt_appendWord_left σ q.1.1
          (factorSequenceRelabelingWord Fs q.2) i (q.1.2 i hi)
      · rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
        have htail := occurrenceAt_appendWord_right σ q.1.1
          (factorSequenceRelabelingWord Fs q.2) j (ih q.2 j hj)
        simpa using hji ▸ htail

noncomputable def factorSequenceRelabelingToConstraintWord
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (q : FactorSequenceRelabeling d Fs) :
    FactorSequenceConstraintWord Fs d :=
  ⟨factorSequenceRelabelingWord Fs q,
    factorSequenceRelabelingWord_constraints Fs q⟩

theorem factorSequenceRelabeling_split_fold
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (q : FactorSequenceRelabeling d Fs) :
    factorSequenceRelabelingOfConstraintWord Fs
        (factorSequenceRelabelingToConstraintWord Fs q) = q := by
  induction Fs with
  | nil =>
      cases q
      rfl
  | cons F Fs ih =>
      rcases q with ⟨head, tail⟩
      apply Prod.ext
      · apply Subtype.ext
        funext p
        exact appendWord_left head.1
          (factorSequenceRelabelingWord Fs tail) p
      · change factorSequenceRelabelingOfConstraintWord Fs
          ⟨factorSequenceWordTail F Fs
            (factorSequenceRelabelingWord (F :: Fs) (head, tail)),
            by
              intro i hi
              have htailOcc := factorSequenceRelabelingWord_constraints
                Fs tail i hi
              exact occurrenceAt_factorSequenceWordTail F Fs
                (factorSequenceRelabelingWord (F :: Fs) (head, tail)) i
                (occurrenceAt_appendWord_right σ head.1
                  (factorSequenceRelabelingWord Fs tail) i htailOcc)⟩ = tail
        have htail :
            (⟨factorSequenceWordTail F Fs
                (factorSequenceRelabelingWord (F :: Fs) (head, tail)),
              by
                intro i hi
                have htailOcc := factorSequenceRelabelingWord_constraints
                  Fs tail i hi
                exact occurrenceAt_factorSequenceWordTail F Fs
                  (factorSequenceRelabelingWord (F :: Fs) (head, tail)) i
                  (occurrenceAt_appendWord_right σ head.1
                    (factorSequenceRelabelingWord Fs tail) i htailOcc)⟩ :
              FactorSequenceConstraintWord Fs d) =
            factorSequenceRelabelingToConstraintWord Fs tail := by
          apply Subtype.ext
          funext p
          exact appendWord_right head.1
            (factorSequenceRelabelingWord Fs tail) p
        rw [htail]
        exact ih tail

theorem factorSequenceRelabeling_fold_split
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (q : FactorSequenceConstraintWord Fs d) :
    factorSequenceRelabelingToConstraintWord Fs
        (factorSequenceRelabelingOfConstraintWord Fs q) = q := by
  induction Fs with
  | nil =>
      apply Subtype.ext
      funext p
      exact Fin.elim0 p
  | cons F Fs ih =>
      apply Subtype.ext
      change appendWord (factorSequenceWordHead F Fs q.1)
          (factorSequenceRelabelingWord Fs
            (factorSequenceRelabelingOfConstraintWord Fs
              ⟨factorSequenceWordTail F Fs q.1, _⟩)) = q.1
      have htail := congrArg Subtype.val
        (ih ⟨factorSequenceWordTail F Fs q.1, by
          intro i hi
          have hiShift : F.length + i ∈
              localFactorSequenceSelected (F :: Fs) := by
            apply Finset.mem_union.mpr
            apply Or.inr
            apply Finset.mem_image.mpr
            exact ⟨i, hi, rfl⟩
          exact occurrenceAt_factorSequenceWordTail F Fs q.1 i
            (q.2 (F.length + i) hiShift)⟩)
      simp only [factorSequenceRelabelingToConstraintWord] at htail
      rw [htail]
      exact append_factorSequenceWordHead_tail F Fs q.1

/-- Exact finite equivalence between independent relabelings of every actual
factor and the full global selected-constraint word carrier. -/
noncomputable def factorSequenceRelabelingEquivConstraintWord
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ)) :
    FactorSequenceRelabeling d Fs ≃ FactorSequenceConstraintWord Fs d where
  toFun := factorSequenceRelabelingToConstraintWord Fs
  invFun := factorSequenceRelabelingOfConstraintWord Fs
  left_inv := factorSequenceRelabeling_split_fold Fs
  right_inv := factorSequenceRelabeling_fold_split Fs

end

/-! ### Factor Convolution -/

section

abbrev FactorRelabelingContent
    {m e : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (d : ℕ) (k : Fin d → ℕ) :=
  {q : FactorRelabeling F d // ∀ j, content q.1 j = k j}

abbrev FactorSequenceRelabelingContent
    {m e : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (d : ℕ) (k : Fin d → ℕ) :=
  {q : FactorSequenceRelabeling d Fs //
    ∀ j, content (factorSequenceRelabelingWord Fs q) j = k j}

abbrev FactorSequenceConstraintContentWord
    {m e : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (d : ℕ) (k : Fin d → ℕ) :=
  {q : FactorSequenceConstraintWord Fs d // ∀ j, content q.1 j = k j}

noncomputable def factorRelabelingContentEquivSelectedWords
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (k : Fin d → ℕ) :
    FactorRelabelingContent F d k ≃
      ↥((selectedConstraintWords σ F.selected F.length d).filter fun w =>
        ∀ j, content w j = k j) where
  toFun q := ⟨q.1.1, by
    apply Finset.mem_filter.mpr
    refine ⟨?_, q.2⟩
    simpa [selectedConstraintWords] using q.1.2⟩
  invFun q := ⟨⟨q.1, by
    have h := (Finset.mem_filter.mp q.2).1
    simpa [selectedConstraintWords] using h⟩,
    (Finset.mem_filter.mp q.2).2⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_factorRelabelingContent_eq_selectedConstraintContentCount
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (k : Fin d → ℕ) :
    Fintype.card (FactorRelabelingContent F d k) =
      selectedConstraintContentCount σ F.selected F.length d k := by
  classical
  calc
    Fintype.card (FactorRelabelingContent F d k) =
        Fintype.card
          ↥((selectedConstraintWords σ F.selected F.length d).filter fun w =>
            ∀ j, content w j = k j) :=
      Fintype.card_congr (factorRelabelingContentEquivSelectedWords F k)
    _ = selectedConstraintContentCount σ F.selected F.length d k := by
      rw [Fintype.card_coe]
      rfl

theorem IsChainPattern.localFactor_windowPosetIsChain_all
    {m e : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (F : LocalFactor e σ) :
    WindowPosetIsChain (n := F.length) σ F.selected := by
  cases F with
  | singleton a =>
      change WindowPosetIsChain (n := 1) σ ∅
      intro p q hpq
      exact (hpq (Subsingleton.elim p q)).elim
  | cluster N starts hstarts word hocc =>
      exact hchain hstarts
        (localFactor_windowPosetLess_irrefl
          (.cluster N starts hstarts word hocc))

theorem IsChainPattern.card_factorRelabelingContent_eq_elementary
    {m e d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (F : LocalFactor e σ) (k : Fin d → ℕ) :
    Fintype.card (FactorRelabelingContent F d k) =
      elementaryContentCoefficient F.length k := by
  rw [card_factorRelabelingContent_eq_selectedConstraintContentCount]
  rw [selectedConstraintContentCount_eq_strictWindowLabelContentCount
    σ F.selected k (by
      intro i hi
      exact (F.selected_occurs i hi).1)]
  exact strictWindowLabelContentCount_eq_elementary σ F.selected
    (localFactor_windowPosetLess_irrefl F)
    (hchain.localFactor_windowPosetIsChain_all F) k

noncomputable def factorSequenceRelabelingContentEquivConstraintContent
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (k : Fin d → ℕ) :
    FactorSequenceRelabelingContent Fs d k ≃
      FactorSequenceConstraintContentWord Fs d k where
  toFun q := ⟨factorSequenceRelabelingToConstraintWord Fs q.1, q.2⟩
  invFun q := ⟨factorSequenceRelabelingOfConstraintWord Fs q.1, by
    intro j
    have hword := congrArg Subtype.val
      (factorSequenceRelabeling_fold_split Fs q.1)
    change content (factorSequenceRelabelingWord Fs
      (factorSequenceRelabelingOfConstraintWord Fs q.1)) j = k j
    exact (congrArg (fun w => content w j) hword).trans (q.2 j)⟩
  left_inv q := by
    apply Subtype.ext
    exact factorSequenceRelabeling_split_fold Fs q.1
  right_inv q := by
    apply Subtype.ext
    exact factorSequenceRelabeling_fold_split Fs q.1

noncomputable def factorSequenceConstraintContentEquivSelectedWords
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (k : Fin d → ℕ) :
    FactorSequenceConstraintContentWord Fs d k ≃
      ↥((selectedConstraintWords σ (localFactorSequenceSelected Fs)
          (Fs.map LocalFactor.length).sum d).filter fun w =>
        ∀ j, content w j = k j) where
  toFun q := ⟨q.1.1, by
    apply Finset.mem_filter.mpr
    refine ⟨?_, q.2⟩
    simpa [selectedConstraintWords] using q.1.2⟩
  invFun q := ⟨⟨q.1, by
    have h := (Finset.mem_filter.mp q.2).1
    simpa [selectedConstraintWords] using h⟩,
    (Finset.mem_filter.mp q.2).2⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_factorSequenceRelabelingContent_eq_selectedConstraintContentCount
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (k : Fin d → ℕ) :
    Fintype.card (FactorSequenceRelabelingContent Fs d k) =
      selectedConstraintContentCount σ (localFactorSequenceSelected Fs)
        (Fs.map LocalFactor.length).sum d k := by
  classical
  calc
    Fintype.card (FactorSequenceRelabelingContent Fs d k) =
        Fintype.card (FactorSequenceConstraintContentWord Fs d k) :=
      Fintype.card_congr
        (factorSequenceRelabelingContentEquivConstraintContent Fs k)
    _ = Fintype.card
        ↥((selectedConstraintWords σ (localFactorSequenceSelected Fs)
            (Fs.map LocalFactor.length).sum d).filter fun w =>
          ∀ j, content w j = k j) :=
      Fintype.card_congr
        (factorSequenceConstraintContentEquivSelectedWords Fs k)
    _ = selectedConstraintContentCount σ (localFactorSequenceSelected Fs)
        (Fs.map LocalFactor.length).sum d k := by
      rw [Fintype.card_coe]
      rfl

/-- The actual content of the first relabeled factor, retaining a proof that
it is coordinatewise bounded by the prescribed total content. -/
noncomputable def factorSequenceHeadBoundedContent
    {m e d : ℕ} {σ : Pattern m} {F : LocalFactor e σ}
    {Fs : List (LocalFactor e σ)} {k : Fin d → ℕ}
    (q : FactorSequenceRelabelingContent (F :: Fs) d k) :
    BoundedContent k := fun j =>
  ⟨content q.1.1.1 j, by
    have htotal := q.2 j
    change content
      (appendWord q.1.1.1 (factorSequenceRelabelingWord Fs q.1.2)) j =
        k j at htotal
    rw [content_appendWord] at htotal
    omega⟩

abbrev FactorSequenceContentSplit
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ) :=
  Σ h : BoundedContent k,
    FactorRelabelingContent F d h.toContent ×
      FactorSequenceRelabelingContent Fs d (BoundedContent.residual k h)

abbrev FactorSequenceHeadContentFiber
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ)
    (h : BoundedContent k) :=
  {q : FactorSequenceRelabelingContent (F :: Fs) d k //
    factorSequenceHeadBoundedContent q = h}

noncomputable def factorSequenceHeadContentFiberEquiv
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ)
    (h : BoundedContent k) :
    FactorSequenceHeadContentFiber F Fs k h ≃
      FactorRelabelingContent F d h.toContent ×
        FactorSequenceRelabelingContent Fs d
          (BoundedContent.residual k h) where
  toFun q :=
    (⟨q.1.1.1, by
      intro j
      have hj := congrFun q.2 j
      exact congrArg Fin.val hj⟩,
    ⟨q.1.1.2, by
      intro j
      have htotal := q.1.2 j
      change content
        (appendWord q.1.1.1.1
          (factorSequenceRelabelingWord Fs q.1.1.2)) j = k j at htotal
      rw [content_appendWord] at htotal
      have hhead := congrArg Fin.val (congrFun q.2 j)
      change content q.1.1.1.1 j = (h j).val at hhead
      have hle : (h j).val ≤ k j := Nat.le_of_lt_succ (h j).isLt
      simp only [BoundedContent.residual, BoundedContent.toContent]
      omega⟩)
  invFun q :=
    ⟨⟨(q.1.1, q.2.1), by
      intro j
      change content
        (appendWord q.1.1.1
          (factorSequenceRelabelingWord Fs q.2.1)) j = k j
      rw [content_appendWord, q.1.2 j, q.2.2 j]
      simp only [BoundedContent.residual, BoundedContent.toContent]
      have hj := (h j).isLt
      omega⟩,
    by
      funext j
      apply Fin.ext
      exact q.1.2 j⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

noncomputable def factorSequenceRelabelingContentSplitEquiv
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ) :
    FactorSequenceRelabelingContent (F :: Fs) d k ≃
      FactorSequenceContentSplit F Fs k :=
  (Equiv.sigmaFiberEquiv
    (factorSequenceHeadBoundedContent
      (F := F) (Fs := Fs) (k := k))).symm.trans
    (Equiv.sigmaCongrRight fun h =>
      factorSequenceHeadContentFiberEquiv F Fs k h)

theorem card_factorSequenceRelabelingContent_cons
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ) :
    Fintype.card (FactorSequenceRelabelingContent (F :: Fs) d k) =
      ∑ h : BoundedContent k,
        Fintype.card (FactorRelabelingContent F d h.toContent) *
          Fintype.card (FactorSequenceRelabelingContent Fs d
            (BoundedContent.residual k h)) := by
  classical
  calc
    Fintype.card (FactorSequenceRelabelingContent (F :: Fs) d k) =
        Fintype.card (FactorSequenceContentSplit F Fs k) :=
      Fintype.card_congr
        (factorSequenceRelabelingContentSplitEquiv F Fs k)
    _ = ∑ h : BoundedContent k,
        Fintype.card (FactorRelabelingContent F d h.toContent) *
          Fintype.card (FactorSequenceRelabelingContent Fs d
            (BoundedContent.residual k h)) := by
      rw [Fintype.card_sigma]
      apply Fintype.sum_congr
      intro h
      rw [Fintype.card_prod]

theorem IsChainPattern.card_factorSequenceRelabelingContent_eq_elementaryProduct
    {m e d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (Fs : List (LocalFactor e σ)) (k : Fin d → ℕ) :
    Fintype.card (FactorSequenceRelabelingContent Fs d k) =
      elementaryProductCoefficient (Fs.map LocalFactor.length) k := by
  induction Fs generalizing k with
  | nil =>
      rw [card_factorSequenceRelabelingContent_eq_selectedConstraintContentCount]
      classical
      by_cases hk : ∀ j, k j = 0
      · simp [selectedConstraintContentCount, selectedConstraintWords,
          localFactorSequenceSelected, content, hk]
      · have hk' : ¬ ∀ j, 0 = k j := by
          intro h
          apply hk
          intro j
          exact (h j).symm
        simp [selectedConstraintContentCount, content, hk, hk']
  | cons F Fs ih =>
      rw [card_factorSequenceRelabelingContent_cons F Fs k]
      simp only [List.map_cons, elementaryProductCoefficient_cons]
      apply Fintype.sum_congr
      intro h
      rw [hchain.card_factorRelabelingContent_eq_elementary F h.toContent]
      rw [ih]

/-- Compatible branch of manuscript `eq:product`, expressed on an actual
marked host that witnesses every prescribed occurrence. -/
theorem IsChainPattern.selectedConstraintContentCount_eq_prescribed_of_markedWord
    {m n e d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (M : MarkedWord m n e) (hpattern : M.pattern = σ)
    (hm : 0 < m) (k : Fin d → ℕ) :
    selectedConstraintContentCount σ M.selected n d k =
      prescribedElementaryProductCoefficient n m M.selected k := by
  subst hpattern
  let Fs := extractedLocalFactors M hm
  have hlength : (Fs.map LocalFactor.length).sum = n := by
    calc
      (Fs.map LocalFactor.length).sum =
          (localFactorSequenceFold Fs).1 :=
        (localFactorSequenceFold_length Fs).symm
      _ = n := extractedLocalFactors_fold_length_eq_host M hm
  have hselected : localFactorSequenceSelected Fs = M.selected :=
    (marked_decomposition_roundTrip_all M hm).2.2
  calc
    selectedConstraintContentCount M.pattern M.selected n d k =
        selectedConstraintContentCount M.pattern
          (localFactorSequenceSelected Fs)
          (Fs.map LocalFactor.length).sum d k := by
      rw [hselected, hlength]
    _ = Fintype.card (FactorSequenceRelabelingContent Fs d k) :=
      (card_factorSequenceRelabelingContent_eq_selectedConstraintContentCount
        Fs k).symm
    _ = elementaryProductCoefficient (Fs.map LocalFactor.length) k :=
      hchain.card_factorSequenceRelabelingContent_eq_elementaryProduct Fs k
    _ = prescribedElementaryProductCoefficient n m M.selected k := by
      unfold prescribedElementaryProductCoefficient
      rw [extractedLocalFactors_lengths_eq_prescribed M hm]

/-- Compatible prescribed-start form of `eq:product`: the witness is a
literal host word on the same alphabet and no unselected occurrence is
excluded. -/
theorem IsChainPattern.selectedConstraintContentCount_eq_prescribed
    {m n e d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (S : Finset ℕ) (w : Word n e)
    (hocc : ∀ i ∈ S, OccurrenceAt σ w i) (k : Fin d → ℕ) :
    selectedConstraintContentCount σ S n d k =
      prescribedElementaryProductCoefficient n m S k := by
  let M : MarkedWord m n e := ⟨σ, w, S, by
    intro i hi
    exact (mem_occurrenceStarts_iff σ w).mpr (hocc i hi)⟩
  exact hchain.selectedConstraintContentCount_eq_prescribed_of_markedWord
    M rfl hm k

/-- Coefficientwise symmetry of every prescribed-position enumerator `A_S`.
If the selected constraints have no word on the target alphabet, both fibers
are literally empty.  Otherwise one actual witness fixes the canonical
physical factor geometry, and the compatible product theorem plus permutation
invariance of that product proves the equality. -/
theorem IsChainPattern.selectedConstraintContentCount_permute
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (π : Equiv.Perm (Fin d))
    (S : Finset ℕ) (k : Fin d → ℕ) :
    selectedConstraintContentCount σ S n d (permuteContent π k) =
      selectedConstraintContentCount σ S n d k := by
  classical
  by_cases hex : ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt σ w i
  · rcases hex with ⟨w, hw⟩
    rw [hchain.selectedConstraintContentCount_eq_prescribed hm S w hw
      (permuteContent π k)]
    rw [hchain.selectedConstraintContentCount_eq_prescribed hm S w hw k]
    exact prescribedElementaryProductCoefficient_permute π n m S k
  · have hempty : selectedConstraintWords σ S n d = ∅ := by
      ext w
      constructor
      · intro hw
        have hconstraints : ∀ i ∈ S, OccurrenceAt σ w i := by
          simpa [selectedConstraintWords] using hw
        exact (hex ⟨w, hconstraints⟩).elim
      · intro hw
        simp at hw
    simp [selectedConstraintContentCount, hempty]

end

/-! ## Inclusion–exclusion for exact occurrence positions -/

section

noncomputable def prescribedContentWords
    {m : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (n d : ℕ) (k : Fin d → ℕ) : Finset (Word n d) :=
  (selectedConstraintWords σ T n d).filter fun w =>
    ∀ j, content w j = k j

abbrev PrescribedContentWord
    {m : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (n d : ℕ) (k : Fin d → ℕ) :=
  ↥(prescribedContentWords σ T n d k)

noncomputable def extraAvailableStarts (n m : ℕ) (T : Finset ℕ) :
    Finset ℕ := availableStarts n m \ T

noncomputable def badOccurrenceAt
    {m n d : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (k : Fin d → ℕ) (i : ℕ) :
    Finset (PrescribedContentWord σ T n d k) := by
  classical
  exact Finset.univ.filter fun q => OccurrenceAt σ q.1 i

noncomputable def exactOccurrenceContentWords
    {m : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (n d : ℕ) (k : Fin d → ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter fun w =>
    (∀ j, content w j = k j) ∧ occurrenceStarts σ w = T

noncomputable def exactOccurrenceContentCount
    {m : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  (exactOccurrenceContentWords σ T n d k).card

theorem mem_finset_inf_iff
    {ι α : Type} [Fintype α] [DecidableEq α]
    (s : Finset ι) (A : ι → Finset α) (x : α) :
    x ∈ s.inf A ↔ ∀ i ∈ s, x ∈ A i := by
  constructor
  · intro hx i hi
    exact Finset.mem_of_subset (Finset.inf_le (f := A) hi) hx
  · intro hx
    have hsingle : ({x} : Finset α) ≤ s.inf A := by
      apply Finset.le_inf
      intro i hi y hy
      have hyx : y = x := by simpa using hy
      subst y
      exact hx i hi
    exact hsingle (by simp)

noncomputable def exactOccurrenceContentEquivInfCompl
    {m n d : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (k : Fin d → ℕ) :
    ↥(exactOccurrenceContentWords σ T n d k) ≃
      ↥((extraAvailableStarts n m T).inf fun i =>
        (badOccurrenceAt (n := n) σ T k i)ᶜ) where
  toFun q := by
    classical
    let base : PrescribedContentWord σ T n d k := ⟨q.1, by
      apply Finset.mem_filter.mpr
      have hq := (Finset.mem_filter.mp q.2).2
      refine ⟨?_, hq.1⟩
      simp only [selectedConstraintWords, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hi
      exact (mem_occurrenceStarts_iff σ q.1).mp (hq.2.symm ▸ hi)⟩
    refine ⟨base, (mem_finset_inf_iff _ _ base).mpr ?_⟩
    intro i hi
    apply Finset.mem_compl.mpr
    intro hbad
    have hiExtra := Finset.mem_sdiff.mp hi
    have hiOcc : OccurrenceAt σ q.1 i := by
      simpa [badOccurrenceAt] using hbad
    have hiStart : i ∈ occurrenceStarts σ q.1 :=
      (mem_occurrenceStarts_iff σ q.1).mpr hiOcc
    have hqExact := (Finset.mem_filter.mp q.2).2.2
    exact hiExtra.2 (hqExact ▸ hiStart)
  invFun q := by
    classical
    refine ⟨q.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hbase := Finset.mem_filter.mp q.1.2
    refine ⟨hbase.2, ?_⟩
    apply Finset.Subset.antisymm
    · intro i hiOcc
      by_contra hiT
      have hiAvail : i ∈ availableStarts n m := by
        exact (Finset.mem_filter.mp hiOcc).1
      have hiExtra : i ∈ extraAvailableStarts n m T :=
        Finset.mem_sdiff.mpr ⟨hiAvail, hiT⟩
      have hcompl := (mem_finset_inf_iff _ _ q.1).mp q.2 i hiExtra
      have hnotBad := Finset.mem_compl.mp hcompl
      apply hnotBad
      simp [badOccurrenceAt]
      exact (mem_occurrenceStarts_iff σ q.1.1).mp hiOcc
    · intro i hiTmem
      exact (mem_occurrenceStarts_iff σ q.1.1).mpr
        (by
          have hselected : ∀ j ∈ T, OccurrenceAt σ q.1.1 j := by
            simpa [selectedConstraintWords] using hbase.1
          exact hselected i hiTmem)
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_exactOccurrenceContentWords_eq_inf_compl
    {m n d : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (k : Fin d → ℕ) :
    (exactOccurrenceContentWords σ T n d k).card =
      ((extraAvailableStarts n m T).inf fun i =>
        (badOccurrenceAt (n := n) σ T k i)ᶜ).card := by
  classical
  calc
    (exactOccurrenceContentWords σ T n d k).card =
        Fintype.card ↥(exactOccurrenceContentWords σ T n d k) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥((extraAvailableStarts n m T).inf fun i =>
          (badOccurrenceAt (n := n) σ T k i)ᶜ) :=
      Fintype.card_congr (exactOccurrenceContentEquivInfCompl σ T k)
    _ = ((extraAvailableStarts n m T).inf fun i =>
          (badOccurrenceAt (n := n) σ T k i)ᶜ).card := Fintype.card_coe _

noncomputable def infBadOccurrenceEquivPrescribedUnion
    {m n d : ℕ} (σ : Pattern m) (T U : Finset ℕ)
    (k : Fin d → ℕ) :
    ↥(U.inf fun i => badOccurrenceAt (n := n) σ T k i) ≃
      PrescribedContentWord σ (T ∪ U) n d k where
  toFun q := ⟨q.1.1, by
    classical
    apply Finset.mem_filter.mpr
    have hbase := Finset.mem_filter.mp q.1.2
    refine ⟨?_, hbase.2⟩
    simp only [selectedConstraintWords, Finset.mem_filter,
      Finset.mem_univ, true_and]
    intro i hi
    rcases Finset.mem_union.mp hi with hiT | hiU
    · have hselected : ∀ j ∈ T, OccurrenceAt σ q.1.1 j := by
        simpa [selectedConstraintWords] using hbase.1
      exact hselected i hiT
    · have hbad := (mem_finset_inf_iff _ _ q.1).mp q.2 i hiU
      simpa [badOccurrenceAt] using hbad⟩
  invFun q := by
    classical
    let base : PrescribedContentWord σ T n d k := ⟨q.1, by
      apply Finset.mem_filter.mpr
      have hq := Finset.mem_filter.mp q.2
      refine ⟨?_, hq.2⟩
      simp only [selectedConstraintWords, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro i hiT
      have hselected : ∀ j ∈ T ∪ U, OccurrenceAt σ q.1 j := by
        simpa [selectedConstraintWords] using hq.1
      exact hselected i (Finset.mem_union_left U hiT)⟩
    refine ⟨base, (mem_finset_inf_iff _ _ base).mpr ?_⟩
    intro i hiU
    simp [badOccurrenceAt]
    have hq : ∀ j ∈ T ∪ U, OccurrenceAt σ q.1 j := by
      simpa [selectedConstraintWords] using (Finset.mem_filter.mp q.2).1
    exact hq i (Finset.mem_union_right T hiU)
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_inf_badOccurrence_eq_selectedConstraintContentCount
    {m n d : ℕ} (σ : Pattern m) (T U : Finset ℕ)
    (k : Fin d → ℕ) :
    (U.inf fun i => badOccurrenceAt (n := n) σ T k i).card =
      selectedConstraintContentCount σ (T ∪ U) n d k := by
  classical
  calc
    (U.inf fun i => badOccurrenceAt (n := n) σ T k i).card =
        Fintype.card ↥(U.inf fun i => badOccurrenceAt (n := n) σ T k i) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (PrescribedContentWord σ (T ∪ U) n d k) :=
      Fintype.card_congr (infBadOccurrenceEquivPrescribedUnion σ T U k)
    _ = (prescribedContentWords σ (T ∪ U) n d k).card :=
      Fintype.card_coe _
    _ = selectedConstraintContentCount σ (T ∪ U) n d k := rfl

/-- Manuscript inclusion--exclusion formula, indexed by the actual extra
available-start subset `U`; the selected set in each term is literally
`T ∪ U`, and `U` ranges over the powerset of `availableStarts n m \ T`. -/
theorem exactOccurrenceContentCount_inclusionExclusion
    {m n d : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (_hT : T ⊆ availableStarts n m) (k : Fin d → ℕ) :
    (exactOccurrenceContentCount σ T n d k : ℤ) =
      ∑ U ∈ (extraAvailableStarts n m T).powerset,
        (-1 : ℤ) ^ U.card *
          (selectedConstraintContentCount σ (T ∪ U) n d k : ℤ) := by
  classical
  unfold exactOccurrenceContentCount
  rw [card_exactOccurrenceContentWords_eq_inf_compl σ T k]
  rw [Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro U hU
  rw [card_inf_badOccurrence_eq_selectedConstraintContentCount σ T U k]

/-- Exact occurrence-position distributions inherit all content-coordinate
symmetries from the prescribed-position enumerators.  This is manuscript
Theorem `thm:main`, implication `(iii) -> (iv)`, coefficient by coefficient. -/
theorem IsChainPattern.exactOccurrenceContentCount_permute
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (π : Equiv.Perm (Fin d))
    (T : Finset ℕ) (hT : T ⊆ availableStarts n m)
    (k : Fin d → ℕ) :
    exactOccurrenceContentCount σ T n d (permuteContent π k) =
      exactOccurrenceContentCount σ T n d k := by
  apply Int.ofNat_inj.mp
  rw [exactOccurrenceContentCount_inclusionExclusion σ T hT
    (permuteContent π k)]
  rw [exactOccurrenceContentCount_inclusionExclusion σ T hT k]
  apply Finset.sum_congr rfl
  intro U hU
  rw [hchain.selectedConstraintContentCount_permute hm π (T ∪ U) k]

/-- Exact occurrence-count fibers are the disjoint sum of the literal exact
position-set fibers of the same cardinality. -/
theorem occurrenceContentCount_eq_sum_exactOccurrenceContentCount
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount σ n d k s =
      ∑ T ∈ (availableStarts n m).powersetCard s,
        exactOccurrenceContentCount σ T n d k := by
  classical
  let W := (wordsWithContent n d k).filter fun w =>
    occurrenceCount σ w = s
  have hmaps : ∀ w ∈ W,
      occurrenceStarts σ w ∈ (availableStarts n m).powersetCard s := by
    intro w hw
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).1
    · exact (Finset.mem_filter.mp hw).2
  calc
    occurrenceContentCount σ n d k s = ∑ w ∈ W, 1 := by
      unfold occurrenceContentCount W
      simp
    _ = ∑ T ∈ (availableStarts n m).powersetCard s,
          ∑ w ∈ W with occurrenceStarts σ w = T, 1 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)
    _ = ∑ T ∈ (availableStarts n m).powersetCard s,
          exactOccurrenceContentCount σ T n d k := by
      apply Finset.sum_congr rfl
      intro T hT
      have hcard : T.card = s :=
        (Finset.mem_powersetCard.mp hT).2
      have hfiber : (W.filter fun w => occurrenceStarts σ w = T) =
          exactOccurrenceContentWords σ T n d k := by
        ext w
        constructor
        · intro hw
          have hw' := Finset.mem_filter.mp hw
          have hW := Finset.mem_filter.mp hw'.1
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hW.1).2, hw'.2⟩
        · intro hw
          have hw' := (Finset.mem_filter.mp hw).2
          apply Finset.mem_filter.mpr
          refine ⟨?_, hw'.2⟩
          apply Finset.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, hw'.1⟩
          · unfold occurrenceCount
            rw [hw'.2, hcard]
      unfold exactOccurrenceContentCount
      rw [← hfiber]
      simp

/-- Main theorem implication `(iv) -> (i)` after the exact-position result:
sum over every available position set of cardinality `s`. -/
theorem IsChainPattern.occurrenceContentCount_permute
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (π : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount σ n d (permuteContent π k) s =
      occurrenceContentCount σ n d k s := by
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount,
    occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  exact hchain.exactOccurrenceContentCount_permute hm π T
    (Finset.mem_powersetCard.mp hT).1 k

end

/-! ## The four equivalent characterizations -/

section

/-- Literal formal version of condition (iv) in manuscript Theorem
`thm:main`: every exact occurrence-position fiber is invariant under a
permutation of content coordinates. -/
def HasExactPositionContentSymmetry {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ (d n : ℕ) (T : Finset ℕ), T ⊆ availableStarts n m →
    ∀ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)),
      exactOccurrenceContentCount σ T n d k =
        exactOccurrenceContentCount σ T n d (permuteContent π k)

/-- Condition (i) implies condition (ii), by the actual coordinate
transposition carrying the doubled letter from `a` to `b`. -/
theorem IsStable.satisfiesSingleRepeatTest
    {m : ℕ} {σ : Pattern m} (hstable : IsStable σ) :
    SatisfiesSingleRepeatTest σ := by
  intro d n s hd a b
  have h := hstable d n s hd (singleRepeatContent a) (Equiv.swap a b)
  change occurrenceContentCount σ n d (singleRepeatContent a) s =
      occurrenceContentCount σ n d
        (permuteContent (Equiv.swap a b) (singleRepeatContent a)) s at h
  rw [permuteContent_swap_singleRepeatContent a b] at h
  exact h

/-- Condition (iii) implies condition (iv), consuming the literal
inclusion--exclusion result for every available exact start set. -/
theorem IsChainPattern.hasExactPositionContentSymmetry
    {m : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) (hm : 0 < m) :
    HasExactPositionContentSymmetry σ := by
  intro d n T hT k π
  exact (hchain.exactOccurrenceContentCount_permute hm π T hT k).symm

/-- Condition (iv) implies condition (i), by the disjoint decomposition of an
occurrence-count fiber over all literal exact start sets of cardinality `s`. -/
theorem HasExactPositionContentSymmetry.isStable
    {m : ℕ} {σ : Pattern m} (hexact : HasExactPositionContentSymmetry σ) :
    IsStable σ := by
  intro d n s hd k π
  change occurrenceContentCount σ n d k s =
      occurrenceContentCount σ n d (permuteContent π k) s
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount,
    occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  exact hexact d n T (Finset.mem_powersetCard.mp hT).1 k π

/-- A chain pattern is stable on every alphabet, content, host length and
occurrence total. -/
theorem IsChainPattern.isStable
    {m : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) (hm : 0 < m) :
    IsStable σ :=
  (hchain.hasExactPositionContentSymmetry hm).isStable

/-- Manuscript implication `(ii) -> (i)`, routed through the proved literal
cluster-chain classification rather than a surrogate enumerator. -/
theorem singleRepeatTest_implies_stable
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) :
    IsStable σ :=
  IsChainPattern.isStable
    (isChainPattern_of_singleRepeatTest σ hm htest) (by omega)

/-- Conditions (i) and (ii) of Theorem `thm:main` are equivalent for the
stated range `m ≥ 2`. -/
theorem isStable_iff_satisfiesSingleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    IsStable σ ↔ SatisfiesSingleRepeatTest σ := by
  constructor
  · exact IsStable.satisfiesSingleRepeatTest
  · exact singleRepeatTest_implies_stable σ hm

/-- Conditions (ii) and (iii) of Theorem `thm:main` are equivalent for the
stated range `m ≥ 2`. -/
theorem satisfiesSingleRepeatTest_iff_isChainPattern
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    SatisfiesSingleRepeatTest σ ↔ IsChainPattern σ := by
  constructor
  · exact isChainPattern_of_singleRepeatTest σ hm
  · intro hchain
    exact hchain.isStable (by omega) |>.satisfiesSingleRepeatTest

/-- Conditions (iii) and (iv) of Theorem `thm:main` are equivalent for the
stated range `m ≥ 2`.  The reverse direction deliberately returns through
stability and the proved single-repeat necessity, so no structural premise is
hidden in the exact-position condition. -/
theorem isChainPattern_iff_hasExactPositionContentSymmetry
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    IsChainPattern σ ↔ HasExactPositionContentSymmetry σ := by
  constructor
  · intro hchain
    exact hchain.hasExactPositionContentSymmetry (by omega)
  · intro hexact
    exact isChainPattern_of_singleRepeatTest σ hm
      (IsStable.satisfiesSingleRepeatTest
        (HasExactPositionContentSymmetry.isStable hexact))

/-- One kernel endpoint recording the equivalence of all four conditions in
manuscript Theorem `thm:main`, in their displayed order. -/
theorem mainTheorem_conditions_equivalent
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    (IsStable σ ↔ SatisfiesSingleRepeatTest σ) ∧
      (SatisfiesSingleRepeatTest σ ↔ IsChainPattern σ) ∧
      (IsChainPattern σ ↔ HasExactPositionContentSymmetry σ) := by
  exact ⟨isStable_iff_satisfiesSingleRepeatTest σ hm,
    satisfiesSingleRepeatTest_iff_isChainPattern σ hm,
    isChainPattern_iff_hasExactPositionContentSymmetry σ hm⟩

/-- A connected cluster of length-one windows has exactly one physical
position.  Hence the unique length-one pattern satisfies the literal chain
condition without invoking the `m ≥ 2` endpoint argument. -/
theorem pattern_length_one_isChainPattern (σ : Pattern 1) :
    IsChainPattern σ := by
  intro N S hstarts hirr
  have hN : N = 1 := by
    by_contra hne
    have hle : 1 ≤ N := hstarts.1
    have hgt : 1 < N := by omega
    have hex : ∃ j : ℕ, j ∈ S ∧ 0 < j := by
      exact ⟨N - 1, hstarts.2.2.1, by omega⟩
    let j := Nat.find hex
    have hj : j ∈ S ∧ 0 < j := Nat.find_spec hex
    have hnone : ∀ k ∈ S, ¬ (0 < k ∧ k < j) := by
      intro k hk hkbetween
      have hjle : j ≤ k := Nat.find_min' hex ⟨hk, hkbetween.1⟩
      omega
    have hadj := hstarts.2.2.2.2 0 hstarts.2.1 j hj.1 hj.2 hnone
    omega
  subst N
  intro p q hpq
  exact (hpq (Subsingleton.elim p q)).elim

/-- The manuscript's separate `m = 1` boundary: the unique length-one
pattern is stable on every finite ordered alphabet and every content. -/
theorem pattern_length_one_isStable (σ : Pattern 1) : IsStable σ :=
  IsChainPattern.isStable (pattern_length_one_isChainPattern σ) (by omega)

end

/-! ### The merge lemma on arbitrary finite types -/

section

open FinitePosetMerge

theorem labeling_content_transport {α : Type*} [Fintype α]
    {d : ℕ} (e : α ≃ Fin (Fintype.card α))
    (w : Word (Fintype.card α) d) (j : Fin d) :
    (Finset.univ.filter fun a : α => w (e a) = j).card = content w j := by
  classical
  unfold content
  apply Finset.card_bijective e e.bijective
  intro a
  simp

/-- The first sentence of Lemma 2.2 on the arbitrary finite poset stated in
the manuscript, with every letter used and exactly one doubled letter. -/
theorem finitePoset_singleRepeatedLabel {α : Type*} [Fintype α] [PartialOrder α]
    (hnot : ¬ ∀ a b : α, a ≤ b ∨ b ≤ a) :
    ∃ (f : α → Fin (Fintype.card α - 1)) (c : Fin (Fintype.card α - 1)),
      StrictMono f ∧ Function.Surjective f ∧
        ∀ j, (Finset.univ.filter fun a : α => f a = j).card =
          singleRepeatContent c j := by
  classical
  let e := Fintype.equivFin α
  let rel : Fin (Fintype.card α) → Fin (Fintype.card α) → Prop :=
    fun p q => e.symm p < e.symm q
  let : IsTrans (Fin (Fintype.card α)) rel :=
    ⟨fun _ _ _ hpq hqr => lt_trans hpq hqr⟩
  have hirr : ∀ p, ¬ rel p p := fun p => lt_irrefl _
  have hchain : ¬ PosetIsChain rel := by
    intro hc
    apply hnot
    intro a b
    by_cases hab : a = b
    · exact Or.inl (le_of_eq hab)
    · have he : e a ≠ e b := fun h => hab (e.injective h)
      rcases hc (e a) (e b) he with h | h
      · exact Or.inl (le_of_lt (by simpa [rel] using h))
      · exact Or.inr (le_of_lt (by simpa [rel] using h))
  obtain ⟨a, b, hne, hab, hba⟩ :=
    exists_incomparable_of_not_posetIsChain rel hchain
  let w := FinitePosetMerge.nonChainMergeWord rel hirr a b hne hab hba
  let c := FinitePosetMerge.nonChainMergeRepeatedLetter rel hirr a b hne hab hba
  refine ⟨fun x => w (e x), c, ?_, ?_, ?_⟩
  · intro x y hxy
    apply FinitePosetMerge.nonChainMergeWord_strict_labeling rel hirr a b hne hab hba
    simpa [rel] using hxy
  · intro j
    obtain ⟨p, hp⟩ := FinitePosetMerge.nonChainMergeWord_surjective rel hirr a b hne hab hba j
    exact ⟨e.symm p, by simpa [w] using hp⟩
  · intro j
    rw [labeling_content_transport e w j]
    exact FinitePosetMerge.nonChainMergeWord_content rel hirr a b hne hab hba j

/-- In a finite poset a unique minimal element is least. -/
theorem finitePoset_least_of_uniqueMinimal {α : Type*}
    [Fintype α] [PartialOrder α]
    (hmin : ∃! z : α, Minimal (fun _ => True) z) :
    ∃ z : α, ∀ a : α, z ≤ a := by
  obtain ⟨z, hz, huniq⟩ := hmin
  refine ⟨z, ?_⟩
  intro a
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT
    (fun _ : α => True) a trivial
  exact (huniq b hb) ▸ hba

/-- The second sentence is universal: no such strict labeling of a finite
poset with a unique minimum can double the least alphabet letter. -/
theorem finitePoset_repeatedLabel_ne_zero {α : Type*}
    [Fintype α] [PartialOrder α]
    (hmin : ∃! z : α, Minimal (fun _ => True) z)
    (f : α → Fin (Fintype.card α - 1))
    (c : Fin (Fintype.card α - 1)) (hf : StrictMono f)
    (hcontent : ∀ j, (Finset.univ.filter fun a : α => f a = j).card =
      singleRepeatContent c j) : c.val ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := finitePoset_least_of_uniqueMinimal hmin
  intro hc
  have hsub : (Finset.univ.filter fun a : α => f a = c) ⊆ {z} := by
    intro a ha
    have hfa : f a = c := (Finset.mem_filter.mp ha).2
    apply Finset.mem_singleton.mpr
    by_contra haz
    have hza : z < a := lt_of_le_of_ne (hz a) (Ne.symm haz)
    have hlt := hf hza
    have hval : (f z).val < c.val := by
      simpa [hfa] using hlt
    omega
  have hle := Finset.card_le_card hsub
  rw [hcontent c, singleRepeatContent_self] at hle
  simp at hle

/-- Complete arbitrary-carrier statement of the manuscript's repeated-label
lemma, including its universal unique-minimum clause. -/
theorem finitePoset_merge_lemma {α : Type*} [Fintype α] [PartialOrder α] :
    (¬ ∀ a b : α, a ≤ b ∨ b ≤ a) →
      (∃ (f : α → Fin (Fintype.card α - 1)) (c : Fin (Fintype.card α - 1)),
        StrictMono f ∧ Function.Surjective f ∧
          ∀ j, (Finset.univ.filter fun a : α => f a = j).card =
            singleRepeatContent c j) ∧
      (∀ (_hmin : ∃! z : α, Minimal (fun _ => True) z)
        (f : α → Fin (Fintype.card α - 1))
        (c : Fin (Fintype.card α - 1)),
        StrictMono f →
        (∀ j, (Finset.univ.filter fun a : α => f a = j).card =
          singleRepeatContent c j) → c.val ≠ 0) := by
  intro hnot
  exact ⟨finitePoset_singleRepeatedLabel hnot,
    fun hmin f c hf hc => finitePoset_repeatedLabel_ne_zero hmin f c hf hc⟩

end

/-! ## The bounded single-repeat criterion in the quotient -/

section

/-- Exact bounded version of condition (ii): only host lengths at most `L`
are assumed. -/
def SatisfiesSingleRepeatTestThrough {m : ℕ} (σ : Pattern m) (L : ℕ) : Prop :=
  ∀ (d n s : ℕ), n ≤ L → 1 ≤ d → ∀ a b : Fin d,
    occurrenceContentCount σ n d (singleRepeatContent a) s =
      occurrenceContentCount σ n d (singleRepeatContent b) s

theorem singleRepeatTestThrough_occurrenceContentCount_permute_of_surviving
    {m : ℕ} {σ : Pattern m} {L : ℕ}
    (htest : SatisfiesSingleRepeatTestThrough σ L)
    {d n s : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    occurrenceContentCount σ n d k s =
      occurrenceContentCount σ n d (permuteContent π k) s := by
  let l := permuteContent π k
  have hkstd := occurrenceContentCount_eq_supportStandard
    (n := n) (s := s) σ k
  have hlstd := occurrenceContentCount_eq_supportStandard
    (n := n) (s := s) σ l
  have hcard : (contentSupport l).card = (contentSupport k).card :=
    contentSupport_card_permuteContent π k
  rcases hk with hk | hk
  · have hl : IsSquarefreeContent l := squarefree_permuteContent π hk
    have hkone := supportStandardContent_eq_allOne_of_squarefree hk
    have hlone := supportStandardContent_eq_allOne_of_squarefree hl
    calc
      occurrenceContentCount σ n d k s =
          occurrenceContentCount σ n (contentSupport k).card
            (supportStandardContent k) s := hkstd
      _ = occurrenceContentCount σ n (contentSupport k).card
            (allOneContent (contentSupport k).card) s := by rw [hkone]
      _ = occurrenceContentCount σ n (contentSupport l).card
            (allOneContent (contentSupport l).card) s := by rw [hcard]
      _ = occurrenceContentCount σ n (contentSupport l).card
            (supportStandardContent l) s := by rw [hlone]
      _ = occurrenceContentCount σ n d l s := hlstd.symm
  · have hl : IsOneDoubleContent l := oneDouble_permuteContent π hk
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hk with
      ⟨a, hka⟩
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hl with
      ⟨b, hlb⟩
    have hpos : 1 ≤ (contentSupport k).card := by
      rcases hk with ⟨j, hjtwo, -⟩
      apply Finset.card_pos.mpr
      exact ⟨j, mem_contentSupport_iff.mpr (by omega)⟩
    let b' : Fin (contentSupport k).card := Fin.cast hcard b
    have htestab := htest (contentSupport k).card n s hn hpos a b'
    calc
      occurrenceContentCount σ n d k s =
          occurrenceContentCount σ n (contentSupport k).card
            (supportStandardContent k) s := hkstd
      _ = occurrenceContentCount σ n (contentSupport k).card
            (singleRepeatContent a) s := by rw [hka]
      _ = occurrenceContentCount σ n (contentSupport k).card
            (singleRepeatContent b') s := htestab
      _ = occurrenceContentCount σ n (contentSupport l).card
            (singleRepeatContent b) s := by
        rw [occurrenceContentCount_castAlphabet σ hcard.symm]
        congr 2
        funext j
        simp [singleRepeatContent, b']
      _ = occurrenceContentCount σ n (contentSupport l).card
            (supportStandardContent l) s := by rw [hlb]
      _ = occurrenceContentCount σ n d l s := hlstd.symm

theorem singleRepeatTestThrough_markedCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} {L : ℕ}
    (htest : SatisfiesSingleRepeatTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      markedCoefficient (n := n) σ (permuteContent π k) r := by
  apply markedCoefficient_eq_of_occurrenceContentCount_eq σ
  intro s
  exact singleRepeatTestThrough_occurrenceContentCount_permute_of_surviving
    htest hn k π hk

theorem singleRepeatTestThrough_e1ConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} {L : ℕ}
    (htest : SatisfiesSingleRepeatTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : ℕ) :
    e1ConvolutionCoefficient σ n k r =
      e1ConvolutionCoefficient σ n (permuteContent π k) r := by
  cases n with
  | zero => rfl
  | succ n =>
      simp only [e1ConvolutionCoefficient]
      nth_rewrite 2 [← Equiv.sum_comp π]
      apply Fintype.sum_congr
      intro a
      simp only [permuteContent, Equiv.symm_apply_apply]
      by_cases ha : 0 < k a
      · rw [ite_eq_left ha, ite_eq_left ha]
        rw [removeSingletonContent_permute]
        apply singleRepeatTestThrough_markedCoefficient_permute_of_surviving
          htest (Nat.le_trans (Nat.le_succ n) hn)
        apply quotientSurviving_of_le hk
        intro j
        by_cases hja : j = a
        · simp [removeSingletonContent, hja]
        · simp [removeSingletonContent, hja]
      · rw [ite_eq_right ha, ite_eq_right ha]

theorem singleRepeatTestThrough_lowerClusterConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} {L : ℕ}
    (htest : SatisfiesSingleRepeatTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : ℕ)
    (hcluster : ∀ (N : ℕ), N < n → ∀ (c : Fin d → ℕ) (s : ℕ),
      IsQuotientSurvivingContent c →
      clusterCoefficient σ N d c s =
        clusterCoefficient σ N d (permuteContent π c) s) :
    lowerClusterConvolutionCoefficient σ n k r =
      lowerClusterConvolutionCoefficient σ n (permuteContent π k) r := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_statistics,
    lowerClusterConvolutionCoefficient_eq_sum_statistics]
  classical
  apply Fintype.sum_equiv (lowerClusterStatisticsPermEquiv π k r)
  rintro ⟨N, h, s⟩
  simp only [lowerClusterStatisticsPermEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    boundedContentPermEquiv, Equiv.coe_fn_mk]
  rw [permuteBoundedContent_toContent,
    permuteBoundedContent_residual]
  rw [hcluster N.val N.isLt h.toContent s.val
    (boundedContent_toContent_surviving hk h)]
  rw [singleRepeatTestThrough_markedCoefficient_permute_of_surviving
    htest (Nat.le_trans (Nat.sub_le n N.val) hn)
    (BoundedContent.residual k h) π
    (boundedContent_residual_surviving hk h)]

/-- Exact degree-bounded second assertion of manuscript Lemma `lem:quotient`:
tests through host length `L` determine every surviving literal cluster
coefficient through total degree `L`. -/
theorem singleRepeatTestThrough_clusterCoefficient_permute_of_surviving
    {m : ℕ} {σ : Pattern m} {L : ℕ}
    (htest : SatisfiesSingleRepeatTestThrough σ L) (hm : 0 < m)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : ℕ) :
    clusterCoefficient σ n d k r =
      clusterCoefficient σ n d (permuteContent π k) r := by
  induction n using Nat.strong_induction_on generalizing k r with
  | h n ih =>
      rw [clusterCoefficient_eq_marked_sub_lower σ hm k r,
        clusterCoefficient_eq_marked_sub_lower σ hm
          (permuteContent π k) r]
      rw [singleRepeatTestThrough_markedCoefficient_permute_of_surviving
        htest hn k π hk r]
      rw [singleRepeatTestThrough_e1ConvolutionCoefficient_permute_of_surviving
        htest hn k π hk r]
      rw [singleRepeatTestThrough_lowerClusterConvolutionCoefficient_permute_of_surviving
        htest hn k π hk r]
      · simp
      · intro N hN c s hc
        exact ih N hN (hN.le.trans hn) c hc s

end

/-! ## Counting compatible shift tuples -/

section

/-- Actual compatible cluster start sets of fixed physical length and mark
count.  Incompatible start sets remain present in `clusterStartSets`, but are
excluded here exactly when their literal window relation has a directed
cycle. -/
noncomputable def compatibleClusterStartSets {m : ℕ} (σ : Pattern m)
    (N r : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (clusterStartSets m N r).filter fun S =>
    ∀ p : Fin N, ¬ WindowPosetLess σ S p p

theorem mem_compatibleClusterStartSets_iff
    {m N r : ℕ} (σ : Pattern m) (S : Finset ℕ) :
    S ∈ compatibleClusterStartSets σ N r ↔
      ClusterStarts m N S ∧ S.card = r ∧
        ∀ p : Fin N, ¬ WindowPosetLess σ S p p := by
  classical
  simp only [compatibleClusterStartSets, Finset.mem_filter,
    mem_clusterStartSets_iff]
  tauto

/-- Literal compatibility is equivalent to the existence of a real word on
the canonical `N`-letter alphabet satisfying every prescribed occurrence.
This binds the acyclicity filter to the manuscript's consistency notion. -/
theorem compatibleClusterStartSet_iff_exists_word
    {m N : ℕ} (σ : Pattern m) {S : Finset ℕ}
    (hstarts : ClusterStarts m N S) :
    (∀ p : Fin N, ¬ WindowPosetLess σ S p p) ↔
      ∃ w : Word N N, ∀ i ∈ S, OccurrenceAt σ w i := by
  constructor
  · intro hirr
    let w := windowChainRankWord σ S hirr
    refine ⟨w, ?_⟩
    exact strict_labeling_selected_occurrences σ S w
      hstarts.2.2.2.1 (windowChainRankWord_strict_labeling σ S hirr)
  · rintro ⟨w, hocc⟩ p hcycle
    have hlabel : IsStrictWindowLabeling σ S w :=
      selected_occurrences_strict_labeling σ S w hocc
    exact windowPosetLess_irrefl_of_labeling σ S w hlabel p hcycle

/-- The compatibility filter is also exactly the paper's successive
suffix/prefix overlap test on the canonically extracted physical gaps. -/
theorem compatibleClusterStartSet_iff_successiveShifts
    {m N : ℕ} (σ : Pattern m) {S : Finset ℕ}
    (hstarts : ClusterStarts m N S) :
    (∀ p : Fin N, ¬ WindowPosetLess σ S p p) ↔
      ∀ shift ∈ clusterSuccessiveShifts S,
        SuffixPrefixOrderAgrees σ shift := by
  rw [compatibleClusterStartSet_iff_exists_word σ hstarts]
  exact (clusterStarts_suffixPrefixAgreements_iff_exists_word
    σ hstarts).symm

/-- Every compatible physical cluster contributes exactly `e_N`. -/
theorem IsChainPattern.strictWindowLabelContentCount_cluster_eq_elementary
    {m N d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p)
    (k : Fin d → ℕ) :
    strictWindowLabelContentCount σ S N d k =
      elementaryContentCoefficient N k := by
  exact strictWindowLabelContentCount_eq_elementary σ S hirr
    (hchain hstarts hirr) k

/-- Every incompatible physical cluster contributes zero, with the directed
cycle retained as an explicit witness. -/
theorem strictWindowLabelContentCount_cluster_eq_zero_of_cycle
    {m N d : ℕ} (σ : Pattern m) {S : Finset ℕ}
    (hstarts : ClusterStarts m N S) (p : Fin N)
    (hp : WindowPosetLess σ S p p) (k : Fin d → ℕ) :
    strictWindowLabelContentCount σ S N d k = 0 := by
  have hzero := selectedConstraintContentCount_eq_zero_of_cycle
    σ S k hstarts.2.2.2.1 p hp
  exact (selectedConstraintContentCount_eq_strictWindowLabelContentCount
    σ S k hstarts.2.2.2.1).symm.trans hzero

/-- Coefficient of the literal cluster series at `(N,r,k)`: the number of
compatible physical start sets times the coefficient of `e_N`.  Repeated
shift values and different physical start sets remain distinct. -/
theorem IsChainPattern.clusterCoefficient_eq_compatibleCount_mul_elementary
    {m N d r : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r =
      (compatibleClusterStartSets σ N r).card *
        elementaryContentCoefficient N k := by
  classical
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount]
  calc
    (∑ S ∈ clusterStartSets m N r,
        strictWindowLabelContentCount σ S N d k) =
        ∑ S ∈ compatibleClusterStartSets σ N r,
          strictWindowLabelContentCount σ S N d k := by
      symm
      apply Finset.sum_subset
        (by
          intro S hS
          exact (Finset.mem_filter.mp hS).1)
      intro S hS hnot
      have hstarts := (mem_clusterStartSets_iff S).mp hS
      have hcycle : ¬ ∀ p : Fin N, ¬ WindowPosetLess σ S p p := by
        intro hirr
        apply hnot
        exact Finset.mem_filter.mpr ⟨hS, hirr⟩
      push Not at hcycle
      rcases hcycle with ⟨p, hp⟩
      exact strictWindowLabelContentCount_cluster_eq_zero_of_cycle
        σ hstarts.1 p hp k
    _ = ∑ S ∈ compatibleClusterStartSets σ N r,
          elementaryContentCoefficient N k := by
      apply Finset.sum_congr rfl
      intro S hS
      have hmem := (mem_compatibleClusterStartSets_iff σ S).mp hS
      exact hchain.strictWindowLabelContentCount_cluster_eq_elementary
        hmem.1 hmem.2.2 k
    _ = (compatibleClusterStartSets σ N r).card *
          elementaryContentCoefficient N k := by
      simp

/-- A positive shift sequence inserts one genuinely new physical start at
each step.  This retains repeated shift *values* while proving that their
occurrences are distinct. -/
theorem card_extendSuccessiveStarts_of_positive
    (S : Finset ℕ) (last : ℕ) (shifts : List ℕ)
    (hS : ∀ i ∈ S, i ≤ last)
    (hpos : ∀ shift ∈ shifts, 0 < shift) :
    (extendSuccessiveStarts S last shifts).card =
      S.card + shifts.length := by
  induction shifts generalizing S last with
  | nil => simp [extendSuccessiveStarts]
  | cons shift shifts ih =>
      have hshift : 0 < shift := hpos shift (by simp)
      have hnot : last + shift ∉ S := by
        intro hmem
        have := hS (last + shift) hmem
        omega
      have htailPos : ∀ s ∈ shifts, 0 < s := by
        intro s hs
        exact hpos s (by simp [hs])
      have hnext : ∀ i ∈ insert (last + shift) S,
          i ≤ last + shift := by
        intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact le_rfl
        · exact le_trans (hS i hi) (by omega)
      simp only [extendSuccessiveStarts, List.length_cons]
      rw [ih (insert (last + shift) S) (last + shift) hnext htailPos]
      rw [Finset.card_insert_of_notMem hnot]
      omega

theorem card_successiveClusterStarts_of_positive (shifts : List ℕ)
    (hpos : ∀ shift ∈ shifts, 0 < shift) :
    (successiveClusterStarts shifts).card = shifts.length + 1 := by
  rw [successiveClusterStarts,
    card_extendSuccessiveStarts_of_positive {0} 0 shifts]
  · simp [Nat.add_comm]
  · intro i hi
    simpa using hi
  · exact hpos

/-- Ordered cumulative physical starts, including the initial start. -/
def cumulativeStartList : ℕ → List ℕ → List ℕ
  | last, [] => [last]
  | last, shift :: shifts =>
      last :: cumulativeStartList (last + shift) shifts

theorem extendSuccessiveStarts_eq_union_cumulativeStartList
    (S : Finset ℕ) (last : ℕ) (shifts : List ℕ) (hlast : last ∈ S) :
    extendSuccessiveStarts S last shifts =
      S ∪ (cumulativeStartList last shifts).toFinset := by
  induction shifts generalizing S last with
  | nil => simp [extendSuccessiveStarts, cumulativeStartList, hlast]
  | cons shift shifts ih =>
      simp only [extendSuccessiveStarts, cumulativeStartList,
        List.toFinset_cons]
      rw [ih (insert (last + shift) S) (last + shift)
        (Finset.mem_insert_self _ _)]
      have hnextCum : last + shift ∈
          cumulativeStartList (last + shift) shifts := by
        cases shifts <;> simp [cumulativeStartList]
      ext i
      simp only [Finset.mem_union, Finset.mem_insert,
        List.mem_toFinset]
      constructor
      · rintro ((hnext | hi) | hi)
        · exact Or.inr (Or.inr (hnext ▸ hnextCum))
        · exact Or.inl hi
        · exact Or.inr (Or.inr hi)
      · rintro (hi | hlastEq | hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inl (Or.inr (hlastEq ▸ hlast))
        · exact Or.inr hi

theorem successiveClusterStarts_eq_cumulativeStartList_toFinset
    (shifts : List ℕ) :
    successiveClusterStarts shifts =
      (cumulativeStartList 0 shifts).toFinset := by
  rw [successiveClusterStarts,
    extendSuccessiveStarts_eq_union_cumulativeStartList {0} 0 shifts]
  · ext i
    simp only [Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset]
    constructor
    · rintro (rfl | hi)
      · cases shifts <;> simp [cumulativeStartList]
      · exact hi
    · exact Or.inr
  · simp

theorem cumulativeStartList_mem_ge (last : ℕ) (shifts : List ℕ)
    {x : ℕ} (hx : x ∈ cumulativeStartList last shifts) : last ≤ x := by
  induction shifts generalizing last with
  | nil =>
      simp only [cumulativeStartList, List.mem_singleton] at hx
      subst x
      exact le_rfl
  | cons shift shifts ih =>
      simp only [cumulativeStartList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact le_trans (Nat.le_add_right last shift)
          (ih (last + shift) hx)

/-- Positive physical shifts make the cumulative start list strictly
increasing, hence retain every repeated shift occurrence as a distinct start. -/
theorem cumulativeStartList_pairwise_lt (last : ℕ) (shifts : List ℕ)
    (hpos : ∀ shift ∈ shifts, 0 < shift) :
    (cumulativeStartList last shifts).Pairwise (· < ·) := by
  induction shifts generalizing last with
  | nil => simp [cumulativeStartList]
  | cons shift shifts ih =>
      have hshift : 0 < shift := hpos shift (by simp)
      have htailPos : ∀ s ∈ shifts, 0 < s := by
        intro s hs
        exact hpos s (by simp [hs])
      rw [cumulativeStartList]
      apply List.pairwise_cons.mpr
      constructor
      · intro x hx
        have hxge := cumulativeStartList_mem_ge
          (last + shift) shifts hx
        omega
      · exact ih (last + shift) htailPos

/-- Taking adjacent differences of the ordered cumulative physical starts
recovers the original shift occurrences in their original order. -/
theorem successiveStartGaps_cumulativeStartList
    (last : ℕ) (shifts : List ℕ) :
    successiveStartGaps (cumulativeStartList last shifts) = shifts := by
  induction shifts generalizing last with
  | nil => simp [cumulativeStartList, successiveStartGaps]
  | cons shift shifts ih =>
      cases shifts with
      | nil => simp [cumulativeStartList, successiveStartGaps]
      | cons next rest =>
          simp only [cumulativeStartList, successiveStartGaps,
            Nat.add_sub_cancel_left]
          change shift :: successiveStartGaps
            (cumulativeStartList (last + shift) (next :: rest)) =
              shift :: next :: rest
          rw [ih (last + shift)]

/-- Canonical gap extraction is a left inverse to the literal cumulative-start
construction for every positive shift sequence. -/
theorem clusterSuccessiveShifts_successiveClusterStarts
    (shifts : List ℕ) (hpos : ∀ shift ∈ shifts, 0 < shift) :
    clusterSuccessiveShifts (successiveClusterStarts shifts) = shifts := by
  have hlt := cumulativeStartList_pairwise_lt 0 shifts hpos
  have hle : (cumulativeStartList 0 shifts).Pairwise (· ≤ ·) :=
    hlt.imp (fun h => Nat.le_of_lt h)
  have hsort :
      (successiveClusterStarts shifts).sort (· ≤ ·) =
        cumulativeStartList 0 shifts := by
    rw [successiveClusterStarts_eq_cumulativeStartList_toFinset]
    exact (List.toFinset_sort (r := (· ≤ ·)) hlt.nodup).mpr hle
  unfold clusterSuccessiveShifts
  rw [hsort]
  exact successiveStartGaps_cumulativeStartList 0 shifts

/-- Adjacent gaps in a nonempty ordered list are one shorter than the list. -/
theorem successiveStartGaps_length_add_one (a : ℕ) (tail : List ℕ) :
    (successiveStartGaps (a :: tail)).length + 1 =
      (a :: tail).length := by
  induction tail generalizing a with
  | nil => simp [successiveStartGaps]
  | cons b tail ih =>
      simp [successiveStartGaps, ih b]

/-- The canonical shift tuple of a literal cluster has exactly one fewer
entry than the number of marked starts. -/
theorem clusterSuccessiveShifts_length_add_one
    {m N : ℕ} {S : Finset ℕ} (hstarts : ClusterStarts m N S) :
    (clusterSuccessiveShifts S).length + 1 = S.card := by
  classical
  rw [clusterSuccessiveShifts, clusterStarts_sort_eq_zero_cons hstarts]
  rw [successiveStartGaps_length_add_one]
  simpa using Finset.card_erase_add_one hstarts.2.1

/-- All literal natural-number lists of a fixed length whose entries are below
`m`.  This finite ambient carrier is used only to enumerate the paper's actual
ordered overlap-shift tuples; the tuple itself remains a `List ℕ`, so order and
repeated shift values are retained. -/
def boundedShiftLists (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | q + 1 => (Finset.range m).biUnion fun shift =>
      (boundedShiftLists m q).image (List.cons shift)

theorem mem_boundedShiftLists_iff {m q : ℕ} (shifts : List ℕ) :
    shifts ∈ boundedShiftLists m q ↔
      shifts.length = q ∧ ∀ shift ∈ shifts, shift < m := by
  induction q generalizing shifts with
  | zero =>
      cases shifts <;> simp [boundedShiftLists]
  | succ q ih =>
      cases shifts with
      | nil => simp [boundedShiftLists]
      | cons shift shifts =>
          simp [boundedShiftLists, ih, and_left_comm, and_assoc]

/-- The finite literal carrier in manuscript equation `eq:cNr`: ordered
tuples of `r-1` compatible overlap shifts with total physical length `N`.
The condition `1 ≤ r` is explicit, preserving the manuscript's `r ≥ 1`
boundary rather than identifying the empty tuples for `r=0` and `r=1`. -/
noncomputable def overlapShiftTuples {m : ℕ} (σ : Pattern m)
    (N r : ℕ) : Finset (List ℕ) := by
  classical
  exact (boundedShiftLists m (r - 1)).filter fun shifts =>
    1 ≤ r ∧
      (∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) ∧
      m + shifts.sum = N

theorem mem_overlapShiftTuples_iff {m N r : ℕ} (σ : Pattern m)
    (shifts : List ℕ) :
    shifts ∈ overlapShiftTuples σ N r ↔
      1 ≤ r ∧ shifts.length = r - 1 ∧
        (∀ shift ∈ shifts, IsCompatibleOverlapShift σ shift) ∧
        m + shifts.sum = N := by
  classical
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hbounded, hr, hcompat, hsum⟩
    exact ⟨hr, (mem_boundedShiftLists_iff shifts).mp hbounded |>.1,
      hcompat, hsum⟩
  · rintro ⟨hr, hlen, hcompat, hsum⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_boundedShiftLists_iff shifts).mpr ⟨hlen, ?_⟩,
      hr, hcompat, hsum⟩
    intro shift hshift
    exact (hcompat shift hshift).2.1

/-- The manuscript's integer `c_{N,r}` as the cardinality of its actual
finite ordered overlap-shift tuple carrier. -/
noncomputable def cNr {m : ℕ} (σ : Pattern m) (N r : ℕ) : ℕ :=
  (overlapShiftTuples σ N r).card

/-- The paper's statement that a shift tuple specifies its physical marked
starts uniquely, strengthened to equality of the two literal finite carriers.
No quotient by a cluster-poset isomorphism is used. -/
theorem image_successiveClusterStarts_overlapShiftTuples
    {m N r : ℕ} (σ : Pattern m) :
    (overlapShiftTuples σ N r).image successiveClusterStarts =
      compatibleClusterStartSets σ N r := by
  classical
  ext S
  constructor
  · intro hS
    rcases Finset.mem_image.mp hS with ⟨shifts, htuple, rfl⟩
    rcases (mem_overlapShiftTuples_iff σ shifts).mp htuple with
      ⟨hr, hlen, hcompat, hsum⟩
    have hstarts : ClusterStarts m N (successiveClusterStarts shifts) := by
      simpa [hsum] using
        successiveClusterStarts_clusterStarts σ shifts hcompat
    have hcard := card_successiveClusterStarts_of_positive shifts
      (fun shift hshift => (hcompat shift hshift).1)
    apply (mem_compatibleClusterStartSets_iff σ _).mpr
    refine ⟨hstarts, ?_, ?_⟩
    · omega
    · exact compatibleOverlapShiftSequence_windowPosetLess_irrefl
        (n := N) σ shifts hcompat
  · intro hS
    rcases (mem_compatibleClusterStartSets_iff σ S).mp hS with
      ⟨hstarts, hcard, hirr⟩
    let shifts := clusterSuccessiveShifts S
    have hr : 1 ≤ r := by
      have hzero : 0 ∈ S := hstarts.2.1
      have hpositive : 0 < S.card := Finset.card_pos.mpr ⟨0, hzero⟩
      omega
    have hlenAdd := clusterSuccessiveShifts_length_add_one hstarts
    have hlen : shifts.length = r - 1 := by
      dsimp only [shifts]
      omega
    have hagrees : ∀ shift ∈ shifts,
        SuffixPrefixOrderAgrees σ shift := by
      dsimp only [shifts]
      exact (compatibleClusterStartSet_iff_successiveShifts
        σ hstarts).mp hirr
    have hproper := clusterSuccessiveShifts_proper hstarts
    have hcompat : ∀ shift ∈ shifts,
        IsCompatibleOverlapShift σ shift := by
      intro shift hshift
      exact ⟨(hproper shift hshift).1, hagrees shift hshift⟩
    have hsum : m + shifts.sum = N := by
      dsimp only [shifts]
      exact clusterSuccessiveShifts_sum hstarts
    apply Finset.mem_image.mpr
    refine ⟨shifts, (mem_overlapShiftTuples_iff σ shifts).mpr
      ⟨hr, hlen, hcompat, hsum⟩, ?_⟩
    dsimp only [shifts]
    exact successiveClusterStarts_clusterSuccessiveShifts hstarts

/-- Distinct paper shift tuples give distinct literal physical start sets. -/
theorem successiveClusterStarts_injectiveOn_overlapShiftTuples
    {m N r : ℕ} (σ : Pattern m) :
    Set.InjOn successiveClusterStarts (overlapShiftTuples σ N r) := by
  intro shifts hshifts shifts' hshifts' heq
  have hcompat := (mem_overlapShiftTuples_iff σ shifts).mp hshifts |>.2.2.1
  have hcompat' := (mem_overlapShiftTuples_iff σ shifts').mp hshifts' |>.2.2.1
  calc
    shifts = clusterSuccessiveShifts (successiveClusterStarts shifts) :=
      (clusterSuccessiveShifts_successiveClusterStarts shifts
        (fun shift hshift => (hcompat shift hshift).1)).symm
    _ = clusterSuccessiveShifts (successiveClusterStarts shifts') := by
      rw [heq]
    _ = shifts' := clusterSuccessiveShifts_successiveClusterStarts shifts'
      (fun shift hshift => (hcompat' shift hshift).1)

/-- Exact identification of the paper's tuple number with the number of
compatible physical cluster start sets of length `N` and mark count `r`. -/
theorem cNr_eq_compatibleClusterStartSets_card
    {m N r : ℕ} (σ : Pattern m) :
    cNr σ N r = (compatibleClusterStartSets σ N r).card := by
  rw [cNr, ← image_successiveClusterStarts_overlapShiftTuples σ]
  exact (Finset.card_image_of_injOn
    (successiveClusterStarts_injectiveOn_overlapShiftTuples σ)).symm

/-- The empty tuple is the unique one-mark cluster at the pattern length, as
specified explicitly after manuscript equation `eq:cNr`. -/
theorem cNr_patternLength_oneMark {m : ℕ} (σ : Pattern m) :
    cNr σ m 1 = 1 := by
  have hcarrier : overlapShiftTuples σ m 1 = {[]} := by
    apply Finset.ext
    intro shifts
    constructor
    · intro htuple
      have hlen := (mem_overlapShiftTuples_iff σ shifts).mp htuple |>.2.1
      apply Finset.mem_singleton.mpr
      exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
    · intro hsingleton
      have hnil := Finset.mem_singleton.mp hsingleton
      subst shifts
      exact (mem_overlapShiftTuples_iff σ []).mpr (by simp)
  rw [cNr, hcarrier]
  simp

/-- There are no zero-mark cluster tuples; this is the formal `r ≥ 1`
boundary in the definition of `c_{N,r}`. -/
theorem cNr_zeroMarks {m N : ℕ} (σ : Pattern m) :
    cNr σ N 0 = 0 := by
  have hcarrier : overlapShiftTuples σ N 0 = ∅ := by
    ext shifts
    rw [mem_overlapShiftTuples_iff]
    simp
  rw [cNr, hcarrier]
  simp

/-- The exact coefficient form of manuscript Proposition `prop:generating`:
the degree-`N`, mark-`r`, content-`k` cluster coefficient is the paper's
literal tuple count `c_{N,r}` times the coefficient of `e_N`. -/
theorem IsChainPattern.clusterCoefficient_eq_cNr_mul_elementary
    {m N d r : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r =
      cNr σ N r * elementaryContentCoefficient N k := by
  rw [hchain.clusterCoefficient_eq_compatibleCount_mul_elementary]
  rw [cNr_eq_compatibleClusterStartSets_card]

theorem list_length_le_sum_of_positive (shifts : List ℕ)
    (hpos : ∀ shift ∈ shifts, 0 < shift) :
    shifts.length ≤ shifts.sum := by
  induction shifts with
  | nil => simp
  | cons shift shifts ih =>
      have hs : 0 < shift := hpos shift (by simp)
      have htail : ∀ s ∈ shifts, 0 < s := by
        intro s hsMem
        exact hpos s (by simp [hsMem])
      have := ih htail
      simp only [List.length_cons, List.sum_cons]
      omega

/-- The manuscript's first finiteness bound: because every overlap shift is
positive, a cluster of physical length `N` has at most `N-m+1` marks. -/
theorem clusterStarts_card_le_length_sub_add_one
    {m N : ℕ} {S : Finset ℕ} (hstarts : ClusterStarts m N S) :
    S.card ≤ N - m + 1 := by
  have hproper := clusterSuccessiveShifts_proper hstarts
  have hlen := clusterSuccessiveShifts_length_add_one hstarts
  have hsum := clusterSuccessiveShifts_sum hstarts
  have hle := list_length_le_sum_of_positive
    (clusterSuccessiveShifts S) (fun shift hshift =>
      (hproper shift hshift).1)
  omega

/-- A cluster cannot have physical length below the pattern length. -/
theorem cNr_eq_zero_of_length_lt_pattern
    {m N r : ℕ} (σ : Pattern m) (h : N < m) :
    cNr σ N r = 0 := by
  rw [cNr_eq_compatibleClusterStartSets_card]
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  have hstarts := (mem_compatibleClusterStartSets_iff σ S).mp hS |>.1
  have hmN : m ≤ N := hstarts.1
  omega

/-- The first finiteness statement in `prop:generating`: positive shifts force
`c_{N,r}=0` once `r` exceeds `N-m+1`. -/
theorem cNr_eq_zero_of_markCount_gt_lengthBound
    {m N r : ℕ} (σ : Pattern m) (h : N - m + 1 < r) :
    cNr σ N r = 0 := by
  rw [cNr_eq_compatibleClusterStartSets_card]
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  rcases (mem_compatibleClusterStartSets_iff σ S).mp hS with
    ⟨hstarts, hcard, _⟩
  have hbound := clusterStarts_card_le_length_sub_add_one hstarts
  omega

/-- The coefficient of `e_N` vanishes on a `d`-letter alphabet when `N>d`. -/
theorem elementaryContentCoefficient_eq_zero_of_alphabet_lt
    {N d : ℕ} (h : d < N) (k : Fin d → ℕ) :
    elementaryContentCoefficient N k = 0 := by
  unfold elementaryContentCoefficient
  rw [ite_eq_right]
  rintro ⟨A, hcard, hk⟩
  have hle : A.card ≤ d := by simpa using Finset.card_le_univ A
  omega

/-- The manuscript's second finiteness bound: every degree-`N` cluster
coefficient is zero on a finite alphabet of size `d<N`. -/
theorem IsChainPattern.clusterCoefficient_eq_zero_of_alphabet_lt
    {m N d r : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (h : d < N) (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r = 0 := by
  rw [hchain.clusterCoefficient_eq_compatibleCount_mul_elementary]
  rw [elementaryContentCoefficient_eq_zero_of_alphabet_lt h k]
  simp

end

/-! ### Generating function for chain patterns -/

section

/-- The coefficient of the manuscript cluster term
`c_{N,r} (u-1)^r e_N` at a fixed finite-alphabet content monomial. -/
noncomputable def generalGFClusterTerm {m : ℕ} (σ : Pattern m)
    (N d : ℕ) (k : Fin d → ℕ) (r : ℕ) : ℕ :=
  cNr σ N r * elementaryContentCoefficient N k

/-- For a chain pattern, the literal cluster coefficient is exactly the
corresponding term in the manuscript's double sum. -/
theorem IsChainPattern.clusterCoefficient_eq_generalGFClusterTerm
    {m N d r : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r = generalGFClusterTerm σ N d k r := by
  exact hchain.clusterCoefficient_eq_cNr_mul_elementary k

/-- Exact degreewise finite-carrier form of
`F = 1 + (e_1 + C)F`, equivalently manuscript equation `eq:generalGF`.
The final summand contains only strictly shorter literal cluster heads, so this
is a well-founded triangular recurrence in the physical host length. -/
theorem IsChainPattern.markedCoefficient_generalGF_degreewise
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) +
      e1ConvolutionCoefficient σ n k r +
      generalGFClusterTerm σ n d k r +
      lowerClusterConvolutionCoefficient σ n k r := by
  rw [markedCoefficient_cluster_triangular_recurrence σ hm]
  rw [hchain.clusterCoefficient_eq_generalGFClusterTerm]

/-- Coefficientwise inverse extraction of the manuscript's cluster term from
the marked-word series, retaining the same literal lower-length convolution. -/
theorem IsChainPattern.generalGFClusterTerm_eq_marked_sub_lower
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (k : Fin d → ℕ) (r : ℕ) :
    generalGFClusterTerm σ n d k r =
      markedCoefficient (n := n) σ k r -
        (if n = 0 ∧ (∀ j, k j = 0) ∧ r = 0 then 1 else 0) -
        e1ConvolutionCoefficient σ n k r -
        lowerClusterConvolutionCoefficient σ n k r := by
  rw [← hchain.clusterCoefficient_eq_generalGFClusterTerm]
  exact clusterCoefficient_eq_marked_sub_lower σ hm k r

theorem generalGFClusterTerm_eq_zero_of_length_lt_pattern
    {m N d r : ℕ} (σ : Pattern m) (h : N < m) (k : Fin d → ℕ) :
    generalGFClusterTerm σ N d k r = 0 := by
  rw [generalGFClusterTerm, cNr_eq_zero_of_length_lt_pattern σ h]
  simp

theorem generalGFClusterTerm_eq_zero_of_zeroMarks
    {m N d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    generalGFClusterTerm σ N d k 0 = 0 := by
  rw [generalGFClusterTerm, cNr_zeroMarks]
  simp

theorem generalGFClusterTerm_eq_zero_of_markCount_gt_lengthBound
    {m N d r : ℕ} (σ : Pattern m) (h : N - m + 1 < r)
    (k : Fin d → ℕ) :
    generalGFClusterTerm σ N d k r = 0 := by
  rw [generalGFClusterTerm,
    cNr_eq_zero_of_markCount_gt_lengthBound σ h]
  simp

theorem generalGFClusterTerm_eq_zero_of_alphabet_lt
    {m N d r : ℕ} (σ : Pattern m) (h : d < N)
    (k : Fin d → ℕ) :
    generalGFClusterTerm σ N d k r = 0 := by
  rw [generalGFClusterTerm,
    elementaryContentCoefficient_eq_zero_of_alphabet_lt h k]
  simp

/-- Formal finite-support certificate for the double sum in
`eq:generalGF`: on a fixed `d`-letter alphabet, every nonzero coefficient lies
in the finite rectangle `m ≤ N ≤ d`, `1 ≤ r ≤ N-m+1`. -/
theorem generalGFClusterTerm_nonzero_bounds
    {m N d r : ℕ} (σ : Pattern m) (k : Fin d → ℕ)
    (hterm : generalGFClusterTerm σ N d k r ≠ 0) :
    m ≤ N ∧ N ≤ d ∧ 1 ≤ r ∧ r ≤ N - m + 1 := by
  constructor
  · by_contra h
    exact hterm (generalGFClusterTerm_eq_zero_of_length_lt_pattern
      σ (by omega) k)
  constructor
  · by_contra h
    exact hterm (generalGFClusterTerm_eq_zero_of_alphabet_lt
      σ (by omega) k)
  constructor
  · by_contra h
    have hr : r = 0 := by omega
    subst r
    exact hterm (generalGFClusterTerm_eq_zero_of_zeroMarks σ k)
  · by_contra h
    exact hterm (generalGFClusterTerm_eq_zero_of_markCount_gt_lengthBound
      σ (by omega) k)

end

/-! ## Equidistribution for chain patterns -/

section

/-- Equality of the manuscript overlap-shift sets on their literal predicate.
Positivity remains part of `IsCompatibleOverlapShift`; shift zero is excluded. -/
def SameOverlapShifts {m : ℕ} (σ τ : Pattern m) : Prop :=
  ∀ shift, IsCompatibleOverlapShift σ shift ↔
    IsCompatibleOverlapShift τ shift

theorem SameOverlapShifts.refl {m : ℕ} (σ : Pattern m) :
    SameOverlapShifts σ σ := by
  intro shift
  rfl

theorem SameOverlapShifts.symm {m : ℕ} {σ τ : Pattern m}
    (h : SameOverlapShifts σ τ) : SameOverlapShifts τ σ := by
  intro shift
  exact (h shift).symm

theorem SameOverlapShifts.trans {m : ℕ} {σ τ υ : Pattern m}
    (hστ : SameOverlapShifts σ τ) (hτυ : SameOverlapShifts τ υ) :
    SameOverlapShifts σ υ := by
  intro shift
  exact (hστ shift).trans (hτυ shift)

/-- On an actual cluster carrier, equality of proper overlap shifts transfers
acyclic compatibility through the canonical successive physical gaps. -/
theorem windowPosetIrrefl_of_sameOverlapShifts
    {m N : ℕ} {σ τ : Pattern m} (hSame : SameOverlapShifts σ τ)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    ∀ p : Fin N, ¬ WindowPosetLess τ S p p := by
  have hagreeσ : ∀ shift ∈ clusterSuccessiveShifts S,
      SuffixPrefixOrderAgrees σ shift :=
    (compatibleClusterStartSet_iff_successiveShifts σ hstarts).mp hirr
  apply (compatibleClusterStartSet_iff_successiveShifts τ hstarts).mpr
  intro shift hshift
  have hpositive : 0 < shift :=
    (clusterSuccessiveShifts_proper hstarts shift hshift).1
  have hcompatibleσ : IsCompatibleOverlapShift σ shift :=
    ⟨hpositive, hagreeσ shift hshift⟩
  exact ((hSame shift).mp hcompatibleσ).2

/-- The canonical rank word for `τ`, embedded in the original alphabet. The
alphabet bound is derived from the original literal `σ`-factor word. -/
noncomputable def transferredClusterWord
    {m N d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ)
    (starts : Finset ℕ) (hstarts : ClusterStarts m N starts)
    (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) : Word N d := by
  have hlabelσ : IsStrictWindowLabeling σ starts word :=
    selected_occurrences_strict_labeling σ starts word hocc
  have hirrσ : ∀ p : Fin N, ¬ WindowPosetLess σ starts p p := by
    intro p hp
    exact windowPosetLess_irrefl_of_labeling σ starts word hlabelσ p hp
  have hNle : N ≤ d :=
    strictWindowLabeling_length_le_alphabet σ starts word
      (hchainσ hstarts hirrσ) hlabelσ
  have hirrτ : ∀ p : Fin N, ¬ WindowPosetLess τ starts p p :=
    windowPosetIrrefl_of_sameOverlapShifts hSame hstarts hirrσ
  exact fun p => Fin.castLE hNle (windowChainRankWord τ starts hirrτ p)

theorem transferredClusterWord_strict_labeling
    {m N d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ)
    (starts : Finset ℕ) (hstarts : ClusterStarts m N starts)
    (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) :
    IsStrictWindowLabeling τ starts
      (transferredClusterWord hchainσ hSame starts hstarts word hocc) := by
  have hlabelσ : IsStrictWindowLabeling σ starts word :=
    selected_occurrences_strict_labeling σ starts word hocc
  have hirrσ : ∀ p : Fin N, ¬ WindowPosetLess σ starts p p := by
    intro p hp
    exact windowPosetLess_irrefl_of_labeling σ starts word hlabelσ p hp
  have hNle : N ≤ d :=
    strictWindowLabeling_length_le_alphabet σ starts word
      (hchainσ hstarts hirrσ) hlabelσ
  have hirrτ : ∀ p : Fin N, ¬ WindowPosetLess τ starts p p :=
    windowPosetIrrefl_of_sameOverlapShifts hSame hstarts hirrσ
  intro p q hpq
  change Fin.castLE hNle (windowChainRankWord τ starts hirrτ p) <
    Fin.castLE hNle (windowChainRankWord τ starts hirrτ q)
  exact (Fin.castLE_lt_castLE_iff hNle).mpr
    (windowChainRankWord_strict_labeling τ starts hirrτ p q hpq)

theorem transferredClusterWord_selected_occurs
    {m N d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ)
    (starts : Finset ℕ) (hstarts : ClusterStarts m N starts)
    (word : Word N d)
    (hocc : ∀ i ∈ starts, OccurrenceAt σ word i) :
    ∀ i ∈ starts, OccurrenceAt τ
      (transferredClusterWord hchainσ hSame starts hstarts word hocc) i := by
  exact strict_labeling_selected_occurrences τ starts
    (transferredClusterWord hchainσ hSame starts hstarts word hocc)
    hstarts.2.2.2.1
    (transferredClusterWord_strict_labeling
      hchainσ hSame starts hstarts word hocc)

/-- Transfer one literal local factor. Singletons retain their actual letter;
clusters retain exact length and physical local selected-start finset. -/
noncomputable def transferLocalFactor
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ) :
    LocalFactor d σ → LocalFactor d τ
  | .singleton letter => .singleton letter
  | .cluster N starts hstarts word hocc =>
      .cluster N starts hstarts
        (transferredClusterWord hchainσ hSame
          starts hstarts word hocc)
        (transferredClusterWord_selected_occurs
          hchainσ hSame starts hstarts word hocc)

@[simp] theorem transferLocalFactor_length
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ) (F : LocalFactor d σ) :
    (transferLocalFactor hchainσ hSame F).length = F.length := by
  cases F <;> rfl

@[simp] theorem transferLocalFactor_selected
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ)
    (hSame : SameOverlapShifts σ τ) (F : LocalFactor d σ) :
    (transferLocalFactor hchainσ hSame F).selected = F.selected := by
  cases F <;> rfl

/-- Pointwise transfer of the literal left-to-right factor list. List order and
factor multiplicity are retained by `List.map`. -/
noncomputable def transferLocalFactorSequence
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hSame : SameOverlapShifts σ τ)
    (Fs : List (LocalFactor d σ)) : List (LocalFactor d τ) :=
  Fs.map (transferLocalFactor hchainσ hSame)

theorem transferLocalFactorSequence_lengths
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hSame : SameOverlapShifts σ τ)
    (Fs : List (LocalFactor d σ)) :
    (transferLocalFactorSequence hchainσ hSame Fs).map LocalFactor.length =
      Fs.map LocalFactor.length := by
  unfold transferLocalFactorSequence
  rw [List.map_map]
  apply List.map_congr_left
  intro F hF
  exact transferLocalFactor_length hchainσ hSame F

theorem transferLocalFactorSequence_selected
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hSame : SameOverlapShifts σ τ)
    (Fs : List (LocalFactor d σ)) :
    localFactorSequenceSelected
        (transferLocalFactorSequence hchainσ hSame Fs) =
      localFactorSequenceSelected Fs := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      change localFactorSequenceSelected
          (Fs.map (transferLocalFactor hchainσ hSame)) =
        localFactorSequenceSelected Fs at ih
      simp only [transferLocalFactorSequence, List.map_cons,
        localFactorSequenceSelected]
      rw [transferLocalFactor_selected hchainσ hSame F, ih,
        transferLocalFactor_length hchainσ hSame F]

theorem transferLocalFactorSequence_fold_length
    {m d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hSame : SameOverlapShifts σ τ)
    (Fs : List (LocalFactor d σ)) :
    (localFactorSequenceFold
        (transferLocalFactorSequence hchainσ hSame Fs)).1 =
      (localFactorSequenceFold Fs).1 := by
  rw [localFactorSequenceFold_length, localFactorSequenceFold_length]
  rw [transferLocalFactorSequence_lengths hchainσ hSame Fs]

/-- Any literal word realizing prescribed starts for `σ` gives a literal word
of the same physical length and alphabet realizing the same starts for `τ`.
The construction extracts and transfers the paper's actual local factors. -/
theorem exists_selected_word_of_sameOverlapShifts
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hSame : SameOverlapShifts σ τ)
    (hm : 0 < m) (S : Finset ℕ)
    (hex : ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt σ w i) :
    ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt τ w i := by
  rcases hex with ⟨w, hw⟩
  let M : MarkedWord m n d := ⟨σ, w, S, by
    intro i hi
    exact (mem_occurrenceStarts_iff σ w).mpr (hw i hi)⟩
  let Fs := extractedLocalFactors M hm
  let Gs := transferLocalFactorSequence hchainσ hSame Fs
  have hlenFs : (localFactorSequenceFold Fs).1 = n := by
    exact extractedLocalFactors_fold_length_eq_host M hm
  have hlenGs : (localFactorSequenceFold Gs).1 = n := by
    calc
      (localFactorSequenceFold Gs).1 =
          (localFactorSequenceFold Fs).1 := by
        exact transferLocalFactorSequence_fold_length hchainσ hSame Fs
      _ = n := hlenFs
  have hselectedFs : localFactorSequenceSelected Fs = S := by
    exact (marked_decomposition_roundTrip_all M hm).2.2
  have hselectedGs : localFactorSequenceSelected Gs = S := by
    calc
      localFactorSequenceSelected Gs =
          localFactorSequenceSelected Fs :=
        transferLocalFactorSequence_selected hchainσ hSame Fs
      _ = S := hselectedFs
  let wτ : Word n d := fun p =>
    (localFactorSequenceFold Gs).2 ⟨p.val, by
      rw [hlenGs]
      exact p.isLt⟩
  refine ⟨wτ, ?_⟩
  intro i hi
  have hiGs : i ∈ localFactorSequenceSelected Gs := by
    rw [hselectedGs]
    exact hi
  have hoccGs := localFactorSequenceSelected_occurs Gs i hiGs
  refine ⟨by simpa [hlenGs] using hoccGs.1, ?_⟩
  intro x y
  simpa [wτ] using hoccGs.2 x y

/-- Symmetric existence form used by the prescribed-position coefficient
comparison. Both directions are proved by the same literal factor transport. -/
theorem exists_selected_word_iff_of_sameOverlapShifts
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m) (S : Finset ℕ) :
    (∃ w : Word n d, ∀ i ∈ S, OccurrenceAt σ w i) ↔
      ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt τ w i := by
  constructor
  · exact exists_selected_word_of_sameOverlapShifts hchainσ hSame hm S
  · exact exists_selected_word_of_sameOverlapShifts hchainτ hSame.symm hm S

/-- Forward `eq:product` comparison in `cor:equivalence`: the same literal
overlap shifts make the same prescribed physical start set realizable, and in
the realizable branch both coefficients are the identical elementary product. -/
theorem selectedConstraintContentCount_eq_of_sameOverlapShifts
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m)
    (S : Finset ℕ) (k : Fin d → ℕ) :
    selectedConstraintContentCount σ S n d k =
      selectedConstraintContentCount τ S n d k := by
  classical
  have hexIff := exists_selected_word_iff_of_sameOverlapShifts
    (n := n) (d := d) hchainσ hchainτ hSame hm S
  by_cases hexσ : ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt σ w i
  · rcases hexσ with ⟨wσ, hwσ⟩
    rcases hexIff.mp ⟨wσ, hwσ⟩ with ⟨wτ, hwτ⟩
    rw [hchainσ.selectedConstraintContentCount_eq_prescribed
      hm S wσ hwσ k]
    rw [hchainτ.selectedConstraintContentCount_eq_prescribed
      hm S wτ hwτ k]
  · have hexτ : ¬ ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt τ w i := by
      intro h
      exact hexσ (hexIff.mpr h)
    have hemptyσ : selectedConstraintWords σ S n d = ∅ := by
      ext w
      constructor
      · intro hw
        have hconstraints : ∀ i ∈ S, OccurrenceAt σ w i := by
          simpa [selectedConstraintWords] using hw
        exact (hexσ ⟨w, hconstraints⟩).elim
      · intro hw
        simp at hw
    have hemptyτ : selectedConstraintWords τ S n d = ∅ := by
      ext w
      constructor
      · intro hw
        have hconstraints : ∀ i ∈ S, OccurrenceAt τ w i := by
          simpa [selectedConstraintWords] using hw
        exact (hexτ ⟨w, hconstraints⟩).elim
      · intro hw
        simp at hw
    simp [selectedConstraintContentCount, hemptyσ, hemptyτ]

/-- Forward exact-position implication of `cor:equivalence`, on the literal
finite set `T` of occurrence starts and each fixed content vector. -/
theorem exactOccurrenceContentCount_eq_of_sameOverlapShifts
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m)
    (T : Finset ℕ) (hT : T ⊆ availableStarts n m)
    (k : Fin d → ℕ) :
    exactOccurrenceContentCount σ T n d k =
      exactOccurrenceContentCount τ T n d k := by
  apply Int.ofNat_inj.mp
  rw [exactOccurrenceContentCount_inclusionExclusion σ T hT k]
  rw [exactOccurrenceContentCount_inclusionExclusion τ T hT k]
  apply Finset.sum_congr rfl
  intro U hU
  rw [selectedConstraintContentCount_eq_of_sameOverlapShifts
    hchainσ hchainτ hSame hm (T ∪ U) k]

/-- Forward occurrence-count implication of `cor:equivalence`, obtained by
summing the already identified literal exact-position fibers. -/
theorem occurrenceContentCount_eq_of_sameOverlapShifts
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m)
    (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount σ n d k s =
      occurrenceContentCount τ n d k s := by
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  exact exactOccurrenceContentCount_eq_of_sameOverlapShifts
    hchainσ hchainτ hSame hm T (Finset.mem_powersetCard.mp hT).1 k

/-- Cross-pattern marked inverse input: equality of every occurrence-count
fiber at fixed `(n,d,k)` gives equality of every marked coefficient. -/
theorem markedCoefficient_eq_of_crossOccurrenceContentCount_eq
    {m n d : ℕ} (σ τ : Pattern m) (k : Fin d → ℕ)
    (hcount : ∀ s,
      occurrenceContentCount σ n d k s =
        occurrenceContentCount τ n d k s)
    (r : ℕ) :
    markedCoefficient (n := n) σ k r =
      markedCoefficient (n := n) τ k r := by
  rw [markedCoefficient_eq_sum_occurrenceContentCount_choose]
  rw [markedCoefficient_eq_sum_occurrenceContentCount_choose]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hcount s]

/-- The singleton-headed convolution is pattern-independent once all marked
coefficients at the relevant shorter physical length agree. -/
theorem e1ConvolutionCoefficient_eq_of_crossMarkedCoefficient_eq
    {m n d : ℕ} (σ τ : Pattern m) (k : Fin d → ℕ) (r : ℕ)
    (hmarked : ∀ (N : ℕ) (c : Fin d → ℕ) (s : ℕ),
      markedCoefficient (n := N) σ c s =
        markedCoefficient (n := N) τ c s) :
    e1ConvolutionCoefficient σ n k r =
      e1ConvolutionCoefficient τ n k r := by
  cases n with
  | zero => rfl
  | succ N =>
      simp only [e1ConvolutionCoefficient]
      apply Fintype.sum_congr
      intro a
      by_cases ha : 0 < k a
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact hmarked N (removeSingletonContent k a) r
      · rw [ite_eq_right ha, ite_eq_right ha]

/-- Coefficientwise uniqueness of the manuscript marked inverse across two
patterns. The induction uses the grouped literal strict-lower cluster carrier;
no abstract power-series inverse or coefficient oracle is inserted. -/
theorem clusterCoefficient_eq_of_allOccurrenceContentCounts
    {m : ℕ} (σ τ : Pattern m) (hm : 0 < m)
    (hcount : ∀ (n d : ℕ) (k : Fin d → ℕ) (s : ℕ),
      occurrenceContentCount σ n d k s =
        occurrenceContentCount τ n d k s) :
    ∀ (n d : ℕ) (k : Fin d → ℕ) (r : ℕ),
      clusterCoefficient σ n d k r =
        clusterCoefficient τ n d k r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro d k r
      have hmarkedAll : ∀ (N : ℕ) (c : Fin d → ℕ) (s : ℕ),
          markedCoefficient (n := N) σ c s =
            markedCoefficient (n := N) τ c s := by
        intro N c s
        exact markedCoefficient_eq_of_crossOccurrenceContentCount_eq
          σ τ c (hcount N d c) s
      have hmarked : markedCoefficient (n := n) σ k r =
          markedCoefficient (n := n) τ k r :=
        hmarkedAll n k r
      have he1 : e1ConvolutionCoefficient σ n k r =
          e1ConvolutionCoefficient τ n k r :=
        e1ConvolutionCoefficient_eq_of_crossMarkedCoefficient_eq
          σ τ k r hmarkedAll
      have hlower : lowerClusterConvolutionCoefficient σ n k r =
          lowerClusterConvolutionCoefficient τ n k r := by
        rw [lowerClusterConvolutionCoefficient_eq_sum_statistics]
        rw [lowerClusterConvolutionCoefficient_eq_sum_statistics]
        apply Fintype.sum_congr
        intro stats
        rw [ih stats.1.val stats.1.isLt d
          stats.2.1.toContent stats.2.2.val]
        rw [hmarkedAll (n - stats.1.val)
          (BoundedContent.residual k stats.2.1)
          (r - stats.2.2.val)]
      rw [clusterCoefficient_eq_marked_sub_lower σ hm k r]
      rw [clusterCoefficient_eq_marked_sub_lower τ hm k r]
      rw [hmarked, he1, hlower]

/-- The full squarefree content on an alphabet of the same size has
coefficient one in `e_N`. -/
theorem elementaryContentCoefficient_allOne (N : ℕ) :
    elementaryContentCoefficient N (allOneContent N) = 1 := by
  classical
  unfold elementaryContentCoefficient
  rw [ite_eq_left]
  refine ⟨Finset.univ, by simp, ?_⟩
  funext j
  simp [allOneContent]

/-- At physical length `m+a` and mark count two, the literal ordered tuple
carrier consists of `[a]` exactly when `a` is a proper overlap shift. -/
theorem mem_overlapShiftTuples_two_iff
    {m a : ℕ} (σ : Pattern m) (shifts : List ℕ) :
    shifts ∈ overlapShiftTuples σ (m + a) 2 ↔
      shifts = [a] ∧ IsCompatibleOverlapShift σ a := by
  constructor
  · intro htuple
    rcases (mem_overlapShiftTuples_iff σ shifts).mp htuple with
      ⟨hr, hlen, hcompat, hsum⟩
    cases shifts with
    | nil => simp at hlen
    | cons b tail =>
        cases tail with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
            have hba : b = a := by omega
            subst b
            refine ⟨rfl, hcompat a ?_⟩
            simp
        | cons c tail => simp at hlen
  · rintro ⟨rfl, hcompat⟩
    apply (mem_overlapShiftTuples_iff σ [a]).mpr
    refine ⟨by omega, by simp, ?_, by simp⟩
    intro shift hshift
    have hshiftEq : shift = a := by simpa using hshift
    subst shift
    exact hcompat

/-- The two-mark coefficient count at degree `m+a` is one exactly when `a`
belongs to the real overlap-shift set. -/
theorem cNr_two_eq_one_iff
    {m a : ℕ} (σ : Pattern m) :
    cNr σ (m + a) 2 = 1 ↔ IsCompatibleOverlapShift σ a := by
  classical
  by_cases hcompat : IsCompatibleOverlapShift σ a
  · have hcarrier : overlapShiftTuples σ (m + a) 2 = {[a]} := by
      ext shifts
      rw [mem_overlapShiftTuples_two_iff σ shifts]
      simp [hcompat]
    rw [cNr, hcarrier]
    simp [hcompat]
  · have hcarrier : overlapShiftTuples σ (m + a) 2 = ∅ := by
      ext shifts
      rw [mem_overlapShiftTuples_two_iff σ shifts]
      simp [hcompat]
    rw [cNr, hcarrier]
    simp [hcompat]

/-- Reading the chain-pattern cluster coefficient at degree `m+a`, mark degree
two and all-one content recovers membership of the shift `a`. -/
theorem IsChainPattern.clusterCoefficient_two_allOne_eq_one_iff
    {m a : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) :
    clusterCoefficient σ (m + a) (m + a)
        (allOneContent (m + a)) 2 = 1 ↔
      IsCompatibleOverlapShift σ a := by
  rw [hchain.clusterCoefficient_eq_cNr_mul_elementary]
  rw [elementaryContentCoefficient_allOne]
  simp
  exact cNr_two_eq_one_iff σ

/-- Equality of all literal cluster coefficients for two chain patterns
recovers their proper overlap-shift sets. -/
theorem sameOverlapShifts_of_clusterCoefficient_eq
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hcluster : ∀ (n d : ℕ) (k : Fin d → ℕ) (r : ℕ),
      clusterCoefficient σ n d k r =
        clusterCoefficient τ n d k r) :
    SameOverlapShifts σ τ := by
  intro a
  constructor
  · intro hσ
    have hcoeff : clusterCoefficient τ (m + a) (m + a)
        (allOneContent (m + a)) 2 = 1 := by
      rw [← hcluster (m + a) (m + a) (allOneContent (m + a)) 2]
      exact hchainσ.clusterCoefficient_two_allOne_eq_one_iff.mpr hσ
    exact hchainτ.clusterCoefficient_two_allOne_eq_one_iff.mp hcoeff
  · intro hτ
    have hcoeff : clusterCoefficient σ (m + a) (m + a)
        (allOneContent (m + a)) 2 = 1 := by
      rw [hcluster (m + a) (m + a)
        (allOneContent (m + a)) 2]
      exact hchainτ.clusterCoefficient_two_allOne_eq_one_iff.mpr hτ
    exact hchainσ.clusterCoefficient_two_allOne_eq_one_iff.mp hcoeff

/-- Converse implication in manuscript `cor:equivalence`: equality of the
occurrence-count enumerators on every fixed multiset recovers the exact
overlap-shift set via the literal marked inverse. -/
theorem sameOverlapShifts_of_allOccurrenceContentCounts
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hm : 0 < m)
    (hcount : ∀ (n d : ℕ) (k : Fin d → ℕ) (s : ℕ),
      occurrenceContentCount σ n d k s =
        occurrenceContentCount τ n d k s) :
    SameOverlapShifts σ τ := by
  apply sameOverlapShifts_of_clusterCoefficient_eq hchainσ hchainτ
  exact clusterCoefficient_eq_of_allOccurrenceContentCounts σ τ hm hcount

/-- An impossible exact physical start set has an empty literal word fiber. -/
theorem exactOccurrenceContentCount_eq_zero_of_not_subset
    {m n d : ℕ} (σ : Pattern m) (T : Finset ℕ)
    (hT : ¬ T ⊆ availableStarts n m) (k : Fin d → ℕ) :
    exactOccurrenceContentCount σ T n d k = 0 := by
  classical
  unfold exactOccurrenceContentCount
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  have hstarts : occurrenceStarts σ w = T :=
    (Finset.mem_filter.mp hw).2.2
  apply hT
  intro i hi
  have hiOcc : i ∈ occurrenceStarts σ w := by
    rw [hstarts]
    exact hi
  exact (Finset.mem_filter.mp hiOcc).1

/-- Forward exact-position equality with the full manuscript quantifier over
all finite start sets; sets outside the physical available range are zero on
both sides. -/
theorem exactOccurrenceContentCount_eq_of_sameOverlapShifts_all
    {m n d : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m)
    (T : Finset ℕ) (k : Fin d → ℕ) :
    exactOccurrenceContentCount σ T n d k =
      exactOccurrenceContentCount τ T n d k := by
  by_cases hT : T ⊆ availableStarts n m
  · exact exactOccurrenceContentCount_eq_of_sameOverlapShifts
      hchainσ hchainτ hSame hm T hT k
  · rw [exactOccurrenceContentCount_eq_zero_of_not_subset σ T hT k]
    rw [exactOccurrenceContentCount_eq_zero_of_not_subset τ T hT k]

/-- Manuscript condition that occurrence counts are equidistributed on every
fixed multiset, represented by every finite alphabet content vector. -/
def OccurrenceCountsEquidistributed
    {m : ℕ} (σ τ : Pattern m) : Prop :=
  ∀ (n d : ℕ) (k : Fin d → ℕ) (s : ℕ),
    occurrenceContentCount σ n d k s =
      occurrenceContentCount τ n d k s

/-- Manuscript condition that exact occurrence-position sets are
equidistributed on every fixed multiset, with no restriction hidden on `T`. -/
def ExactPositionSetsEquidistributed
    {m : ℕ} (σ τ : Pattern m) : Prop :=
  ∀ (n d : ℕ) (k : Fin d → ℕ) (T : Finset ℕ),
    exactOccurrenceContentCount σ T n d k =
      exactOccurrenceContentCount τ T n d k

theorem occurrenceCountsEquidistributed_of_sameOverlapShifts
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m) :
    OccurrenceCountsEquidistributed σ τ := by
  intro n d k s
  exact occurrenceContentCount_eq_of_sameOverlapShifts
    hchainσ hchainτ hSame hm k s

theorem exactPositionSetsEquidistributed_of_sameOverlapShifts
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hSame : SameOverlapShifts σ τ) (hm : 0 < m) :
    ExactPositionSetsEquidistributed σ τ := by
  intro n d k T
  exact exactOccurrenceContentCount_eq_of_sameOverlapShifts_all
    hchainσ hchainτ hSame hm T k

/-- Summing the literal exact-position fibers gives the occurrence-count
condition, with all quantifiers retained. -/
theorem occurrenceCountsEquidistributed_of_exactPositionSets
    {m : ℕ} {σ τ : Pattern m}
    (hexact : ExactPositionSetsEquidistributed σ τ) :
    OccurrenceCountsEquidistributed σ τ := by
  intro n d k s
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  rw [occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  exact hexact n d k T

/-- First full endpoint for manuscript `cor:equivalence`: overlap-shift-set
equality is equivalent to occurrence-count equidistribution on every fixed
multiset. -/
theorem sameOverlapShifts_iff_occurrenceCountsEquidistributed
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hm : 0 < m) :
    SameOverlapShifts σ τ ↔ OccurrenceCountsEquidistributed σ τ := by
  constructor
  · intro hSame
    exact occurrenceCountsEquidistributed_of_sameOverlapShifts
      hchainσ hchainτ hSame hm
  · intro hcount
    exact sameOverlapShifts_of_allOccurrenceContentCounts
      hchainσ hchainτ hm hcount

/-- Second full endpoint for manuscript `cor:equivalence`: overlap-shift-set
equality is equivalent to exact physical occurrence-position equidistribution
on every fixed multiset. Together with the preceding theorem this proves all
three manuscript conditions equivalent. -/
theorem sameOverlapShifts_iff_exactPositionSetsEquidistributed
    {m : ℕ} {σ τ : Pattern m}
    (hchainσ : IsChainPattern σ) (hchainτ : IsChainPattern τ)
    (hm : 0 < m) :
    SameOverlapShifts σ τ ↔ ExactPositionSetsEquidistributed σ τ := by
  constructor
  · intro hSame
    exact exactPositionSetsEquidistributed_of_sameOverlapShifts
      hchainσ hchainτ hSame hm
  · intro hexact
    have hcount := occurrenceCountsEquidistributed_of_exactPositionSets hexact
    exact sameOverlapShifts_of_allOccurrenceContentCounts
      hchainσ hchainτ hm hcount

end

/-! ## The nonmonotone family -/

section

def counterfamilyLeftIndex (m : ℕ) (hm : 3 ≤ m) : Fin m :=
  ⟨m - 3, by omega⟩

def counterfamilyRightIndex (m : ℕ) (hm : 3 ≤ m) : Fin m :=
  ⟨m - 2, by omega⟩

/-- Literal zero-based form of the manuscript family `σ_m`. -/
def counterfamilyPattern (m : ℕ) (hm : 3 ≤ m) : Pattern m :=
  Equiv.swap (counterfamilyLeftIndex m hm) (counterfamilyRightIndex m hm)

@[simp] theorem counterfamilyPattern_apply_left
    (m : ℕ) (hm : 3 ≤ m) :
    counterfamilyPattern m hm (counterfamilyLeftIndex m hm) =
      counterfamilyRightIndex m hm := by
  exact Equiv.swap_apply_left _ _

@[simp] theorem counterfamilyPattern_apply_right
    (m : ℕ) (hm : 3 ≤ m) :
    counterfamilyPattern m hm (counterfamilyRightIndex m hm) =
      counterfamilyLeftIndex m hm := by
  exact Equiv.swap_apply_right _ _

/-- Pointwise rank formula for the manuscript family. -/
theorem counterfamilyPattern_val
    (m : ℕ) (hm : 3 ≤ m) (p : Fin m) :
    (counterfamilyPattern m hm p).val =
      if p.val = m - 3 then m - 2
      else if p.val = m - 2 then m - 3
      else p.val := by
  by_cases hleft : p.val = m - 3
  · have hp : p = counterfamilyLeftIndex m hm := by
      apply Fin.ext
      exact hleft
    rw [ite_eq_left hleft, hp, counterfamilyPattern_apply_left]
    rfl
  · by_cases hright : p.val = m - 2
    · have hp : p = counterfamilyRightIndex m hm := by
        apply Fin.ext
        exact hright
      rw [ite_eq_right hleft, ite_eq_left hright, hp,
        counterfamilyPattern_apply_right]
      rfl
    · have hpLeft : p ≠ counterfamilyLeftIndex m hm := by
        intro hp
        apply hleft
        exact congrArg Fin.val hp
      have hpRight : p ≠ counterfamilyRightIndex m hm := by
        intro hp
        apply hright
        exact congrArg Fin.val hp
      unfold counterfamilyPattern
      rw [Equiv.swap_apply_of_ne_of_ne hpLeft hpRight]
      simp [hleft, hright]

theorem counterfamilyPattern_apply_of_ne
    (m : ℕ) (hm : 3 ≤ m) (p : Fin m)
    (hleft : p ≠ counterfamilyLeftIndex m hm)
    (hright : p ≠ counterfamilyRightIndex m hm) :
    counterfamilyPattern m hm p = p := by
  exact Equiv.swap_apply_of_ne_of_ne hleft hright

/-- Overlap length one, equivalently shift `m-1`, always agrees. -/
theorem counterfamily_lastShift_compatible
    {m : ℕ} (hm : 5 ≤ m) :
    IsCompatibleOverlapShift (counterfamilyPattern m (by omega)) (m - 1) := by
  refine ⟨by omega, by
    refine ⟨by omega, ?_⟩
    intro a b
    have hsize : m - (m - 1) = 1 := by omega
    have ha0 : a.val = 0 := by omega
    have hb0 : b.val = 0 := by omega
    have hab : a = b := Fin.ext (ha0.trans hb0.symm)
    subst b
    simp⟩

/-- Overlap length two, equivalently shift `m-2`, agrees: both the prefix and
suffix are increasing pairs. -/
theorem counterfamily_penultimateShift_compatible
    {m : ℕ} (hm : 5 ≤ m) :
    IsCompatibleOverlapShift (counterfamilyPattern m (by omega)) (m - 2) := by
  refine ⟨by omega, by
    refine ⟨by omega, ?_⟩
    intro a b
    have ha : a.val < 2 := by omega
    have hb : b.val < 2 := by omega
    have hleftOld :
        (counterfamilyPattern m (by omega)
          ⟨m - 2 + a.val, by omega⟩).val =
          if a.val = 0 then m - 3 else m - 1 := by
      by_cases ha0 : a.val = 0
      · have hp :
            (⟨m - 2 + a.val, by omega⟩ : Fin m) =
              counterfamilyRightIndex m (by omega) := by
          apply Fin.ext
          dsimp [counterfamilyRightIndex]
          omega
        rw [ite_eq_left ha0, hp, counterfamilyPattern_apply_right]
        rfl
      · have hpLeft :
            (⟨m - 2 + a.val, by omega⟩ : Fin m) ≠
              counterfamilyLeftIndex m (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [counterfamilyLeftIndex] at hv
          omega
        have hpRight :
            (⟨m - 2 + a.val, by omega⟩ : Fin m) ≠
              counterfamilyRightIndex m (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [counterfamilyRightIndex] at hv
          omega
        have ha1 : a.val = 1 := by omega
        rw [ite_eq_right ha0]
        calc
          (counterfamilyPattern m (by omega)
              ⟨m - 2 + a.val, by omega⟩).val =
              (⟨m - 2 + a.val, by omega⟩ : Fin m).val :=
            congrArg Fin.val
              (counterfamilyPattern_apply_of_ne m (by omega) _ hpLeft hpRight)
          _ = m - 1 := by
            change m - 2 + a.val = m - 1
            omega
    have hrightOld :
        (counterfamilyPattern m (by omega)
          ⟨m - 2 + b.val, by omega⟩).val =
          if b.val = 0 then m - 3 else m - 1 := by
      by_cases hb0 : b.val = 0
      · have hp :
            (⟨m - 2 + b.val, by omega⟩ : Fin m) =
              counterfamilyRightIndex m (by omega) := by
          apply Fin.ext
          dsimp [counterfamilyRightIndex]
          omega
        rw [ite_eq_left hb0, hp, counterfamilyPattern_apply_right]
        rfl
      · have hpLeft :
            (⟨m - 2 + b.val, by omega⟩ : Fin m) ≠
              counterfamilyLeftIndex m (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [counterfamilyLeftIndex] at hv
          omega
        have hpRight :
            (⟨m - 2 + b.val, by omega⟩ : Fin m) ≠
              counterfamilyRightIndex m (by omega) := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [counterfamilyRightIndex] at hv
          omega
        have hb1 : b.val = 1 := by omega
        rw [ite_eq_right hb0]
        calc
          (counterfamilyPattern m (by omega)
              ⟨m - 2 + b.val, by omega⟩).val =
              (⟨m - 2 + b.val, by omega⟩ : Fin m).val :=
            congrArg Fin.val
              (counterfamilyPattern_apply_of_ne m (by omega) _ hpLeft hpRight)
          _ = m - 1 := by
            change m - 2 + b.val = m - 1
            omega
    have hleftNew :
        (counterfamilyPattern m (by omega) ⟨a.val, by omega⟩).val = a.val := by
      have hpLeft :
          (⟨a.val, by omega⟩ : Fin m) ≠
            counterfamilyLeftIndex m (by omega) := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [counterfamilyLeftIndex] at hv
        omega
      have hpRight :
          (⟨a.val, by omega⟩ : Fin m) ≠
            counterfamilyRightIndex m (by omega) := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [counterfamilyRightIndex] at hv
        omega
      exact congrArg Fin.val
        (counterfamilyPattern_apply_of_ne m (by omega) _ hpLeft hpRight)
    have hrightNew :
        (counterfamilyPattern m (by omega) ⟨b.val, by omega⟩).val = b.val := by
      have hpLeft :
          (⟨b.val, by omega⟩ : Fin m) ≠
            counterfamilyLeftIndex m (by omega) := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [counterfamilyLeftIndex] at hv
        omega
      have hpRight :
          (⟨b.val, by omega⟩ : Fin m) ≠
            counterfamilyRightIndex m (by omega) := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [counterfamilyRightIndex] at hv
        omega
      exact congrArg Fin.val
        (counterfamilyPattern_apply_of_ne m (by omega) _ hpLeft hpRight)
    change
      (counterfamilyPattern m (by omega)
          ⟨m - 2 + a.val, by omega⟩).val <
        (counterfamilyPattern m (by omega)
          ⟨m - 2 + b.val, by omega⟩).val ↔
      (counterfamilyPattern m (by omega) ⟨a.val, by omega⟩).val <
        (counterfamilyPattern m (by omega) ⟨b.val, by omega⟩).val
    rw [hleftOld, hrightOld, hleftNew, hrightNew]
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
      simp [ha0, hb0] <;> omega⟩

/-- Every smaller positive shift exposes the unique swapped adjacent descent
in the suffix while the corresponding prefix pair is increasing. -/
theorem counterfamily_not_compatible_of_lt_penultimate
    {m shift : ℕ} (hm : 5 ≤ m) (hpos : 0 < shift)
    (hlt : shift < m - 2) :
    ¬ IsCompatibleOverlapShift (counterfamilyPattern m (by omega)) shift := by
  intro hcompatible
  have hagree := hcompatible.2.2
  let a : Fin (m - shift) := ⟨m - shift - 3, by omega⟩
  let b : Fin (m - shift) := ⟨m - shift - 2, by omega⟩
  have hab := hagree a b
  have hOldA :
      (counterfamilyPattern m (by omega)
        ⟨shift + a.val, by omega⟩).val = m - 2 := by
    rw [counterfamilyPattern_val]
    dsimp [a]
    split_ifs <;> omega
  have hOldB :
      (counterfamilyPattern m (by omega)
        ⟨shift + b.val, by omega⟩).val = m - 3 := by
    rw [counterfamilyPattern_val]
    dsimp [b]
    split_ifs <;> omega
  have hNewA :
      (counterfamilyPattern m (by omega) ⟨a.val, by omega⟩).val = a.val := by
    rw [counterfamilyPattern_val]
    dsimp [a]
    split_ifs <;> omega
  have hNewB :
      (counterfamilyPattern m (by omega) ⟨b.val, by omega⟩).val =
        if shift = 1 then m - 2 else b.val := by
    rw [counterfamilyPattern_val]
    dsimp [b]
    split_ifs <;> omega
  have hnewLt :
      counterfamilyPattern m (by omega) ⟨a.val, by omega⟩ <
        counterfamilyPattern m (by omega) ⟨b.val, by omega⟩ := by
    change
      (counterfamilyPattern m (by omega) ⟨a.val, by omega⟩).val <
        (counterfamilyPattern m (by omega) ⟨b.val, by omega⟩).val
    rw [hNewA, hNewB]
    by_cases hs : shift = 1
    · rw [ite_eq_left hs]
      dsimp [a]
      omega
    · rw [ite_eq_right hs]
      dsimp [a, b]
      omega
  have holdNot : ¬
      counterfamilyPattern m (by omega) ⟨shift + a.val, by omega⟩ <
        counterfamilyPattern m (by omega) ⟨shift + b.val, by omega⟩ := by
    change
      (counterfamilyPattern m (by omega)
          ⟨shift + a.val, by omega⟩).val <
        (counterfamilyPattern m (by omega)
          ⟨shift + b.val, by omega⟩).val → False
    rw [hOldA, hOldB]
    omega
  exact holdNot (hab.mpr hnewLt)

/-- Exact overlap-set classification in shift coordinates:
`O_{σ_m} = {m-2,m-1}`. -/
theorem counterfamily_compatibleOverlapShift_iff
    {m shift : ℕ} (hm : 5 ≤ m) :
    IsCompatibleOverlapShift (counterfamilyPattern m (by omega)) shift ↔
      shift = m - 2 ∨ shift = m - 1 := by
  constructor
  · intro h
    have hpos := h.1
    have hlt := h.2.1
    by_cases hs : shift < m - 2
    · exact (counterfamily_not_compatible_of_lt_penultimate hm hpos hs h).elim
    · omega
  · intro h
    rcases h with rfl | rfl
    · exact counterfamily_penultimateShift_compatible hm
    · exact counterfamily_lastShift_compatible hm

end

/-! ### Counterfamily Chain -/

section

theorem windowPosetLess_mono_starts {m n : ℕ} (σ : Pattern m)
    {S T : Finset ℕ} (hST : S ⊆ T) {p q : Fin n}
    (hpq : WindowPosetLess σ S p q) :
    WindowPosetLess σ T p q := by
  apply transGen_map_edges _ hpq
  rintro a b ⟨i, hi, u, v, hau, hbv, huv⟩
  exact ⟨i, hST hi, u, v, hau, hbv, huv⟩

theorem singleWindowLess_to_windowPosetLess_insert {m n : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (start : ℕ) {p q : Fin n}
    (hpq : SingleWindowLess σ start p q) :
    WindowPosetLess σ (insert start S) p q := by
  apply Relation.TransGen.single
  exact (windowChainLess_insert_iff σ S start p q).mpr (Or.inr hpq)

theorem counterfamilyPattern_first_val {m : ℕ} (hm : 5 ≤ m) :
    (counterfamilyPattern m (by omega) ⟨0, by omega⟩).val = 0 := by
  rw [counterfamilyPattern_val]
  have hleft : (0 : ℕ) ≠ m - 3 := by omega
  have hright : (0 : ℕ) ≠ m - 2 := by omega
  rw [ite_eq_right hleft, ite_eq_right hright]

theorem counterfamilyPattern_second_val {m : ℕ} (hm : 5 ≤ m) :
    (counterfamilyPattern m (by omega) ⟨1, by omega⟩).val = 1 := by
  rw [counterfamilyPattern_val]
  have hleft : (1 : ℕ) ≠ m - 3 := by omega
  have hright : (1 : ℕ) ≠ m - 2 := by omega
  rw [ite_eq_right hleft, ite_eq_right hright]

theorem counterfamilyPattern_last_val {m : ℕ} (hm : 5 ≤ m) :
    (counterfamilyPattern m (by omega) ⟨m - 1, by omega⟩).val = m - 1 := by
  rw [counterfamilyPattern_val]
  have hleft : m - 1 ≠ m - 3 := by omega
  have hright : m - 1 ≠ m - 2 := by omega
  rw [ite_eq_right hleft, ite_eq_right hright]

theorem counterfamilyPattern_second_lt_of_two_le {m : ℕ} (hm : 5 ≤ m)
    (p : Fin m) (hp : 2 ≤ p.val) :
    counterfamilyPattern m (by omega) ⟨1, by omega⟩ <
      counterfamilyPattern m (by omega) p := by
  change
    (counterfamilyPattern m (by omega) ⟨1, by omega⟩).val <
      (counterfamilyPattern m (by omega) p).val
  rw [counterfamilyPattern_second_val hm, counterfamilyPattern_val]
  split_ifs <;> omega

theorem counterfamilyPattern_first_lt_of_one_le {m : ℕ} (hm : 5 ≤ m)
    (p : Fin m) (hp : 1 ≤ p.val) :
    counterfamilyPattern m (by omega) ⟨0, by omega⟩ <
      counterfamilyPattern m (by omega) p := by
  change
    (counterfamilyPattern m (by omega) ⟨0, by omega⟩).val <
      (counterfamilyPattern m (by omega) p).val
  rw [counterfamilyPattern_first_val hm, counterfamilyPattern_val]
  split_ifs <;> omega

theorem counterfamilyPattern_lt_last_of_val_lt {m : ℕ} (hm : 5 ≤ m)
    (p : Fin m) (hp : p.val < m - 1) :
    counterfamilyPattern m (by omega) p <
      counterfamilyPattern m (by omega) ⟨m - 1, by omega⟩ := by
  change
    (counterfamilyPattern m (by omega) p).val <
      (counterfamilyPattern m (by omega) ⟨m - 1, by omega⟩).val
  rw [counterfamilyPattern_last_val hm, counterfamilyPattern_val]
  split_ifs <;> omega

/-- One manuscript overlap extension preserves totality on the positions
covered so far and makes the new last physical position the maximum. -/
theorem counterfamily_chain_extension
    {m n last shift : ℕ} (hm : 5 ≤ m) (S : Finset ℕ)
    (hshift : shift = m - 2 ∨ shift = m - 1)
    (hbound : last + shift + m ≤ n)
    (hchainOld : ∀ p q : Fin n,
      p.val < last + m → q.val < last + m → p ≠ q →
        WindowPosetLess (counterfamilyPattern m (by omega)) S p q ∨
          WindowPosetLess (counterfamilyPattern m (by omega)) S q p)
    (hmaxOld : ∀ p : Fin n,
      p.val < last + m → p.val ≠ last + m - 1 →
        WindowPosetLess (counterfamilyPattern m (by omega)) S p
          ⟨last + m - 1, by omega⟩) :
    (∀ p q : Fin n,
      p.val < last + shift + m → q.val < last + shift + m → p ≠ q →
        WindowPosetLess (counterfamilyPattern m (by omega))
            (insert (last + shift) S) p q ∨
          WindowPosetLess (counterfamilyPattern m (by omega))
            (insert (last + shift) S) q p) ∧
      (∀ p : Fin n,
        p.val < last + shift + m →
        p.val ≠ last + shift + m - 1 →
          WindowPosetLess (counterfamilyPattern m (by omega))
            (insert (last + shift) S) p
            ⟨last + shift + m - 1, by omega⟩) := by
  have hshiftPos : 0 < shift := by
    rcases hshift with rfl | rfl <;> omega
  let σ := counterfamilyPattern m (by omega)
  let oldTop : Fin n := ⟨last + m - 1, by omega⟩
  let newTop : Fin n := ⟨last + shift + m - 1, by omega⟩
  have hOldSubset : S ⊆ insert (last + shift) S :=
    fun _ hi => Finset.mem_insert_of_mem hi
  have holdTopNew : WindowPosetLess σ (insert (last + shift) S)
      oldTop newTop := by
    apply singleWindowLess_to_windowPosetLess_insert σ S (last + shift)
    let a : Fin m := ⟨m - 1 - shift, by rcases hshift with rfl | rfl <;> omega⟩
    let b : Fin m := ⟨m - 1, by omega⟩
    refine ⟨a, b, ?_, ?_, ?_⟩
    · dsimp [oldTop, a]
      omega
    · dsimp [newTop, b]
      omega
    · rcases hshift with hs | hs
      · subst shift
        have ha : a = ⟨1, by omega⟩ := by
          apply Fin.ext
          dsimp [a]
          omega
        have hb : b = ⟨m - 1, by omega⟩ := by rfl
        change counterfamilyPattern m (by omega) a <
          counterfamilyPattern m (by omega) b
        let lastIndex : Fin m := ⟨m - 1, by omega⟩
        have hlastTwo : 2 ≤ lastIndex.val := by
          dsimp [lastIndex]
          omega
        have hcmp := counterfamilyPattern_second_lt_of_two_le hm
          lastIndex hlastTwo
        have hbLast : b = lastIndex := by
          apply Fin.ext
          dsimp [b, lastIndex]
        exact ha.symm ▸ hbLast.symm ▸ hcmp
      · subst shift
        have ha : a = ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp [a]
          omega
        have hb : b = ⟨m - 1, by omega⟩ := by rfl
        change counterfamilyPattern m (by omega) a <
          counterfamilyPattern m (by omega) b
        let lastIndex : Fin m := ⟨m - 1, by omega⟩
        have hlastOne : 1 ≤ lastIndex.val := by
          dsimp [lastIndex]
          omega
        have hcmp := counterfamilyPattern_first_lt_of_one_le hm
          lastIndex hlastOne
        have hbLast : b = lastIndex := by
          apply Fin.ext
          dsimp [b, lastIndex]
        exact ha.symm ▸ hbLast.symm ▸ hcmp
  have holdToNew (p : Fin n) (hpNew : last + m ≤ p.val)
      (hpBound : p.val < last + shift + m) :
      WindowPosetLess σ (insert (last + shift) S) oldTop p := by
    apply singleWindowLess_to_windowPosetLess_insert σ S (last + shift)
    let a : Fin m := ⟨m - 1 - shift, by rcases hshift with rfl | rfl <;> omega⟩
    let b : Fin m := ⟨p.val - (last + shift), by omega⟩
    refine ⟨a, b, ?_, ?_, ?_⟩
    · dsimp [oldTop, a]
      omega
    · dsimp [b]
      omega
    · rcases hshift with hs | hs
      · subst shift
        have ha : a = ⟨1, by omega⟩ := by
          apply Fin.ext
          dsimp [a]
          omega
        rw [ha]
        apply counterfamilyPattern_second_lt_of_two_le hm
        dsimp [b]
        omega
      · subst shift
        have ha : a = ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp [a]
          omega
        rw [ha]
        apply counterfamilyPattern_first_lt_of_one_le hm
        dsimp [b]
        omega
  have hnewCompare (p q : Fin n)
      (hpNew : last + m ≤ p.val) (hqNew : last + m ≤ q.val)
      (hpBound : p.val < last + shift + m)
      (hqBound : q.val < last + shift + m) (hpq : p ≠ q) :
      WindowPosetLess σ (insert (last + shift) S) p q ∨
        WindowPosetLess σ (insert (last + shift) S) q p := by
    let a : Fin m := ⟨p.val - (last + shift), by omega⟩
    let b : Fin m := ⟨q.val - (last + shift), by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [a, b] at hv
      apply hpq
      apply Fin.ext
      omega
    rcases lt_trichotomy (σ a) (σ b) with hablt | habeq | hbalt
    · left
      apply singleWindowLess_to_windowPosetLess_insert σ S (last + shift)
      exact ⟨a, b, by dsimp [a]; omega, by dsimp [b]; omega, hablt⟩
    · exact (hab (σ.injective habeq)).elim
    · right
      apply singleWindowLess_to_windowPosetLess_insert σ S (last + shift)
      exact ⟨b, a, by dsimp [b]; omega, by dsimp [a]; omega, hbalt⟩
  constructor
  · intro p q hpBound hqBound hpq
    by_cases hpOld : p.val < last + m
    · by_cases hqOld : q.val < last + m
      · rcases hchainOld p q hpOld hqOld hpq with hpqOld | hqpOld
        · exact Or.inl (windowPosetLess_mono_starts σ hOldSubset hpqOld)
        · exact Or.inr (windowPosetLess_mono_starts σ hOldSubset hqpOld)
      · left
        have hpTop : p.val = last + m - 1 ∨ p.val ≠ last + m - 1 :=
          eq_or_ne _ _
        rcases hpTop with hpTop | hpTop
        · have hpt : p = oldTop := by
            apply Fin.ext
            simpa [oldTop] using hpTop
          subst p
          exact holdToNew q (by omega) hqBound
        · exact windowPosetLess_trans σ (insert (last + shift) S)
            (windowPosetLess_mono_starts σ hOldSubset
              (hmaxOld p hpOld hpTop))
            (holdToNew q (by omega) hqBound)
    · by_cases hqOld : q.val < last + m
      · right
        have hqTop : q.val = last + m - 1 ∨ q.val ≠ last + m - 1 :=
          eq_or_ne _ _
        rcases hqTop with hqTop | hqTop
        · have hqt : q = oldTop := by
            apply Fin.ext
            simpa [oldTop] using hqTop
          subst q
          exact holdToNew p (by omega) hpBound
        · exact windowPosetLess_trans σ (insert (last + shift) S)
            (windowPosetLess_mono_starts σ hOldSubset
              (hmaxOld q hqOld hqTop))
            (holdToNew p (by omega) hpBound)
      · exact hnewCompare p q (by omega) (by omega) hpBound hqBound hpq
  · intro p hpBound hpNotTop
    by_cases hpOld : p.val < last + m
    · by_cases hpTop : p.val = last + m - 1
      · have hpt : p = oldTop := by
          apply Fin.ext
          simpa [oldTop] using hpTop
        subst p
        exact holdTopNew
      · exact windowPosetLess_trans σ (insert (last + shift) S)
          (windowPosetLess_mono_starts σ hOldSubset
            (hmaxOld p hpOld hpTop)) holdTopNew
    · apply singleWindowLess_to_windowPosetLess_insert σ S (last + shift)
      let a : Fin m := ⟨p.val - (last + shift), by omega⟩
      let b : Fin m := ⟨m - 1, by omega⟩
      refine ⟨a, b, by dsimp [a]; omega, by dsimp [newTop, b]; omega, ?_⟩
      apply counterfamilyPattern_lt_last_of_val_lt hm
      dsimp [a]
      omega

/-- Iteration of the preceding one-window lemma along the paper's literal
successive-start construction. -/
theorem counterfamily_extendSuccessiveStarts_chain
    {m n last : ℕ} (hm : 5 ≤ m) (S : Finset ℕ) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, shift = m - 2 ∨ shift = m - 1)
    (hbound : last + shifts.sum + m ≤ n)
    (hchainOld : ∀ p q : Fin n,
      p.val < last + m → q.val < last + m → p ≠ q →
        WindowPosetLess (counterfamilyPattern m (by omega)) S p q ∨
          WindowPosetLess (counterfamilyPattern m (by omega)) S q p)
    (hmaxOld : ∀ p : Fin n,
      p.val < last + m → p.val ≠ last + m - 1 →
        WindowPosetLess (counterfamilyPattern m (by omega)) S p
          ⟨last + m - 1, by omega⟩) :
    (∀ p q : Fin n,
      p.val < last + shifts.sum + m →
      q.val < last + shifts.sum + m → p ≠ q →
        WindowPosetLess (counterfamilyPattern m (by omega))
            (extendSuccessiveStarts S last shifts) p q ∨
          WindowPosetLess (counterfamilyPattern m (by omega))
            (extendSuccessiveStarts S last shifts) q p) ∧
      (∀ p : Fin n,
        p.val < last + shifts.sum + m →
        p.val ≠ last + shifts.sum + m - 1 →
          WindowPosetLess (counterfamilyPattern m (by omega))
            (extendSuccessiveStarts S last shifts) p
            ⟨last + shifts.sum + m - 1, by omega⟩) := by
  induction shifts generalizing S last with
  | nil =>
      simpa [extendSuccessiveStarts] using And.intro hchainOld hmaxOld
  | cons shift shifts ih =>
      have hshift : shift = m - 2 ∨ shift = m - 1 :=
        hshifts shift (by simp)
      let S' := insert (last + shift) S
      have hstep := counterfamily_chain_extension hm S hshift
        (by simp only [List.sum_cons] at hbound; omega)
        hchainOld hmaxOld
      have htail : ∀ s ∈ shifts, s = m - 2 ∨ s = m - 1 := by
        intro s hs
        exact hshifts s (by simp [hs])
      have htailBound : last + shift + shifts.sum + m ≤ n := by
        simp only [List.sum_cons] at hbound
        omega
      have hrec := ih (S := S') (last := last + shift) htail htailBound
        hstep.1 hstep.2
      simpa [extendSuccessiveStarts, S', Nat.add_assoc] using hrec

/-- The actual cumulative cluster generated by any word in the two allowed
shifts is a chain, and its final physical position is its maximum. -/
theorem counterfamily_successiveClusterStarts_chain
    {m n : ℕ} (hm : 5 ≤ m) (shifts : List ℕ)
    (hshifts : ∀ shift ∈ shifts, shift = m - 2 ∨ shift = m - 1)
    (hbound : m + shifts.sum ≤ n) :
    (∀ p q : Fin n,
      p.val < m + shifts.sum → q.val < m + shifts.sum → p ≠ q →
        WindowPosetLess (counterfamilyPattern m (by omega))
            (successiveClusterStarts shifts) p q ∨
          WindowPosetLess (counterfamilyPattern m (by omega))
            (successiveClusterStarts shifts) q p) ∧
      (∀ p : Fin n,
        p.val < m + shifts.sum → p.val ≠ m + shifts.sum - 1 →
          WindowPosetLess (counterfamilyPattern m (by omega))
            (successiveClusterStarts shifts) p
            ⟨m + shifts.sum - 1, by omega⟩) := by
  let σ := counterfamilyPattern m (by omega)
  have hbaseChain : ∀ p q : Fin n,
      p.val < 0 + m → q.val < 0 + m → p ≠ q →
        WindowPosetLess σ ({0} : Finset ℕ) p q ∨
          WindowPosetLess σ ({0} : Finset ℕ) q p := by
    intro p q hp hq hpq
    let a : Fin m := ⟨p.val, by omega⟩
    let b : Fin m := ⟨q.val, by omega⟩
    have hab : a ≠ b := by
      intro h
      apply hpq
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp [a, b] at hv
      exact hv
    rcases lt_trichotomy (σ a) (σ b) with hablt | habeq | hbalt
    · left
      apply Relation.TransGen.single
      exact ⟨0, by simp, a, b, by dsimp [a]; omega,
        by dsimp [b]; omega, hablt⟩
    · exact (hab (σ.injective habeq)).elim
    · right
      apply Relation.TransGen.single
      exact ⟨0, by simp, b, a, by dsimp [b]; omega,
        by dsimp [a]; omega, hbalt⟩
  have hbaseMax : ∀ p : Fin n,
      p.val < 0 + m → p.val ≠ 0 + m - 1 →
        WindowPosetLess σ ({0} : Finset ℕ) p
          ⟨0 + m - 1, by omega⟩ := by
    intro p hp hpLast
    let a : Fin m := ⟨p.val, by omega⟩
    let b : Fin m := ⟨m - 1, by omega⟩
    apply Relation.TransGen.single
    refine ⟨0, by simp, a, b, by dsimp [a]; omega,
      by dsimp [b]; omega, ?_⟩
    change counterfamilyPattern m (by omega) a <
      counterfamilyPattern m (by omega) b
    have ha : a.val < m - 1 := by
      dsimp [a]
      omega
    have hcmp := counterfamilyPattern_lt_last_of_val_lt hm a ha
    have hb : b = ⟨m - 1, by omega⟩ := by rfl
    exact hb.symm ▸ hcmp
  have hiter := counterfamily_extendSuccessiveStarts_chain hm
    ({0} : Finset ℕ) shifts hshifts (by omega) hbaseChain hbaseMax
  simpa [successiveClusterStarts, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using hiter

/-- Manuscript Corollary `cor:counterfamily`: every compatible literal
cluster of `σ_m` is a chain. -/
theorem counterfamily_isChainPattern {m : ℕ} (hm : 5 ≤ m) :
    IsChainPattern (counterfamilyPattern m (by omega)) := by
  intro N S hstarts hirr
  let shifts := clusterSuccessiveShifts S
  have hagrees : ∀ shift ∈ shifts,
      SuffixPrefixOrderAgrees (counterfamilyPattern m (by omega)) shift := by
    dsimp only [shifts]
    exact (compatibleClusterStartSet_iff_successiveShifts
      (counterfamilyPattern m (by omega)) hstarts).mp hirr
  have hproper := clusterSuccessiveShifts_proper hstarts
  have hallowed : ∀ shift ∈ shifts,
      shift = m - 2 ∨ shift = m - 1 := by
    intro shift hshift
    exact (counterfamily_compatibleOverlapShift_iff hm).mp
      ⟨(hproper shift hshift).1, hagrees shift hshift⟩
  have hsum : m + shifts.sum = N := by
    dsimp only [shifts]
    exact clusterSuccessiveShifts_sum hstarts
  have hreplay : successiveClusterStarts shifts = S := by
    dsimp only [shifts]
    exact successiveClusterStarts_clusterSuccessiveShifts hstarts
  have hinv := counterfamily_successiveClusterStarts_chain
    (n := N) hm shifts hallowed (by omega)
  intro p q hpq
  have hpBound : p.val < m + shifts.sum := by
    rw [hsum]
    exact p.isLt
  have hqBound : q.val < m + shifts.sum := by
    rw [hsum]
    exact q.isLt
  have hrel := hinv.1 p q hpBound hqBound hpq
  rw [hreplay] at hrel
  exact hrel

/-- Stability is obtained from the already proved main theorem implication
`IsChainPattern -> IsStable`, at the manuscript's full quantifier range. -/
theorem counterfamily_isStable {m : ℕ} (hm : 5 ≤ m) :
    IsStable (counterfamilyPattern m (by omega)) :=
  IsChainPattern.isStable (counterfamily_isChainPattern hm) (by omega)

end

/-! ### Counting the counterfamily shift tuples -/

section

open scoped BigOperators

def counterfamilyShiftList (m q : ℕ) (A : Finset (Fin q)) : List ℕ :=
  List.ofFn fun i => if i ∈ A then m - 1 else m - 2

@[simp] theorem counterfamilyShiftList_length (m q : ℕ)
    (A : Finset (Fin q)) :
    (counterfamilyShiftList m q A).length = q := by
  simp [counterfamilyShiftList]

theorem counterfamilyShiftList_injective {m q : ℕ} (hm : 2 ≤ m) :
    Function.Injective (counterfamilyShiftList m q) := by
  intro A B hAB
  have hf : (fun i : Fin q => if i ∈ A then m - 1 else m - 2) =
      (fun i : Fin q => if i ∈ B then m - 1 else m - 2) :=
    List.ofFn_inj.mp hAB
  apply Finset.ext
  intro i
  have hi := congrFun hf i
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
    simp [hiA, hiB] at hi ⊢ <;> omega

theorem counterfamilyShiftList_sum {m q : ℕ} (hm : 2 ≤ m)
    (A : Finset (Fin q)) :
    (counterfamilyShiftList m q A).sum = q * (m - 2) + A.card := by
  rw [counterfamilyShiftList, Fin.sum_ofFn]
  calc
    (∑ i : Fin q, if i ∈ A then m - 1 else m - 2) =
        ∑ i : Fin q, ((m - 2) + if i ∈ A then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [hi]
        omega
      · simp [hi]
    _ = q * (m - 2) + A.card := by
      rw [Finset.sum_add_distrib]
      simp

theorem counterfamilyShiftList_entries {m q : ℕ}
    (A : Finset (Fin q)) :
    ∀ shift ∈ counterfamilyShiftList m q A,
      shift = m - 2 ∨ shift = m - 1 := by
  rw [counterfamilyShiftList, List.forall_mem_ofFn_iff]
  intro i
  by_cases hi : i ∈ A <;> simp [hi]

/-- Every literal tuple whose entries lie in the two-shift alphabet is the
image of its actual set of long-shift positions. -/
theorem exists_counterfamilyShiftList_of_entries {m : ℕ}
    (shifts : List ℕ)
    (hentries : ∀ shift ∈ shifts, shift = m - 2 ∨ shift = m - 1) :
    ∃ A : Finset (Fin shifts.length),
      shifts = counterfamilyShiftList m shifts.length A := by
  classical
  let A : Finset (Fin shifts.length) :=
    Finset.univ.filter fun i => shifts.get i = m - 1
  refine ⟨A, ?_⟩
  have hf : (fun i : Fin shifts.length => shifts.get i) =
      (fun i : Fin shifts.length => if i ∈ A then m - 1 else m - 2) := by
    funext i
    by_cases hi : shifts.get i = m - 1
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ite_eq_left hi, hi]
    · have hmem : shifts.get i ∈ shifts := List.get_mem shifts i
      rcases hentries (shifts.get i) hmem with hshort | hlong
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ite_eq_right hi, hshort]
      · exact (hi hlong).elim
  calc
    shifts = List.ofFn (fun i : Fin shifts.length => shifts.get i) :=
      (List.ofFn_get shifts).symm
    _ = counterfamilyShiftList m shifts.length A := by
      exact congrArg List.ofFn hf

noncomputable def counterfamilyShiftTuples (m q j : ℕ) :
    Finset (List ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin q)).powersetCard j).image
    (counterfamilyShiftList m q)

theorem mem_counterfamilyShiftTuples_iff {m q j : ℕ} (hm : 2 ≤ m)
    (shifts : List ℕ) :
    shifts ∈ counterfamilyShiftTuples m q j ↔
      shifts.length = q ∧
      (∀ shift ∈ shifts, shift = m - 2 ∨ shift = m - 1) ∧
      shifts.sum = q * (m - 2) + j := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨A, hA, rfl⟩
    have hcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
    exact ⟨counterfamilyShiftList_length m q A,
      counterfamilyShiftList_entries A,
      by rw [counterfamilyShiftList_sum hm, hcard]⟩
  · rintro ⟨hlen, hentries, hsum⟩
    subst q
    rcases exists_counterfamilyShiftList_of_entries shifts hentries with
      ⟨A, hA⟩
    have hcard : A.card = j := by
      have hsumA := congrArg List.sum hA
      rw [counterfamilyShiftList_sum hm A] at hsumA
      omega
    apply Finset.mem_image.mpr
    refine ⟨A, ?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      exact hcard
    · rw [← hA]

theorem counterfamilyShiftTuples_card {m q j : ℕ} (hm : 2 ≤ m) :
    (counterfamilyShiftTuples m q j).card = Nat.choose q j := by
  classical
  rw [counterfamilyShiftTuples,
    Finset.card_image_of_injective _ (counterfamilyShiftList_injective hm),
    Finset.card_powersetCard]
  simp

/-- Exact literal carrier equality behind manuscript equation `eq:familyGF`.
The tuple length is `q=r-1`, and `j` is the number of long shifts `m-1`. -/
theorem counterfamily_overlapShiftTuples_eq
    {m q j : ℕ} (hm : 5 ≤ m) :
    overlapShiftTuples (counterfamilyPattern m (by omega))
        (m + q * (m - 2) + j) (q + 1) =
      counterfamilyShiftTuples m q j := by
  classical
  apply Finset.ext
  intro shifts
  rw [mem_overlapShiftTuples_iff,
    mem_counterfamilyShiftTuples_iff (by omega)]
  constructor
  · rintro ⟨_, hlen, hcompat, hsum⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro shift hshift
      exact (counterfamily_compatibleOverlapShift_iff hm).mp
        (hcompat shift hshift)
    · omega
  · rintro ⟨hlen, hentries, hsum⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    intro shift hshift
    exact (counterfamily_compatibleOverlapShift_iff hm).mpr
      (hentries shift hshift)

/-- The manuscript's binomial multiplicity at its exact physical degree. -/
theorem counterfamily_cNr_eq_choose {m q j : ℕ} (hm : 5 ≤ m) :
    cNr (counterfamilyPattern m (by omega))
        (m + q * (m - 2) + j) (q + 1) = Nat.choose q j := by
  rw [cNr, counterfamily_overlapShiftTuples_eq hm,
    counterfamilyShiftTuples_card (by omega)]

/-- Degreewise coefficient endpoint for equation `eq:familyGF`, retaining the
actual finite content monomial and physical host degree. -/
theorem counterfamily_clusterCoefficient_eq_familyGFTerm
    {m q j d : ℕ} (hm : 5 ≤ m) (k : Fin d → ℕ) :
    clusterCoefficient (counterfamilyPattern m (by omega))
        (m + q * (m - 2) + j) d k (q + 1) =
      Nat.choose q j *
        elementaryContentCoefficient (m + q * (m - 2) + j) k := by
  rw [IsChainPattern.clusterCoefficient_eq_cNr_mul_elementary
      (counterfamily_isChainPattern hm),
    counterfamily_cNr_eq_choose hm]

end

/-! ### The monotone patterns -/

section

/-- Every adjacent pair in a nonempty-pattern cluster lies in one actual
selected window. -/
theorem clusterStarts_covers_adjacent
    {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) {p : ℕ} (hp : p + 1 < N) :
    ∃ i ∈ S, i ≤ p ∧ p + 1 < i + m := by
  classical
  rcases clusterStarts_covers_positions hS (p + 1) hp with
    ⟨i, hiS, hiLe, hpLt⟩
  by_cases hip : i ≤ p
  · exact ⟨i, hiS, hip, hpLt⟩
  have hi : i = p + 1 := by omega
  subst i
  let T := S.filter fun x => x < p + 1
  have hT : T.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ?_⟩
    exact ⟨hS.2.1, by omega⟩
  let j := T.max' hT
  have hjT : j ∈ T := T.max'_mem hT
  have hjS : j ∈ S := (Finset.mem_filter.mp hjT).1
  have hjLt : j < p + 1 := (Finset.mem_filter.mp hjT).2
  have hadj : ∀ k ∈ S, ¬ (j < k ∧ k < p + 1) := by
    intro k hk ⟨hjk, hkp⟩
    have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, hkp⟩
    have hkle : k ≤ j := Finset.le_max' T k hkT
    omega
  have hover := hS.2.2.2.2 j hjS (p + 1) hiS hjLt hadj
  exact ⟨j, hjS, by omega, hover⟩

theorem increasingPattern_adjacent_windowPosetLess
    {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) {p : ℕ} (hp : p + 1 < N) :
    WindowPosetLess (Equiv.refl (Fin m)) S
      ⟨p, by omega⟩ ⟨p + 1, hp⟩ := by
  rcases clusterStarts_covers_adjacent hS hp with
    ⟨i, hiS, hip, hpLt⟩
  let a : Fin m := ⟨p - i, by omega⟩
  let b : Fin m := ⟨p + 1 - i, by omega⟩
  apply Relation.TransGen.single
  refine ⟨i, hiS, a, b, ?_, ?_, ?_⟩
  · dsimp [a]
    omega
  · dsimp [b]
    omega
  · change a < b
    apply Fin.mk_lt_mk.mpr
    omega

/-- Physical order is the cluster-poset order for the increasing pattern. -/
theorem increasingPattern_windowPosetLess_of_lt
    {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) {p q : Fin N} (hpq : p < q) :
    WindowPosetLess (Equiv.refl (Fin m)) S p q := by
  have aux : ∀ (gap : ℕ) (_hgap : 0 < gap)
      (start : Fin N) (hbound : start.val + gap < N),
        WindowPosetLess (Equiv.refl (Fin m)) S
          start ⟨start.val + gap, hbound⟩ := by
    intro gap hgap
    induction gap using Nat.strong_induction_on with
    | h gap ih =>
        intro start hbound
        by_cases hunit : gap = 1
        · subst gap
          simpa using increasingPattern_adjacent_windowPosetLess hS hbound
        · have hprev : 0 < gap - 1 := by omega
          have hlt : gap - 1 < gap := by omega
          have hfirst := ih (gap - 1) hlt hprev start (by omega)
          have hlast := increasingPattern_adjacent_windowPosetLess hS
            (p := start.val + (gap - 1)) (by omega)
          have hsum : start.val + (gap - 1) + 1 =
              start.val + gap := by omega
          simpa [hsum] using! Relation.TransGen.trans hfirst hlast
  have hgap : 0 < q.val - p.val := by
    exact Nat.sub_pos_of_lt (Fin.mk_lt_mk.mp hpq)
  have hbound : p.val + (q.val - p.val) < N := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Fin.mk_lt_mk.mp hpq))]
    exact q.isLt
  have h := aux (q.val - p.val) hgap p hbound
  have hsum : p.val + (q.val - p.val) = q.val := by omega
  simpa [hsum] using h

theorem increasingPattern_isChainPattern {m : ℕ} :
    IsChainPattern (Equiv.refl (Fin m)) := by
  intro N S hS hirr p q hpq
  rcases lt_or_gt_of_ne hpq with hpqlt | hqplt
  · exact Or.inl (increasingPattern_windowPosetLess_of_lt hS hpqlt)
  · exact Or.inr (increasingPattern_windowPosetLess_of_lt hS hqplt)

theorem increasingPattern_isStable {m : ℕ} (hm : 1 ≤ m) :
  IsStable (Equiv.refl (Fin m)) :=
  IsChainPattern.isStable increasingPattern_isChainPattern hm

theorem decreasingPattern_isStable {m : ℕ} (hm : 2 ≤ m) :
    IsStable (Fin.revPerm : Pattern m) := by
  have htest : SatisfiesSingleRepeatTest (Equiv.refl (Fin m)) :=
    (increasingPattern_isStable (by omega)).satisfiesSingleRepeatTest
  have hcomp := satisfiesSingleRepeatTest_complement htest
  have heq : complementPattern (Equiv.refl (Fin m)) =
      (Fin.revPerm : Pattern m) := by
    rfl
  rw [heq] at hcomp
  exact singleRepeatTest_implies_stable (Fin.revPerm : Pattern m) hm hcomp

end

/-! ### Reversing the host word -/

section

def reversePattern {m : ℕ} (σ : Pattern m) : Pattern m :=
  Fin.revPerm.trans σ

def reverseWord {n d : ℕ} (w : Word n d) : Word n d :=
  fun p => w p.rev

def reverseStart (n m i : ℕ) : ℕ := n - (i + m)

@[simp] theorem reversePattern_apply {m : ℕ} (σ : Pattern m)
    (a : Fin m) : reversePattern σ a = σ a.rev := rfl

@[simp] theorem reverseWord_apply {n d : ℕ} (w : Word n d)
    (p : Fin n) : reverseWord w p = w p.rev := rfl

@[simp] theorem reversePattern_reversePattern {m : ℕ} (σ : Pattern m) :
    reversePattern (reversePattern σ) = σ := by
  ext a
  simp [reversePattern]

@[simp] theorem reverseWord_reverseWord {n d : ℕ} (w : Word n d) :
    reverseWord (reverseWord w) = w := by
  funext p
  simp [reverseWord]

theorem reverseStart_add_le {n m i : ℕ} (h : i + m ≤ n) :
    reverseStart n m i + m ≤ n := by
  simp [reverseStart]
  omega

theorem reverseStart_involutive {n m i : ℕ} (h : i + m ≤ n) :
    reverseStart n m (reverseStart n m i) = i := by
  simp [reverseStart]
  omega

theorem reverse_position_eq
    {n m i : ℕ} (h : i + m ≤ n) (a : Fin m) :
    (⟨i + a.rev.val, by omega⟩ : Fin n).rev =
      ⟨reverseStart n m i + a.val, by
        have := reverseStart_add_le h
        omega⟩ := by
  apply Fin.ext
  simp [reverseStart]
  omega

theorem occurrenceAt_reverse_iff {m n d i : ℕ}
    (σ : Pattern m) (w : Word n d) (hi : i + m ≤ n) :
    OccurrenceAt (reversePattern σ) (reverseWord w) i ↔
      OccurrenceAt σ w (reverseStart n m i) := by
  constructor
  · rintro ⟨hbound, hcmp⟩
    refine ⟨reverseStart_add_le hbound, ?_⟩
    intro a b
    have h := hcmp a.rev b.rev
    have hposA := reverse_position_eq hbound a
    have hposB := reverse_position_eq hbound b
    change w (⟨i + a.rev.val, by omega⟩ : Fin n).rev <
        w (⟨i + b.rev.val, by omega⟩ : Fin n).rev ↔
          σ a.rev.rev < σ b.rev.rev at h
    rw [hposA, hposB] at h
    simpa using h
  · rintro ⟨hbound, hcmp⟩
    refine ⟨hi, ?_⟩
    intro a b
    have h := hcmp a.rev b.rev
    have hreflect : reverseStart n m (reverseStart n m i) = i :=
      reverseStart_involutive hi
    have hposA := reverse_position_eq hbound a
    have hposB := reverse_position_eq hbound b
    change w ⟨reverseStart n m i + a.rev.val, by omega⟩ <
        w ⟨reverseStart n m i + b.rev.val, by omega⟩ ↔
          σ a.rev < σ b.rev at h
    have hposA' :
        (⟨reverseStart n m i + a.rev.val, by omega⟩ : Fin n).rev =
          ⟨i + a.val, by omega⟩ := by
      simpa [hreflect] using hposA
    have hposB' :
        (⟨reverseStart n m i + b.rev.val, by omega⟩ : Fin n).rev =
          ⟨i + b.val, by omega⟩ := by
      simpa [hreflect] using hposB
    have hposA'' :
        (⟨i + a.val, by omega⟩ : Fin n).rev =
          ⟨reverseStart n m i + a.rev.val, by omega⟩ := by
      have := congrArg Fin.rev hposA'
      simpa using this.symm
    have hposB'' :
        (⟨i + b.val, by omega⟩ : Fin n).rev =
          ⟨reverseStart n m i + b.rev.val, by omega⟩ := by
      have := congrArg Fin.rev hposB'
      simpa using this.symm
    change w (⟨i + a.val, by omega⟩ : Fin n).rev <
        w (⟨i + b.val, by omega⟩ : Fin n).rev ↔
          σ a.rev < σ b.rev
    rw [hposA'', hposB'']
    exact h

theorem occurrenceCount_reverse {m n d : ℕ}
    (σ : Pattern m) (w : Word n d) :
    occurrenceCount (reversePattern σ) (reverseWord w) =
      occurrenceCount σ w := by
  classical
  unfold occurrenceCount
  apply Finset.card_bij
      (fun i hi => reverseStart n m i)
  · intro i hi
    have ho : OccurrenceAt (reversePattern σ) (reverseWord w) i :=
      (mem_occurrenceStarts_iff _ _).mp hi
    exact (mem_occurrenceStarts_iff _ _).mpr
      ((occurrenceAt_reverse_iff σ w ho.choose).mp ho)
  · intro i hi j hj hij
    have hoi : OccurrenceAt (reversePattern σ) (reverseWord w) i :=
      (mem_occurrenceStarts_iff _ _).mp hi
    have hoj : OccurrenceAt (reversePattern σ) (reverseWord w) j :=
      (mem_occurrenceStarts_iff _ _).mp hj
    calc
      i = reverseStart n m (reverseStart n m i) :=
        (reverseStart_involutive hoi.choose).symm
      _ = reverseStart n m (reverseStart n m j) := by rw [hij]
      _ = j := reverseStart_involutive hoj.choose
  · intro j hj
    have ho : OccurrenceAt σ w j :=
      (mem_occurrenceStarts_iff _ _).mp hj
    let i := reverseStart n m j
    have hiBound : i + m ≤ n := reverseStart_add_le ho.choose
    have hreflect : reverseStart n m i = j := by
      exact reverseStart_involutive ho.choose
    refine ⟨i, ?_, hreflect⟩
    apply (mem_occurrenceStarts_iff _ _).mpr
    apply (occurrenceAt_reverse_iff σ w hiBound).mpr
    simpa [hreflect] using ho

theorem content_reverseWord {n d : ℕ} (w : Word n d) (j : Fin d) :
    content (reverseWord w) j = content w j := by
  classical
  unfold content
  apply Finset.card_bij (fun p _ => p.rev)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq hpq
    have := congrArg Fin.rev hpq
    simpa using this
  · intro q hq
    refine ⟨q.rev, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [reverseWord] using (Finset.mem_filter.mp hq).2

/-- Reversal is an actual involutive bijection between the same exact
content-and-occurrence fibers. -/
theorem occurrenceContentCount_reverse {m n d s : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    occurrenceContentCount (reversePattern σ) n d k s =
      occurrenceContentCount σ n d k s := by
  classical
  unfold occurrenceContentCount
  apply Finset.card_bij (fun w _ => reverseWord w)
  · intro w hw
    have hwContent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hwCount : occurrenceCount (reversePattern σ) w = s :=
      (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      rw [content_reverseWord, hwContent]
    · calc
        occurrenceCount σ (reverseWord w) =
            occurrenceCount (reversePattern σ) w := by
          simpa using occurrenceCount_reverse (reversePattern σ) w
        _ = s := hwCount
  · intro w hw v hv heq
    calc
      w = reverseWord (reverseWord w) :=
        (reverseWord_reverseWord w).symm
      _ = reverseWord (reverseWord v) := by rw [heq]
      _ = v := reverseWord_reverseWord v
  · intro v hv
    have hvContent : ∀ j, content v j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvCount : occurrenceCount σ v = s :=
      (Finset.mem_filter.mp hv).2
    refine ⟨reverseWord v, ?_, reverseWord_reverseWord v⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      rw [content_reverseWord, hvContent]
    · exact (occurrenceCount_reverse σ v).trans hvCount

theorem isStable_reverse {m : ℕ} {σ : Pattern m}
    (hstable : IsStable σ) : IsStable (reversePattern σ) := by
  intro d n s hd k π
  change occurrenceContentCount (reversePattern σ) n d k s =
    occurrenceContentCount (reversePattern σ) n d (permuteContent π k) s
  rw [occurrenceContentCount_reverse, occurrenceContentCount_reverse]
  exact hstable d n s hd k π

theorem isStable_reverse_iff {m : ℕ} (σ : Pattern m) :
    IsStable (reversePattern σ) ↔ IsStable σ := by
  constructor
  · intro h
    simpa using isStable_reverse h
  · exact isStable_reverse

end

/-! ## Classification through length five -/

section

def pattern1324 : Pattern 4 :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

def pattern1324OverlapWord : Word 6 6 :=
  ![0, 2, 1, 3, 2, 4]

theorem pattern1324Overlap_start_zero :
    OccurrenceAt pattern1324 pattern1324OverlapWord 0 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem pattern1324Overlap_start_two :
    OccurrenceAt pattern1324 pattern1324OverlapWord 2 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem pattern1324Overlap_strictLabeling :
    IsStrictWindowLabeling pattern1324 ({0, 2} : Finset ℕ)
      pattern1324OverlapWord := by
  apply selected_occurrences_strict_labeling
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact pattern1324Overlap_start_zero
  · exact pattern1324Overlap_start_two

theorem pattern1324Overlap_irrefl :
    ∀ p : Fin 6,
      ¬ WindowPosetLess pattern1324 ({0, 2} : Finset ℕ) p p := by
  exact windowPosetLess_irrefl_of_labeling pattern1324 {0, 2}
    pattern1324OverlapWord pattern1324Overlap_strictLabeling

theorem pattern1324_clusterStarts :
    ClusterStarts 4 6 ({0, 2} : Finset ℕ) := by
  norm_num [ClusterStarts]

/-- The manuscript's two-copy `1324` obstruction on the actual six physical
positions.  Positions `1` and `4` receive the same strict label in a valid
labeling, so neither transitive poset direction can hold. -/
theorem pattern1324_not_isChainPattern :
    ¬ IsChainPattern pattern1324 := by
  intro hchain
  have htotal := hchain pattern1324_clusterStarts pattern1324Overlap_irrefl
  let p : Fin 6 := 1
  let q : Fin 6 := 4
  have hpq : p ≠ q := by decide
  rcases htotal p q hpq with hpqLess | hqpLess
  · have hlt := pattern1324Overlap_strictLabeling p q hpqLess
    have heq : pattern1324OverlapWord p =
        pattern1324OverlapWord q := by rfl
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hlt := pattern1324Overlap_strictLabeling q p hqpLess
    have heq : pattern1324OverlapWord q =
        pattern1324OverlapWord p := by rfl
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim

theorem pattern4_oriented_eq_increasing_or_1324
    (σ : Pattern 4)
    (hfirst : σ 0 = 0) (hlast : σ 3 = 3) :
    σ = Equiv.refl (Fin 4) ∨ σ = pattern1324 := by
  have h10 : (σ 1).val ≠ 0 := by
    intro h
    have heq : σ 1 = σ 0 := by
      apply Fin.ext
      simpa [hfirst] using h
    exact (by decide : (1 : Fin 4) ≠ 0) (σ.injective heq)
  have h13 : (σ 1).val ≠ 3 := by
    intro h
    have heq : σ 1 = σ 3 := by
      apply Fin.ext
      simpa [hlast] using h
    exact (by decide : (1 : Fin 4) ≠ 3) (σ.injective heq)
  have h1 : (σ 1).val = 1 ∨ (σ 1).val = 2 := by omega
  rcases h1 with h1 | h1
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · exact hfirst
    · apply Fin.ext
      simpa using h1
    · have h20 : (σ 2).val ≠ 0 := by
        intro h
        have heq : σ 2 = σ 0 := by
          apply Fin.ext
          simpa [hfirst] using h
        exact (by decide : (2 : Fin 4) ≠ 0) (σ.injective heq)
      have h21 : (σ 2).val ≠ 1 := by
        intro h
        have heq : σ 2 = σ 1 := by
          apply Fin.ext
          omega
        exact (by decide : (2 : Fin 4) ≠ 1) (σ.injective heq)
      have h23 : (σ 2).val ≠ 3 := by
        intro h
        have heq : σ 2 = σ 3 := by
          apply Fin.ext
          simpa [hlast] using h
        exact (by decide : (2 : Fin 4) ≠ 3) (σ.injective heq)
      apply Fin.ext
      change (σ 2).val = 2
      omega
    · exact hlast
  · right
    apply Equiv.ext
    intro x
    fin_cases x
    · exact hfirst
    · apply Fin.ext
      simpa [pattern1324] using h1
    · have h20 : (σ 2).val ≠ 0 := by
        intro h
        have heq : σ 2 = σ 0 := by
          apply Fin.ext
          simpa [hfirst] using h
        exact (by decide : (2 : Fin 4) ≠ 0) (σ.injective heq)
      have h22 : (σ 2).val ≠ 2 := by
        intro h
        have heq : σ 2 = σ 1 := by
          apply Fin.ext
          omega
        exact (by decide : (2 : Fin 4) ≠ 1) (σ.injective heq)
      have h23 : (σ 2).val ≠ 3 := by
        intro h
        have heq : σ 2 = σ 3 := by
          apply Fin.ext
          simpa [hlast] using h
        exact (by decide : (2 : Fin 4) ≠ 3) (σ.injective heq)
      apply Fin.ext
      change (σ 2).val = (pattern1324 2).val
      simp [pattern1324]
      omega
    · exact hlast

theorem stable_pattern4_oriented_eq_increasing
    (σ : Pattern 4) (hstable : IsStable σ)
    (hfirst : σ 0 = 0) (hlast : σ 3 = 3) :
    σ = Equiv.refl (Fin 4) := by
  rcases pattern4_oriented_eq_increasing_or_1324 σ hfirst hlast with
      hinc | h1324
  · exact hinc
  · have hchain : IsChainPattern σ :=
      (satisfiesSingleRepeatTest_iff_isChainPattern σ (by omega)).mp
        hstable.satisfiesSingleRepeatTest
    rw [h1324] at hchain
    exact (pattern1324_not_isChainPattern hchain).elim

/-- The length-four part of Proposition `prop:short`, including both endpoint
orientations. -/
theorem stable_pattern4_iff_monotone (σ : Pattern 4) :
    IsStable σ ↔
      σ = Equiv.refl (Fin 4) ∨ σ = (Fin.revPerm : Pattern 4) := by
  constructor
  · intro hstable
    have htest := hstable.satisfiesSingleRepeatTest
    rcases endpoint_orientation_of_singleRepeatTest σ (by omega) htest with
        horiented | hreversed
    · exact Or.inl
        (stable_pattern4_oriented_eq_increasing σ hstable
          horiented.1 horiented.2)
    · have htestComp := satisfiesSingleRepeatTest_complement htest
      have hstableComp := singleRepeatTest_implies_stable
        (complementPattern σ) (by omega) htestComp
      have hfirstRev : σ 0 = (3 : Fin 4) := by
        simpa [patternFirst, patternLast] using hreversed.1
      have hlastRev : σ 3 = (0 : Fin 4) := by
        simpa [patternFirst, patternLast] using hreversed.2
      have hfirstComp : complementPattern σ 0 = 0 := by
        simp [hfirstRev]
      have hlastComp : complementPattern σ 3 = 3 := by
        simp [hlastRev]
      have hcomp := stable_pattern4_oriented_eq_increasing
        (complementPattern σ) hstableComp hfirstComp hlastComp
      right
      apply Equiv.ext
      intro x
      have hx := DFunLike.congr_fun hcomp x
      have hx' : (σ x).rev = x := by
        simpa [complementPattern] using hx
      have := congrArg Fin.rev hx'
      simpa using this
  · rintro (rfl | rfl)
    · exact increasingPattern_isStable (by omega)
    · exact decreasingPattern_isStable (by omega)

theorem stable_pattern1_iff_monotone (σ : Pattern 1) :
    IsStable σ ↔
      σ = Equiv.refl (Fin 1) ∨ σ = (Fin.revPerm : Pattern 1) := by
  constructor
  · intro _
    exact Or.inl (Subsingleton.elim _ _)
  · intro _
    exact pattern_length_one_isStable σ

theorem stable_pattern2_iff_monotone (σ : Pattern 2) :
    IsStable σ ↔
      σ = Equiv.refl (Fin 2) ∨ σ = (Fin.revPerm : Pattern 2) := by
  constructor
  · intro hstable
    have htest := hstable.satisfiesSingleRepeatTest
    rcases endpoint_orientation_of_singleRepeatTest σ (by omega) htest with
        horiented | hreversed
    · left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [patternFirst, patternLast] using horiented.1
      · simpa [patternFirst, patternLast] using horiented.2
    · right
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [patternFirst, patternLast] using hreversed.1
      · simpa [patternFirst, patternLast] using hreversed.2
  · rintro (rfl | rfl)
    · exact increasingPattern_isStable (by omega)
    · exact decreasingPattern_isStable (by omega)

theorem stable_pattern3_iff_monotone (σ : Pattern 3) :
    IsStable σ ↔
      σ = Equiv.refl (Fin 3) ∨ σ = (Fin.revPerm : Pattern 3) := by
  constructor
  · intro hstable
    have htest := hstable.satisfiesSingleRepeatTest
    rcases endpoint_orientation_of_singleRepeatTest σ (by omega) htest with
        horiented | hreversed
    · left
      have h0 : σ 0 = (0 : Fin 3) := by
        simpa [patternFirst, patternLast] using horiented.1
      have h2 : σ 2 = (2 : Fin 3) := by
        simpa [patternFirst, patternLast] using horiented.2
      have h1 : σ 1 = (1 : Fin 3) := by
        apply Fin.ext
        have h10 : (σ 1).val ≠ 0 := by
          intro h
          have heq : σ 1 = σ 0 := by
            apply Fin.ext
            simpa [h0] using h
          exact (by decide : (1 : Fin 3) ≠ 0) (σ.injective heq)
        have h12 : (σ 1).val ≠ 2 := by
          intro h
          have heq : σ 1 = σ 2 := by
            apply Fin.ext
            simpa [h2] using h
          exact (by decide : (1 : Fin 3) ≠ 2) (σ.injective heq)
        omega
      apply Equiv.ext
      intro x
      fin_cases x
      · exact h0
      · exact h1
      · exact h2
    · right
      have h0 : σ 0 = (2 : Fin 3) := by
        simpa [patternFirst, patternLast] using hreversed.1
      have h2 : σ 2 = (0 : Fin 3) := by
        simpa [patternFirst, patternLast] using hreversed.2
      have h1 : σ 1 = (1 : Fin 3) := by
        apply Fin.ext
        have h10 : (σ 1).val ≠ 0 := by
          intro h
          have heq : σ 1 = σ 2 := by
            apply Fin.ext
            simpa [h2] using h
          exact (by decide : (1 : Fin 3) ≠ 2) (σ.injective heq)
        have h12 : (σ 1).val ≠ 2 := by
          intro h
          have heq : σ 1 = σ 0 := by
            apply Fin.ext
            simpa [h0] using h
          exact (by decide : (1 : Fin 3) ≠ 0) (σ.injective heq)
        omega
      apply Equiv.ext
      intro x
      fin_cases x
      · exact h0
      · exact h1
      · exact h2
  · rintro (rfl | rfl)
    · exact increasingPattern_isStable (by omega)
    · exact decreasingPattern_isStable (by omega)

/-- The complete `m ≤ 4` assertion of Proposition `prop:short`, with the
paper's implicit positive-length range made explicit. -/
theorem stable_pattern_at_most_four_iff_monotone
    {m : ℕ} (hmPos : 1 ≤ m) (hm : m ≤ 4) (σ : Pattern m) :
    IsStable σ ↔
      σ = Equiv.refl (Fin m) ∨ σ = (Fin.revPerm : Pattern m) := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact stable_pattern1_iff_monotone σ
  · exact stable_pattern2_iff_monotone σ
  · exact stable_pattern3_iff_monotone σ
  · exact stable_pattern4_iff_monotone σ

theorem isStable_complement_of_stable
    {m : ℕ} {σ : Pattern m} (hm : 2 ≤ m) (hstable : IsStable σ) :
    IsStable (complementPattern σ) := by
  exact singleRepeatTest_implies_stable (complementPattern σ) hm
    (satisfiesSingleRepeatTest_complement hstable.satisfiesSingleRepeatTest)

def pattern12345 : Pattern 5 := Equiv.refl (Fin 5)

def pattern54321 : Pattern 5 := Fin.revPerm

def pattern12435 : Pattern 5 :=
  counterfamilyPattern 5 (by omega)

/-- Literal zero-based `13245`, obtained by the manuscript's
reverse-complement operation from `12435`. -/
def pattern13245 : Pattern 5 :=
  complementPattern (reversePattern pattern12435)

def pattern54231 : Pattern 5 :=
  complementPattern pattern12435

def pattern53421 : Pattern 5 :=
  complementPattern pattern13245

theorem pattern12345_values :
    List.ofFn pattern12345 = [0, 1, 2, 3, 4] := by
  decide

theorem pattern54321_values :
    List.ofFn pattern54321 = [4, 3, 2, 1, 0] := by
  decide

theorem pattern12435_values :
    List.ofFn pattern12435 = [0, 1, 3, 2, 4] := by
  decide

theorem pattern13245_values :
    List.ofFn pattern13245 = [0, 2, 1, 3, 4] := by
  decide

theorem pattern54231_values :
    List.ofFn pattern54231 = [4, 3, 1, 2, 0] := by
  decide

theorem pattern53421_values :
    List.ofFn pattern53421 = [4, 2, 3, 1, 0] := by
  decide

theorem pattern12345_isStable : IsStable pattern12345 := by
  exact increasingPattern_isStable (by omega)

theorem pattern54321_isStable : IsStable pattern54321 := by
  exact decreasingPattern_isStable (by omega)

theorem pattern12435_isStable : IsStable pattern12435 := by
  exact counterfamily_isStable (m := 5) (by omega)

theorem pattern13245_isStable : IsStable pattern13245 := by
  exact isStable_complement_of_stable (by omega)
    (isStable_reverse pattern12435_isStable)

theorem pattern54231_isStable : IsStable pattern54231 := by
  exact isStable_complement_of_stable (by omega) pattern12435_isStable

theorem pattern53421_isStable : IsStable pattern53421 := by
  exact isStable_complement_of_stable (by omega) pattern13245_isStable

def shortStablePatterns5 : Finset (Pattern 5) :=
  {pattern12345, pattern54321, pattern12435,
    pattern13245, pattern54231, pattern53421}

theorem mem_shortStablePatterns5_isStable
    {σ : Pattern 5} (hσ : σ ∈ shortStablePatterns5) : IsStable σ := by
  simp only [shortStablePatterns5, Finset.mem_insert,
    Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pattern12345_isStable
  · exact pattern54321_isStable
  · exact pattern12435_isStable
  · exact pattern13245_isStable
  · exact pattern54231_isStable
  · exact pattern53421_isStable

def pattern13425 : Pattern 5 :=
  (Equiv.swap (2 : Fin 5) (3 : Fin 5)).trans
    (Equiv.swap (1 : Fin 5) (2 : Fin 5))

def pattern14235 : Pattern 5 :=
  (Equiv.swap (1 : Fin 5) (2 : Fin 5)).trans
    (Equiv.swap (2 : Fin 5) (3 : Fin 5))

def pattern14325 : Pattern 5 :=
  Equiv.swap (1 : Fin 5) (3 : Fin 5)

theorem pattern13425_values :
    List.ofFn pattern13425 = [0, 2, 3, 1, 4] := by decide

theorem pattern14235_values :
    List.ofFn pattern14235 = [0, 3, 1, 2, 4] := by decide

theorem pattern14325_values :
    List.ofFn pattern14325 = [0, 3, 2, 1, 4] := by decide

theorem twoOverlap5_clusterStarts :
    ClusterStarts 5 8 ({0, 3} : Finset ℕ) := by
  norm_num [ClusterStarts]

theorem twoOverlap5_not_isChainPattern_of_equal_label
    (σ : Pattern 5) (w : Word 8 8)
    (hzero : OccurrenceAt σ w 0) (hthree : OccurrenceAt σ w 3)
    (p q : Fin 8) (hpq : p ≠ q) (heq : w p = w q) :
    ¬ IsChainPattern σ := by
  have hlabel : IsStrictWindowLabeling σ ({0, 3} : Finset ℕ) w := by
    apply selected_occurrences_strict_labeling
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hzero
    · exact hthree
  have hirr : ∀ x : Fin 8,
      ¬ WindowPosetLess σ ({0, 3} : Finset ℕ) x x :=
    windowPosetLess_irrefl_of_labeling σ {0, 3} w hlabel
  intro hchain
  rcases hchain twoOverlap5_clusterStarts hirr p q hpq with hpqlt | hqplt
  · have hlt := hlabel p q hpqlt
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim
  · have hlt := hlabel q p hqplt
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim

def pattern13425OverlapWord : Word 8 8 :=
  ![0, 2, 3, 1, 4, 5, 2, 6]

def pattern14235OverlapWord : Word 8 8 :=
  ![0, 3, 1, 2, 5, 3, 4, 6]

def pattern14325OverlapWord : Word 8 8 :=
  ![0, 3, 2, 1, 4, 3, 2, 5]

theorem pattern13425_not_isChainPattern : ¬ IsChainPattern pattern13425 := by
  refine twoOverlap5_not_isChainPattern_of_equal_label pattern13425
    pattern13425OverlapWord ?_ ?_ (1 : Fin 8) (6 : Fin 8) (by decide) rfl
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide

theorem pattern14235_not_isChainPattern : ¬ IsChainPattern pattern14235 := by
  refine twoOverlap5_not_isChainPattern_of_equal_label pattern14235
    pattern14235OverlapWord ?_ ?_ (1 : Fin 8) (5 : Fin 8) (by decide) rfl
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide

theorem pattern14325_not_isChainPattern : ¬ IsChainPattern pattern14325 := by
  refine twoOverlap5_not_isChainPattern_of_equal_label pattern14325
    pattern14325OverlapWord ?_ ?_ (2 : Fin 8) (6 : Fin 8) (by decide) rfl
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · refine ⟨by omega, ?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 100000 in
/-- With endpoints fixed to `1` and `5`, the middle three letters have the
six literal orders listed here.  This is only the finite endpoint-reduction
step; the preceding two-window proofs decide which three can be stable. -/
theorem pattern5_oriented_eq_six
    (σ : Pattern 5) (hfirst : σ 0 = 0) (hlast : σ 4 = 4) :
    σ = pattern12345 ∨ σ = pattern12435 ∨ σ = pattern13245 ∨
      σ = pattern13425 ∨ σ = pattern14235 ∨ σ = pattern14325 := by
  revert σ
  decide

theorem stable_pattern5_oriented_eq_valid
    (σ : Pattern 5) (hstable : IsStable σ)
    (hfirst : σ 0 = 0) (hlast : σ 4 = 4) :
    σ = pattern12345 ∨ σ = pattern12435 ∨ σ = pattern13245 := by
  have hchain : IsChainPattern σ :=
    (satisfiesSingleRepeatTest_iff_isChainPattern σ (by omega)).mp
      hstable.satisfiesSingleRepeatTest
  rcases pattern5_oriented_eq_six σ hfirst hlast with
      h123 | h124 | h132 | h134 | h142 | h143
  · exact Or.inl h123
  · exact Or.inr (Or.inl h124)
  · exact Or.inr (Or.inr h132)
  · rw [h134] at hchain
    exact (pattern13425_not_isChainPattern hchain).elim
  · rw [h142] at hchain
    exact (pattern14235_not_isChainPattern hchain).elim
  · rw [h143] at hchain
    exact (pattern14325_not_isChainPattern hchain).elim

/-- The exact six-pattern length-five classification in equation
`eq:shortlist`. -/
theorem stable_pattern5_iff_shortlist (σ : Pattern 5) :
    IsStable σ ↔ σ ∈ shortStablePatterns5 := by
  constructor
  · intro hstable
    have htest := hstable.satisfiesSingleRepeatTest
    rcases endpoint_orientation_of_singleRepeatTest σ (by omega) htest with
        horiented | hreversed
    · have hfirst : σ 0 = 0 := by
        simpa [patternFirst, patternLast] using horiented.1
      have hlast : σ 4 = 4 := by
        simpa [patternFirst, patternLast] using horiented.2
      rcases stable_pattern5_oriented_eq_valid σ hstable hfirst hlast with
          h123 | h124 | h132
      · simp [shortStablePatterns5, h123]
      · simp [shortStablePatterns5, h124]
      · simp [shortStablePatterns5, h132]
    · have htestComp := satisfiesSingleRepeatTest_complement htest
      have hstableComp := singleRepeatTest_implies_stable
        (complementPattern σ) (by omega) htestComp
      have hfirstRev : σ 0 = (4 : Fin 5) := by
        simpa [patternFirst, patternLast] using hreversed.1
      have hlastRev : σ 4 = (0 : Fin 5) := by
        simpa [patternFirst, patternLast] using hreversed.2
      have hfirstComp : complementPattern σ 0 = 0 := by
        simp [hfirstRev]
      have hlastComp : complementPattern σ 4 = 4 := by
        simp [hlastRev]
      rcases stable_pattern5_oriented_eq_valid (complementPattern σ)
          hstableComp hfirstComp hlastComp with h123 | h124 | h132
      · have hsigma : σ = complementPattern pattern12345 := by
          calc
            σ = complementPattern (complementPattern σ) :=
              (complementPattern_complementPattern σ).symm
            _ = complementPattern pattern12345 := by rw [h123]
        have hsigma' : σ = pattern54321 := by
          simpa [pattern12345, pattern54321, complementPattern] using hsigma
        simp [shortStablePatterns5, hsigma']
      · have hsigma : σ = pattern54231 := by
          calc
            σ = complementPattern (complementPattern σ) :=
              (complementPattern_complementPattern σ).symm
            _ = complementPattern pattern12435 := by rw [h124]
            _ = pattern54231 := rfl
        simp [shortStablePatterns5, hsigma]
      · have hsigma : σ = pattern53421 := by
          calc
            σ = complementPattern (complementPattern σ) :=
              (complementPattern_complementPattern σ).symm
            _ = complementPattern pattern13245 := by rw [h132]
            _ = pattern53421 := rfl
        simp [shortStablePatterns5, hsigma]
  · exact mem_shortStablePatterns5_isStable

end

/-! ## The monomial ideal and formal series -/

section

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

noncomputable def seriesMonomialIdeal (S : Finset (σ →₀ ℕ)) :
    Ideal (MvPowerSeries σ R) :=
  Ideal.span ((fun g => monomial g (1 : R)) '' (S : Set (σ →₀ ℕ)))

def seriesSurvivorIdeal (S : Finset (σ →₀ ℕ)) :
    Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ v, (¬ ∃ g ∈ S, g ≤ v) → coeff v f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh v hv
    simp only [map_add, hf v hv, hh v hv, add_zero]
  smul_mem' := by
    classical
    intro a f hf v hv
    change coeff v (a * f) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have heq : p.1 + p.2 = v := Finset.mem_antidiagonal.mp hp
    have hle : p.2 ≤ v := by
      rw [← heq]
      exact le_add_left le_rfl
    have hnone : ¬ ∃ g ∈ S, g ≤ p.2 := by
      rintro ⟨g, hg, hgp⟩
      exact hv ⟨g, hg, hgp.trans hle⟩
    rw [hf p.2 hnone, mul_zero]

theorem seriesMonomialIdeal_le_survivor (S : Finset (σ →₀ ℕ)) :
    seriesMonomialIdeal (R := R) S ≤ seriesSurvivorIdeal S := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨g, hg, rfl⟩ v hv
  rw [coeff_monomial, ite_eq_right]
  intro heq
  subst v
  exact hv ⟨g, hg, le_rfl⟩

theorem seriesMonomialIdeal_mono {S T : Finset (σ →₀ ℕ)} (h : S ⊆ T) :
    seriesMonomialIdeal (R := R) S ≤ seriesMonomialIdeal T := by
  apply Ideal.span_mono
  exact Set.image_mono h

/-- Finite generator extraction, not a topological closure assertion. -/
theorem series_mem_monomialIdeal_iff (S : Finset (σ →₀ ℕ))
    (f : MvPowerSeries σ R) :
    f ∈ seriesMonomialIdeal S ↔
      ∀ v, (¬ ∃ g ∈ S, g ≤ v) → coeff v f = 0 := by
  classical
  constructor
  · exact fun hf => seriesMonomialIdeal_le_survivor S hf
  · induction S using Finset.induction_on generalizing f with
    | empty =>
        intro hf
        have hz : f = 0 := by
          apply MvPowerSeries.ext
          intro v
          exact (hf v (by simp)).trans (coeff_zero v).symm
        rw [hz]
        exact Ideal.zero_mem _
    | @insert g S hg ih =>
        intro hf
        let tail : MvPowerSeries σ R := fun v => coeff (v + g) f
        let part : MvPowerSeries σ R := monomial g 1 * tail
        have hpart (v : σ →₀ ℕ) :
            coeff v part = if g ≤ v then coeff v f else 0 := by
          dsimp [part]
          rw [coeff_monomial_mul]
          split_ifs with hgv
          · rw [one_mul]
            change coeff (v - g + g) f = coeff v f
            rw [tsub_add_cancel_of_le hgv]
          · rfl
        have hrest : f - part ∈ seriesMonomialIdeal S := by
          apply ih
          intro v hv
          rw [map_sub, hpart]
          by_cases hgv : g ≤ v
          · rw [ite_eq_left hgv, sub_self]
          · rw [ite_eq_right hgv, sub_zero]
            apply hf v
            rintro ⟨a, ha, hav⟩
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact hgv hav
            · exact hv ⟨a, ha, hav⟩
        have hgen : monomial g (1 : R) ∈ seriesMonomialIdeal (insert g S) :=
          Ideal.subset_span ⟨g, Finset.mem_insert_self _ _, rfl⟩
        have hpartmem : part ∈ seriesMonomialIdeal (insert g S) :=
          Ideal.mul_mem_right _ _ hgen
        have hrestmem : f - part ∈ seriesMonomialIdeal (insert g S) :=
          seriesMonomialIdeal_mono (Finset.subset_insert _ _) hrest
        simpa only [sub_add_cancel] using
          Ideal.add_mem (seriesMonomialIdeal (insert g S)) hrestmem hpartmem

end

/-! ### Literal Monomial Ideal -/

section

open MvPolynomial

def paperIdealGeneratorExponents (d : ℕ) : Set (Fin d →₀ ℕ) :=
  {v | (∃ i, v = Finsupp.single i 3) ∨
    ∃ i j, i < j ∧ v = Finsupp.single i 2 + Finsupp.single j 2}

noncomputable def paperMonomialIdeal (d : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPolynomial (Fin d) R) :=
  Ideal.span ((fun v => monomial v (1 : R)) '' paperIdealGeneratorExponents d)

theorem paperMonomialIdeal_displayed_generators (d : ℕ)
    (R : Type*) [CommRing R] :
    paperMonomialIdeal d R =
      Ideal.span (Set.range fun i : Fin d => (X i : MvPolynomial (Fin d) R) ^ 3) ⊔
      Ideal.span {p : MvPolynomial (Fin d) R |
        ∃ i j : Fin d, i < j ∧ p = X i ^ 2 * X j ^ 2} := by
  classical
  rw [paperMonomialIdeal, ← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · left
      exact ⟨i, X_pow_eq_monomial⟩
    · right
      refine ⟨i, j, hij, ?_⟩
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ⟨Finsupp.single i 3, Or.inl ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
    · refine ⟨Finsupp.single i 2 + Finsupp.single j 2,
        Or.inr ⟨i, j, hij, rfl⟩, ?_⟩
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem paperIdealGenerator_dominates_iff {d : ℕ} (v : Fin d →₀ ℕ) :
    (∃ g ∈ paperIdealGeneratorExponents d, g ≤ v) ↔
      (∃ i, 3 ≤ v i) ∨ ∃ i j, i < j ∧ 2 ≤ v i ∧ 2 ≤ v j := by
  classical
  constructor
  · rintro ⟨g, (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩), hle⟩
    · exact Or.inl ⟨i, Finsupp.single_le_iff.mp hle⟩
    · right
      refine ⟨i, j, hij, ?_, ?_⟩
      · have h := hle i
        simpa [Finsupp.single_apply, ne_of_gt hij] using h
      · have h := hle j
        simpa [Finsupp.single_apply, ne_of_lt hij] using h
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact ⟨Finsupp.single i 3, Or.inl ⟨i, rfl⟩,
        Finsupp.single_le_iff.mpr hi⟩
    · refine ⟨Finsupp.single i 2 + Finsupp.single j 2,
        Or.inr ⟨i, j, hij, rfl⟩, ?_⟩
      intro k
      by_cases hki : k = i
      · subst k
        simpa [Finsupp.single_apply, ne_of_gt hij] using hi
      · by_cases hkj : k = j
        · subst k
          simpa [Finsupp.single_apply, ne_of_lt hij] using hj
        · simp [hki, hkj]

theorem quotientSurviving_iff_no_bad_exponents {d : ℕ} (k : Fin d → ℕ) :
    IsQuotientSurvivingContent k ↔
      ¬ ((∃ i, 3 ≤ k i) ∨ ∃ i j, i < j ∧ 2 ≤ k i ∧ 2 ≤ k j) := by
  constructor
  · rintro (hs | ⟨a, ha, hother⟩) hbad
    · rcases hbad with ⟨i, hi⟩ | ⟨i, j, _, hi, _⟩
      · have h := hs i; omega
      · have h := hs i; omega
    · rcases hbad with ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩
      · by_cases hia : i = a
        · subst i; omega
        · have h := hother i hia; omega
      · by_cases hia : i = a
        · subst i
          have h := hother j (ne_of_gt hij)
          omega
        · have h := hother i hia
          omega
  · intro hbad
    by_cases hs : IsSquarefreeContent k
    · exact Or.inl hs
    · have hex : ∃ a, 2 ≤ k a := by
        by_contra h
        apply hs
        intro i
        have h' : ¬ 2 ≤ k i := fun hi => h ⟨i, hi⟩
        omega
      obtain ⟨a, ha⟩ := hex
      have ha3 : ¬ 3 ≤ k a := fun h => hbad (Or.inl ⟨a, h⟩)
      right
      refine ⟨a, by omega, ?_⟩
      intro j hja
      by_contra hj
      have hj2 : 2 ≤ k j := by omega
      rcases lt_or_gt_of_ne hja with hlt | hgt
      · exact hbad (Or.inr ⟨j, a, hlt, hj2, ha⟩)
      · exact hbad (Or.inr ⟨a, j, hgt, ha, hj2⟩)

/-- The previous survivor predicate is derived from divisibility by the
displayed generators, rather than used as an additional premise. -/
theorem paperIdeal_survivor_transport {d : ℕ} (v : Fin d →₀ ℕ) :
    IsQuotientSurvivingContent v ↔
      ¬ ∃ g ∈ paperIdealGeneratorExponents d, g ≤ v := by
  rw [paperIdealGenerator_dominates_iff, quotientSurviving_iff_no_bad_exponents]

theorem mem_paperMonomialIdeal_iff_coeff_zero {d : ℕ} {R : Type*}
    [CommRing R] (p : MvPolynomial (Fin d) R) :
    p ∈ paperMonomialIdeal d R ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → p.coeff v = 0 := by
  classical
  rw [paperMonomialIdeal, mem_ideal_span_monomial_image]
  constructor
  · intro hp v hv
    by_contra hcoeff
    have hmem : v ∈ p.support := mem_support_iff.mpr hcoeff
    exact (paperIdeal_survivor_transport v).mp hv (hp v hmem)
  · intro hp v hv
    by_contra hbad
    have hsurv := (paperIdeal_survivor_transport v).mpr hbad
    exact (mem_support_iff.mp hv) (hp v hsurv)

/-- Equality in the literal ideal quotient is exactly the coefficient
comparison used in the manuscript's quotient argument. -/
theorem paperIdeal_quotient_eq_iff {d : ℕ} {R : Type*} [CommRing R]
    (p q : MvPolynomial (Fin d) R) :
    Ideal.Quotient.mk (paperMonomialIdeal d R) p =
        Ideal.Quotient.mk (paperMonomialIdeal d R) q ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → p.coeff v = q.coeff v := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_paperMonomialIdeal_iff_coeff_zero]
  simp only [coeff_sub, sub_eq_zero]

end

/-! ### Literal Series Quotient -/

section

open MvPowerSeries

noncomputable def paperSeriesGenerators (d : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.univ.image fun i : Fin d => Finsupp.single i 3) ∪
    (((Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 < p.2).image
      fun p => Finsupp.single p.1 2 + Finsupp.single p.2 2)

theorem paperSeriesGenerators_coe (d : ℕ) :
    (paperSeriesGenerators d : Set (Fin d →₀ ℕ)) =
      paperIdealGeneratorExponents d := by
  classical
  ext v
  simp only [paperSeriesGenerators, Finset.mem_coe, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    paperIdealGeneratorExponents, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hv⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, j, hij, hv.symm⟩
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hv⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, j, hij, hv.symm⟩

noncomputable def paperSeriesIdeal (d : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPowerSeries (Fin d) R) :=
  seriesMonomialIdeal (paperSeriesGenerators d)

theorem paperSeriesIdeal_displayed_generators (d : ℕ)
    (R : Type*) [CommRing R] :
    paperSeriesIdeal d R =
      Ideal.span (Set.range fun i : Fin d => (X i : MvPowerSeries (Fin d) R) ^ 3) ⊔
      Ideal.span {p : MvPowerSeries (Fin d) R |
        ∃ i j : Fin d, i < j ∧ p = X i ^ 2 * X j ^ 2} := by
  classical
  rw [paperSeriesIdeal, seriesMonomialIdeal, paperSeriesGenerators_coe,
    ← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · left
      exact ⟨i, X_pow_eq i 3⟩
    · right
      refine ⟨i, j, hij, ?_⟩
      rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ⟨Finsupp.single i 3, Or.inl ⟨i, rfl⟩, (X_pow_eq i 3).symm⟩
    · refine ⟨Finsupp.single i 2 + Finsupp.single j 2,
        Or.inr ⟨i, j, hij, rfl⟩, ?_⟩
      rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

theorem mem_paperSeriesIdeal_iff_coeff_zero {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) :
    f ∈ paperSeriesIdeal d R ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → coeff v f = 0 := by
  rw [paperSeriesIdeal, series_mem_monomialIdeal_iff]
  have hsurv (v : Fin d →₀ ℕ) :
      (¬ ∃ g ∈ paperSeriesGenerators d, g ≤ v) ↔
        IsQuotientSurvivingContent v := by
    rw [paperIdeal_survivor_transport]
    change (¬ ∃ g ∈ (paperSeriesGenerators d : Set (Fin d →₀ ℕ)), g ≤ v) ↔ _
    rw [paperSeriesGenerators_coe]
  simp only [hsurv]

theorem paperSeriesIdeal_quotient_eq_iff {d : ℕ} {R : Type*} [CommRing R]
    (f g : MvPowerSeries (Fin d) R) :
    Ideal.Quotient.mk (paperSeriesIdeal d R) f =
        Ideal.Quotient.mk (paperSeriesIdeal d R) g ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → coeff v f = coeff v g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_paperSeriesIdeal_iff_coeff_zero]
  simp only [map_sub, sub_eq_zero]

/-- The polynomial and formal-series quotient comparisons agree on the
canonical polynomial inclusion. -/
theorem paperPolynomial_series_quotient_transport {d : ℕ} {R : Type*} [CommRing R]
    (p q : MvPolynomial (Fin d) R) :
    Ideal.Quotient.mk (paperSeriesIdeal d R) (p : MvPowerSeries (Fin d) R) =
        Ideal.Quotient.mk (paperSeriesIdeal d R) (q : MvPowerSeries (Fin d) R) ↔
      Ideal.Quotient.mk (paperMonomialIdeal d R) p =
        Ideal.Quotient.mk (paperMonomialIdeal d R) q := by
  rw [paperSeriesIdeal_quotient_eq_iff, paperIdeal_quotient_eq_iff]
  simp only [MvPolynomial.coeff_coe]

end

/-! ### Series Quotient Inverse -/

section

open MvPowerSeries

theorem quotientSurviving_degree_le {d : ℕ} {v : Fin d →₀ ℕ}
    (hv : IsQuotientSurvivingContent v) : v.degree ≤ 2 * d := by
  rw [Finsupp.degree_eq_sum]
  have hcoord : ∀ j, v j ≤ 2 := by
    rcases hv with h | ⟨a, ha, h⟩
    · intro j; exact (h j).trans (by omega)
    · intro j
      by_cases hja : j = a
      · simp [hja, ha]
      · exact (h j hja).trans (by omega)
  calc
    ∑ j, v j ≤ ∑ _j : Fin d, 2 := Finset.sum_le_sum fun j _ => hcoord j
    _ = 2 * d := by simp [Nat.mul_comm]

/-- A concrete uniform nilpotence exponent for any zero-constant series
after passage to I_d. No infinite sum in the quotient is used. -/
theorem paperSeriesQuotient_zeroConstant_pow {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) (hf : constantCoeff f = 0) :
    (Ideal.Quotient.mk (paperSeriesIdeal d R) f) ^ (2 * d + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    mem_paperSeriesIdeal_iff_coeff_zero]
  intro v hv
  exact coeff_eq_zero_of_constantCoeff_nilpotent
    (m := 1) (by simpa using hf) (by have h := quotientSurviving_degree_le hv; omega)

theorem paperSeriesQuotient_isUnit_of_constant_one
    {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) (hf : constantCoeff f = 1) :
    IsUnit (Ideal.Quotient.mk (paperSeriesIdeal d R) f) := by
  have hzero : constantCoeff (1 - f) = 0 := by simp [hf]
  have hnil : IsNilpotent (Ideal.Quotient.mk (paperSeriesIdeal d R) (1 - f)) :=
    ⟨2 * d + 1, paperSeriesQuotient_zeroConstant_pow (1 - f) hzero⟩
  have hu := hnil.isUnit_one_sub
  simpa only [map_sub, map_one, sub_sub_cancel] using hu

/-- Existence and uniqueness of the inverse asserted before Lemma 3.1. -/
theorem paperSeriesQuotient_inverse_exists_unique
    {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) (hf : constantCoeff f = 1) :
    ∃! g : MvPowerSeries (Fin d) R ⧸ paperSeriesIdeal d R,
      Ideal.Quotient.mk (paperSeriesIdeal d R) f * g = 1 := by
  obtain ⟨u, hu⟩ := paperSeriesQuotient_isUnit_of_constant_one f hf
  rw [← hu]
  refine ⟨↑u⁻¹, by simp, ?_⟩
  intro g hg
  apply u.isUnit.mul_left_cancel
  simpa using hg

theorem series_coeff_rename_permutation {d : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin d)) (f : MvPowerSeries (Fin d) R) (v : Fin d →₀ ℕ) :
    coeff v (rename π f) = coeff (v.mapDomain π.symm) f := by
  have hback : (v.mapDomain π.symm).embDomain π.toEmbedding = v := by
    ext j
    simp [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_equiv_apply]
  have h := coeff_embDomain_rename π.toEmbedding f (v.mapDomain π.symm)
  rw [hback] at h
  exact h

theorem paperSeriesIdeal_rename_mem {d : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin d)) (f : MvPowerSeries (Fin d) R)
    (hf : f ∈ paperSeriesIdeal d R) :
    rename π f ∈ paperSeriesIdeal d R := by
  rw [mem_paperSeriesIdeal_iff_coeff_zero] at hf ⊢
  intro v hv
  rw [series_coeff_rename_permutation]
  apply hf
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  change IsQuotientSurvivingContent (fun j => (v.mapDomain π.symm) j)
  rw [heq]
  exact quotientSurviving_permuteContent π.symm hv

noncomputable def paperSeriesQuotientRename {d : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin d)) :
    (MvPowerSeries (Fin d) R ⧸ paperSeriesIdeal d R) →+*
      (MvPowerSeries (Fin d) R ⧸ paperSeriesIdeal d R) :=
  Ideal.Quotient.lift (paperSeriesIdeal d R)
    ((Ideal.Quotient.mk (paperSeriesIdeal d R)).comp (rename π).toRingHom)
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (paperSeriesIdeal_rename_mem π f hf))

theorem paperSeriesQuotientRename_mk {d : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin d)) (f : MvPowerSeries (Fin d) R) :
    paperSeriesQuotientRename π (Ideal.Quotient.mk (paperSeriesIdeal d R) f) =
      Ideal.Quotient.mk (paperSeriesIdeal d R) (rename π f) := rfl

/-- The proof of inversion commuting with variable permutation in the actual
quotient. The inverse is any inverse of f, not a separately stipulated oracle. -/
theorem paperSeriesQuotient_inverse_permute
    {d : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) (hf : constantCoeff f = 1)
    (π : Equiv.Perm (Fin d))
    (hsym : Ideal.Quotient.mk (paperSeriesIdeal d R) (rename π f) =
      Ideal.Quotient.mk (paperSeriesIdeal d R) f)
    (g : MvPowerSeries (Fin d) R ⧸ paperSeriesIdeal d R)
    (hg : Ideal.Quotient.mk (paperSeriesIdeal d R) f * g = 1) :
    paperSeriesQuotientRename π g = g := by
  apply (paperSeriesQuotient_isUnit_of_constant_one f hf).mul_left_cancel
  have h := congrArg (paperSeriesQuotientRename π) hg
  rw [map_mul, map_one, paperSeriesQuotientRename_mk, hsym] at h
  exact h.trans hg.symm

end

/-! ### Literal Cluster Polynomial -/

section

open MvPolynomial

noncomputable def wordContentExponent {n d : ℕ} (w : Word n d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (content w)

theorem wordContentExponent_eq_iff {n d : ℕ} (w : Word n d) (v : Fin d →₀ ℕ) :
    wordContentExponent w = v ↔ ∀ j, content w j = v j := by
  constructor
  · intro h j
    exact congrArg (fun e : Fin d →₀ ℕ => e j) h
  · intro h
    exact Finsupp.ext h

noncomputable def windowStrictPolynomial {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) : MvPolynomial (Fin d) ℚ :=
  ∑ w ∈ strictWindowLabelWords σ S n d, monomial (wordContentExponent w) 1

noncomputable def clusterLiteralPolynomial {m : ℕ} (σ : Pattern m)
    (n d r : ℕ) : MvPolynomial (Fin d) ℚ :=
  ∑ S ∈ clusterStartSets m n r, windowStrictPolynomial σ S n d

theorem windowStrictPolynomial_coefficient {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ) (v : Fin d →₀ ℕ) :
    (windowStrictPolynomial σ S n d).coeff v =
      (strictWindowLabelContentCount σ S n d v : ℚ) := by
  classical
  simp only [windowStrictPolynomial, coeff_sum, coeff_monomial,
    wordContentExponent_eq_iff]
  simp only [strictWindowLabelContentCount, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Exact coefficient of the literal sum of K_P over physical start sets.
No summand is replaced by an isomorphism class or a surrogate poset. -/
theorem clusterLiteralPolynomial_coefficient {m n d r : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) :
    (clusterLiteralPolynomial σ n d r).coeff v =
      (clusterCoefficient σ n d v r : ℚ) := by
  classical
  simp only [clusterLiteralPolynomial, coeff_sum, windowStrictPolynomial_coefficient]
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount]
  simp

theorem coeff_rename_content_permutation {d : ℕ}
    (π : Equiv.Perm (Fin d)) (p : MvPolynomial (Fin d) ℚ) (v : Fin d →₀ ℕ) :
    (rename π p).coeff v = p.coeff (v.mapDomain π.symm) := by
  have hback : (v.mapDomain π.symm).mapDomain π = v := by
    ext j
    simp [Finsupp.mapDomain_equiv_apply]
  have h := coeff_rename_mapDomain π π.injective p (v.mapDomain π.symm)
  rw [hback] at h
  exact h

/-- Degree-bounded Lemma 3.1 in the actual polynomial ideal quotient, with
the generator/survivor equivalence and coefficient bridge both consumed. -/
theorem clusterLiteralPolynomial_quotient_invariant_through
    {m n d L r : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ L) (hn : n ≤ L)
    (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperMonomialIdeal d ℚ)
        (rename π (clusterLiteralPolynomial σ n d r)) =
      Ideal.Quotient.mk (paperMonomialIdeal d ℚ)
        (clusterLiteralPolynomial σ n d r) := by
  apply (paperIdeal_quotient_eq_iff _ _).mpr
  intro v hv
  rw [coeff_rename_content_permutation, clusterLiteralPolynomial_coefficient,
    clusterLiteralPolynomial_coefficient]
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  have hc := singleRepeatTestThrough_clusterCoefficient_permute_of_surviving
    htest (by omega) hn v π.symm hv r
  have hc' : clusterCoefficient σ n d (v.mapDomain π.symm) r =
      clusterCoefficient σ n d v r := by
    change clusterCoefficient σ n d (fun j => (v.mapDomain π.symm) j) r = _
    rw [heq]
    exact hc.symm
  exact congrArg (fun a : ℕ => (a : ℚ)) hc'

/-- Unbounded single-repeat tests imply the quotient symmetry of every
homogeneous degree and mark coefficient of the literal cluster polynomial. -/
theorem clusterLiteralPolynomial_quotient_invariant
    {m n d r : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTest σ) (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperMonomialIdeal d ℚ)
        (rename π (clusterLiteralPolynomial σ n d r)) =
      Ideal.Quotient.mk (paperMonomialIdeal d ℚ)
        (clusterLiteralPolynomial σ n d r) := by
  apply clusterLiteralPolynomial_quotient_invariant_through σ hm
    (L := n) ?_ (Nat.le_refl n) π
  intro d n s _ hd a b
  exact htest d n s hd a b

end

/-! ### Occurrence, marked and cluster generating series -/

section

open MvPowerSeries

theorem word_content_total {n d : ℕ} (w : Word n d) :
    ∑ j, content w j = n := by
  classical
  simp only [content, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem wordContentExponent_degree {n d : ℕ} (w : Word n d) :
    (wordContentExponent w).degree = n := by
  rw [Finsupp.degree_eq_sum]
  exact word_content_total w

theorem clusterCoefficient_zero_of_wrong_degree
    {m n d r : ℕ} (σ : Pattern m) (v : Fin d →₀ ℕ) (hn : n ≠ v.degree) :
    clusterCoefficient σ n d v r = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have h := (mem_clusterCoefficientPairs_iff σ v q).mp hq
  have hv : wordContentExponent q.2 = v :=
    (wordContentExponent_eq_iff q.2 v).mpr h.2.2.2
  exact hn ((wordContentExponent_degree q.2).symm.trans (congrArg Finsupp.degree hv))

theorem markedCoefficient_zero_of_wrong_degree
    {m n d r : ℕ} (σ : Pattern m) (v : Fin d →₀ ℕ) (hn : n ≠ v.degree) :
    markedCoefficient (n := n) σ v r = 0 := by
  classical
  rw [← card_markedCoefficientSelections]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have h := (mem_markedCoefficientSelections_iff σ v q).mp hq
  have hv : wordContentExponent q.1 = v :=
    (wordContentExponent_eq_iff q.1 v).mpr h.1
  exact hn ((wordContentExponent_degree q.1).symm.trans (congrArg Finsupp.degree hv))

theorem clusterCoefficient_zero_of_too_many_marks
    {m n d r : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (hr : n + 1 < r) :
    clusterCoefficient σ n d k r = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hS := (Finset.mem_sigma.mp hq).1
  have hbound : q.1 ⊆ Finset.range (n + 1) :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard := Finset.card_le_card hbound
  have heq := (mem_clusterStartSets_iff q.1).mp hS
  rw [Finset.card_range, heq.2] at hcard
  omega

noncomputable def literalOccurrenceSeries {m : ℕ} (σ : Pattern m) (d : ℕ) :
    MvPowerSeries (Fin d) (Polynomial ℚ) :=
  fun v => ∑ w ∈ wordsWithContent v.degree d v,
    Polynomial.X ^ occurrenceCount σ w

noncomputable def literalMarkedSeries {m : ℕ} (σ : Pattern m) (d : ℕ) :
    MvPowerSeries (Fin d) (Polynomial ℚ) :=
  fun v => ∑ w ∈ wordsWithContent v.degree d v,
    (1 + Polynomial.X) ^ occurrenceCount σ w

noncomputable def literalClusterSeries {m : ℕ} (σ : Pattern m) (d : ℕ) :
    MvPowerSeries (Fin d) (Polynomial ℚ) :=
  fun v => ∑ r ∈ Finset.range (v.degree + 2),
    Polynomial.monomial r (clusterCoefficient σ v.degree d v r : ℚ)

theorem literalMarkedSeries_substitution {m : ℕ} (σ : Pattern m) (d : ℕ) :
    literalMarkedSeries σ d =
      MvPowerSeries.map (Polynomial.eval₂RingHom Polynomial.C (1 + Polynomial.X))
        (literalOccurrenceSeries σ d) := by
  classical
  apply MvPowerSeries.ext
  intro v
  rw [coeff_map]
  simp [literalMarkedSeries, literalOccurrenceSeries, coeff_apply]

theorem literalMarkedSeries_coefficient {m d : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalMarkedSeries σ d)).coeff r =
      (markedCoefficient (n := v.degree) σ v r : ℚ) := by
  classical
  simp only [literalMarkedSeries, coeff_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_one_add_X_pow, markedCoefficient_eq_sum_choose, Nat.cast_sum]

theorem literalClusterSeries_coefficient {m d : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalClusterSeries σ d)).coeff r =
      (clusterCoefficient σ v.degree d v r : ℚ) := by
  classical
  simp only [literalClusterSeries, coeff_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hr : r < v.degree + 2
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b hb hbr
      simp [hbr]
    · simp [hr]
  · rw [clusterCoefficient_zero_of_too_many_marks σ v (by omega)]
    norm_cast
    apply Finset.sum_eq_zero
    intro b hb
    have hbr : b ≠ r := by have := Finset.mem_range.mp hb; omega
    simp [hbr]

/-- Coefficients of the series are exactly coefficients of the literal
physical-start-set polynomial at each degree and mark count. -/
theorem literalClusterSeries_polynomial_coefficient {m d : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalClusterSeries σ d)).coeff r =
      (clusterLiteralPolynomial σ v.degree d r).coeff v := by
  rw [literalClusterSeries_coefficient, clusterLiteralPolynomial_coefficient]

theorem literalMarkedSeries_quotient_invariant
    {m d : ℕ} (σ : Pattern m) (htest : SatisfiesSingleRepeatTest σ)
    (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
        (rename π (literalMarkedSeries σ d)) =
      Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
        (literalMarkedSeries σ d) := by
  apply (paperSeriesIdeal_quotient_eq_iff _ _).mpr
  intro v hv
  rw [series_coeff_rename_permutation]
  apply Polynomial.ext
  intro r
  rw [literalMarkedSeries_coefficient, literalMarkedSeries_coefficient]
  have hdegree : (v.mapDomain π.symm).degree = v.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
    exact Equiv.sum_comp π v
  rw [hdegree]
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  have hc := singleRepeatTest_markedCoefficient_permute_of_surviving
    (n := v.degree) htest v π.symm hv r
  change (markedCoefficient (n := v.degree) σ (fun j => (v.mapDomain π.symm) j) r : ℚ) = _
  rw [heq, ← hc]

end

/-! ### Grouping the convolution by content and mark degree -/

section

noncomputable def boundedClusterEquivLowerSucc {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    BoundedClusterObject (n := n) σ k r ≃
      LowerBoundedClusterObject (n := n + 1) σ k r where
  toFun q := by
    have hq := (mem_boundedClusterPairs_iff σ k r q.1).mp q.2
    refine ⟨⟨q.1, (mem_boundedClusterPairs_iff σ k r q.1).mpr
      ⟨hq.1.trans (Nat.le_succ n), hq.2⟩⟩, ?_⟩
    change q.1.1 < n + 1
    omega
  invFun q := by
    have hq := (mem_boundedClusterPairs_iff σ k r q.1.1).mp q.1.2
    have hlt : q.1.1.1 < n + 1 := q.2
    exact ⟨q.1.1, (mem_boundedClusterPairs_iff σ k r q.1.1).mpr
      ⟨by omega, hq.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem clusterConvolutionCoefficient_eq_sum_statistics
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    clusterConvolutionCoefficient σ n k r =
      ∑ stats : LowerClusterStatistics (n := n + 1) k r,
        clusterCoefficient σ stats.1.val d
            stats.2.1.toContent stats.2.2.val *
          markedCoefficient
            (n := n - stats.1.val) σ
            (BoundedContent.residual k stats.2.1)
            (r - stats.2.2.val) := by
  classical
  have hlower :
      clusterConvolutionCoefficient σ n k r =
        ∑ q : LowerBoundedClusterObject (n := n + 1) σ k r,
          markedCoefficient
            (n := n - q.1.toLocalFactor.length) σ
            (removeFactorContent k q.1.toLocalFactor)
            (r - q.1.toLocalFactor.selected.card) := by
    unfold clusterConvolutionCoefficient
    exact Fintype.sum_equiv (boundedClusterEquivLowerSucc σ k r) _ _ (fun _ => rfl)
  have hgroup :
      clusterConvolutionCoefficient σ n k r =
        ∑ g : GroupedLowerClusterObject (n := n + 1) σ k r,
          markedCoefficient
            (n := n - g.1.1.val) σ
            (BoundedContent.residual k g.1.2.1)
            (r - g.1.2.2.val) := by
    rw [hlower]
    exact Fintype.sum_equiv
      (lowerBoundedClusterObjectEquivGrouped σ k r) _ _ (fun _ => rfl)
  rw [hgroup, Fintype.sum_sigma]
  apply Fintype.sum_congr
  rintro ⟨N, h, s⟩
  rw [show
      (∑ _q : {q : LowerBoundedClusterObject (n := n + 1) σ k r //
          lowerBoundedClusterStatistics q = (N, h, s)},
        markedCoefficient
          (n := n - N.val) σ (BoundedContent.residual k h) (r - s.val)) =
        Fintype.card (LowerClusterStatisticsFiber σ k r N h s) *
          markedCoefficient
            (n := n - N.val) σ (BoundedContent.residual k h) (r - s.val) by simp]
  rw [card_lowerStatisticsFiber_eq_clusterCoefficient σ k r N h s]

end

/-! ### Cauchy multiplication of the marked and cluster series -/

section

open MvPowerSeries

noncomputable def contentExponent {d : ℕ} (k : Fin d → ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k

@[simp] theorem contentExponent_apply {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    contentExponent k j = k j := rfl

noncomputable def boundedContentExponent {d : ℕ} {v : Fin d →₀ ℕ}
    (h : BoundedContent v) : Fin d →₀ ℕ :=
  contentExponent h.toContent

theorem boundedContentExponent_le {d : ℕ} {v : Fin d →₀ ℕ}
    (h : BoundedContent v) : boundedContentExponent h ≤ v := by
  intro j
  exact Nat.le_of_lt_succ (h j).isLt

theorem boundedContentExponent_residual {d : ℕ} {v : Fin d →₀ ℕ}
    (h : BoundedContent v) :
    contentExponent (BoundedContent.residual v h) = v - boundedContentExponent h := by
  ext j
  rfl

noncomputable def contentAntidiagonalEquiv {d : ℕ} (v : Fin d →₀ ℕ) :
    BoundedContent v ≃ ↥(Finset.antidiagonal v) where
  toFun h := ⟨(boundedContentExponent h, v - boundedContentExponent h),
    Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (boundedContentExponent_le h))⟩
  invFun p := fun j => ⟨p.1.1 j, by
    have h := congrArg (fun e : Fin d →₀ ℕ => e j) (Finset.mem_antidiagonal.mp p.2)
    change p.1.1 j + p.1.2 j = v j at h
    omega⟩
  left_inv h := by funext j; apply Fin.ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext j
      rfl
    · ext j
      have h := congrArg (fun e : Fin d →₀ ℕ => e j) (Finset.mem_antidiagonal.mp p.2)
      change p.1.1 j + p.1.2 j = v j at h
      change v j - p.1.1 j = p.1.2 j
      omega

theorem series_product_content_coefficient {d : ℕ}
    (F G : MvPowerSeries (Fin d) (Polynomial ℚ)) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (F * G)).coeff r =
      ∑ h : BoundedContent v, ∑ s : Fin (r + 1),
        (coeff (boundedContentExponent h) F).coeff s.val *
          (coeff (v - boundedContentExponent h) G).coeff (r - s.val) := by
  classical
  rw [coeff_mul, Polynomial.finsetSum_coeff, ← Finset.sum_coe_sort]
  rw [← (contentAntidiagonalEquiv v).sum_comp]
  apply Fintype.sum_congr
  intro h
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  rfl

theorem boundedContentExponent_degree_residual {d : ℕ} {v : Fin d →₀ ℕ}
    (h : BoundedContent v) :
    (v - boundedContentExponent h).degree =
      v.degree - (boundedContentExponent h).degree := by
  have heq := congrArg Finsupp.degree
    (add_tsub_cancel_of_le (boundedContentExponent_le h))
  rw [map_add] at heq
  omega

theorem clusterConvolutionCoefficient_eq_content_antidiagonal
    {m d : ℕ} (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    clusterConvolutionCoefficient σ v.degree v r =
      ∑ h : BoundedContent v, ∑ s : Fin (r + 1),
        clusterCoefficient σ (boundedContentExponent h).degree d
            (boundedContentExponent h) s.val *
          markedCoefficient (n := (v - boundedContentExponent h).degree) σ
            (v - boundedContentExponent h) (r - s.val) := by
  classical
  rw [clusterConvolutionCoefficient_eq_sum_statistics]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro h
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro s
  let N : Fin (v.degree + 1) :=
    ⟨(boundedContentExponent h).degree,
      Nat.lt_succ_of_le (Finsupp.degree_mono (boundedContentExponent_le h))⟩
  rw [Finset.sum_eq_single N]
  · rw [boundedContentExponent_degree_residual]
    rfl
  · intro M _ hMN
    have hwrong : M.val ≠ (boundedContentExponent h).degree := by
      intro hval
      apply hMN
      exact Fin.ext hval
    have hzero := clusterCoefficient_zero_of_wrong_degree (r := s.val) σ
      (boundedContentExponent h) hwrong
    change clusterCoefficient σ M.val d (boundedContentExponent h) s.val * _ = 0
    rw [hzero, zero_mul]
  · simp

/-- Multiplication by the literal cluster series is exactly the convolution
proved from the actual marked-word decomposition. -/
theorem literalClusterSeries_mul_marked_coefficient {m d : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalClusterSeries σ d * literalMarkedSeries σ d)).coeff r =
      (clusterConvolutionCoefficient σ v.degree v r : ℚ) := by
  rw [series_product_content_coefficient,
    clusterConvolutionCoefficient_eq_content_antidiagonal]
  simp only [literalClusterSeries_coefficient, literalMarkedSeries_coefficient,
    Nat.cast_sum, Nat.cast_mul]

end

/-! ### The inverse in the formal power series ring -/

section

open MvPowerSeries

noncomputable def literalE1Series (d : ℕ) : MvPowerSeries (Fin d) (Polynomial ℚ) :=
  ∑ j : Fin d, X j

theorem literalE1Series_mul_coefficient {d : ℕ}
    (F : MvPowerSeries (Fin d) (Polynomial ℚ)) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalE1Series d * F)).coeff r =
      ∑ j : Fin d, if 0 < v j then
        (coeff (v - Finsupp.single j 1) F).coeff r else 0 := by
  classical
  simp only [literalE1Series, Finset.sum_mul, map_sum,
    Polynomial.finsetSum_coeff, X_def, coeff_monomial_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < v j
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr hj), ite_eq_left hj, one_mul]
  · rw [ite_eq_right (by simpa only [Finsupp.single_le_iff] using! hj), ite_eq_right hj]
    simp

theorem literalE1Series_mul_marked_coefficient {m d : ℕ}
    (σ : Pattern m) (v : Fin d →₀ ℕ) (r : ℕ) :
    (coeff v (literalE1Series d * literalMarkedSeries σ d)).coeff r =
      (e1ConvolutionCoefficient σ v.degree v r : ℚ) := by
  classical
  rw [literalE1Series_mul_coefficient]
  cases hn : v.degree with
  | zero =>
      have hv : v = 0 := (Finsupp.degree_eq_zero_iff v).mp hn
      subst v
      simp [e1ConvolutionCoefficient]
  | succ n =>
      simp only [e1ConvolutionCoefficient, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 < v j
      · rw [ite_eq_left hj, ite_eq_left hj, literalMarkedSeries_coefficient]
        have hle : Finsupp.single j 1 ≤ v := Finsupp.single_le_iff.mpr hj
        have hsum := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single, hn] at hsum
        have hdeg : (v - Finsupp.single j 1).degree = n := by omega
        rw [hdeg]
        congr 2
        funext a
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
          removeSingletonContent]
        by_cases haj : a = j
        · subst a
          simp only [ite_true]
        · simp only [ite_eq_right haj, ite_eq_right (Ne.symm haj), Nat.sub_zero]
      · rw [ite_eq_right hj, ite_eq_right hj]

theorem literalMarkedSeries_constant_one {m d : ℕ}
    (σ : Pattern m) (hm : 0 < m) :
    constantCoeff (literalMarkedSeries σ d) = 1 := by
  apply Polynomial.ext
  intro r
  rw [← coeff_zero_eq_constantCoeff_apply, literalMarkedSeries_coefficient]
  simp [markedCoefficient_zero σ hm, Polynomial.coeff_one]

/-- The manuscript's marked-decomposition inverse, now in the actual
formal power series ring Q[t][[x₁,...,x_d]]. -/
theorem literalMarkedSeries_formal_inverse_pos {m d : ℕ}
    (σ : Pattern m) (hm : 0 < m) :
    (1 - literalE1Series d - literalClusterSeries σ d) *
      literalMarkedSeries σ d = 1 := by
  classical
  apply MvPowerSeries.ext
  intro v
  apply Polynomial.ext
  intro r
  rw [sub_mul, sub_mul, one_mul]
  simp only [map_sub, Polynomial.coeff_sub]
  rw [literalMarkedSeries_coefficient, literalE1Series_mul_marked_coefficient,
    literalClusterSeries_mul_marked_coefficient]
  have h := markedCoefficient_geometric_recurrence (n := v.degree) σ (by omega) v r
  have hrat : (markedCoefficient (n := v.degree) σ v r : ℚ) =
      (if v.degree = 0 ∧ (∀ j, v j = 0) ∧ r = 0 then 1 else 0) +
        (e1ConvolutionCoefficient σ v.degree v r : ℚ) +
        (clusterConvolutionCoefficient σ v.degree v r : ℚ) := by
    exact_mod_cast h
  have hz : (v.degree = 0 ∧ (∀ j, v j = 0) ∧ r = 0) ↔ v = 0 ∧ r = 0 := by
    constructor
    · rintro ⟨hd, _, hr⟩
      exact ⟨(Finsupp.degree_eq_zero_iff v).mp hd, hr⟩
    · rintro ⟨rfl, hr⟩
      simp [hr]
  simp only [hz] at hrat
  rw [hrat, coeff_one]
  by_cases hv : v = 0 <;> by_cases hr : r = 0 <;>
    simp [hv, hr, Polynomial.coeff_one]
  abel

theorem literalMarkedSeries_formal_inverse {m d : ℕ}
    (σ : Pattern m) (hm : 2 ≤ m) :
    (1 - literalE1Series d - literalClusterSeries σ d) *
      literalMarkedSeries σ d = 1 :=
  literalMarkedSeries_formal_inverse_pos σ (by omega)

theorem literalE1Series_rename {d : ℕ} (π : Equiv.Perm (Fin d)) :
    rename π (literalE1Series d) = literalE1Series d := by
  simp only [literalE1Series, map_sum, rename_X]
  exact Equiv.sum_comp π _

/-- Lemma 3.1. Uniqueness of the inverse in the quotient transfers symmetry
from the marked series to the cluster series. -/
theorem literalClusterSeries_quotient_invariant {m d : ℕ}
    (σ : Pattern m) (hm : 2 ≤ m) (htest : SatisfiesSingleRepeatTest σ)
    (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
        (rename π (literalClusterSeries σ d)) =
      Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
        (literalClusterSeries σ d) := by
  let q := Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
  have hmul : q (literalMarkedSeries σ d) *
      q (1 - literalE1Series d - literalClusterSeries σ d) = 1 := by
    rw [← map_mul, mul_comm, literalMarkedSeries_formal_inverse σ hm, map_one]
  have hinv := paperSeriesQuotient_inverse_permute (literalMarkedSeries σ d)
    (literalMarkedSeries_constant_one σ (by omega)) π
    (literalMarkedSeries_quotient_invariant σ htest π)
    (q (1 - literalE1Series d - literalClusterSeries σ d)) hmul
  change q (rename π (1 - literalE1Series d - literalClusterSeries σ d)) =
    q (1 - literalE1Series d - literalClusterSeries σ d) at hinv
  simp only [map_sub, map_one, literalE1Series_rename] at hinv
  exact (sub_right_inj.mp hinv)

end

/-! ### Truncating the quotient by total degree -/

section

open MvPowerSeries

noncomputable def seriesDegreeGenerators (d L : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin d) (L + 1)).toFinset.filter
    fun v => v.degree = L + 1

theorem mem_seriesDegreeGenerators {d L : ℕ} (v : Fin d →₀ ℕ) :
    v ∈ seriesDegreeGenerators d L ↔ v.degree = L + 1 := by
  classical
  simp only [seriesDegreeGenerators, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  omega

theorem seriesDegreeGenerator_dominates_iff {d L : ℕ} (v : Fin d →₀ ℕ) :
    (∃ g ∈ seriesDegreeGenerators d L, g ≤ v) ↔ L < v.degree := by
  constructor
  · rintro ⟨g, hg, hgv⟩
    have heq := (mem_seriesDegreeGenerators g).mp hg
    have hle := Finsupp.degree_mono hgv
    omega
  · intro hv
    obtain ⟨g, hgv, hg⟩ := Finsupp.exists_le_degree_eq v (L + 1) (by omega)
    exact ⟨g, (mem_seriesDegreeGenerators g).mpr hg, hgv⟩

theorem seriesDegreeIdeal_displayed_generators (d L : ℕ)
    (R : Type*) [CommRing R] :
    seriesMonomialIdeal (R := R) (seriesDegreeGenerators d L) =
      Ideal.span ((fun v : Fin d →₀ ℕ => monomial v (1 : R)) ''
        {v | L < v.degree}) := by
  apply le_antisymm
  · apply Ideal.span_mono
    apply Set.image_mono
    intro v hv
    have h := (mem_seriesDegreeGenerators v).mp hv
    change L < v.degree
    omega
  · apply Ideal.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    change monomial g (1 : R) ∈ seriesMonomialIdeal (seriesDegreeGenerators d L)
    rw [series_mem_monomialIdeal_iff]
    intro v hv
    classical
    rw [coeff_monomial, ite_eq_right]
    intro heq
    subst v
    exact hv ((seriesDegreeGenerator_dominates_iff g).mpr hg)

noncomputable def paperBoundedSeriesIdeal (d L : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPowerSeries (Fin d) R) :=
  seriesMonomialIdeal (paperSeriesGenerators d ∪ seriesDegreeGenerators d L)

theorem paperBoundedSeriesIdeal_displayed (d L : ℕ) (R : Type*) [CommRing R] :
    paperBoundedSeriesIdeal d L R =
      paperSeriesIdeal d R ⊔
        Ideal.span ((fun v : Fin d →₀ ℕ => monomial v (1 : R)) ''
          {v | L < v.degree}) := by
  rw [← seriesDegreeIdeal_displayed_generators]
  simp only [paperBoundedSeriesIdeal, paperSeriesIdeal, seriesMonomialIdeal,
    Finset.coe_union, Set.image_union, Ideal.span_union]

theorem mem_paperBoundedSeriesIdeal_iff {d L : ℕ} {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin d) R) :
    f ∈ paperBoundedSeriesIdeal d L R ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → v.degree ≤ L →
        coeff v f = 0 := by
  rw [paperBoundedSeriesIdeal, series_mem_monomialIdeal_iff]
  have hbad (v : Fin d →₀ ℕ) :
      (∃ g ∈ paperSeriesGenerators d ∪ seriesDegreeGenerators d L, g ≤ v) ↔
        (∃ g ∈ paperIdealGeneratorExponents d, g ≤ v) ∨ L < v.degree := by
    have hm (g : Fin d →₀ ℕ) :
        g ∈ paperSeriesGenerators d ↔ g ∈ paperIdealGeneratorExponents d := by
      change g ∈ (paperSeriesGenerators d : Set (Fin d →₀ ℕ)) ↔ _
      rw [paperSeriesGenerators_coe]
    simp only [Finset.mem_union, or_and_right, exists_or, hm]
    rw [seriesDegreeGenerator_dominates_iff]
  simp only [hbad, not_or, not_lt, ← paperIdeal_survivor_transport, and_imp]

theorem paperBoundedSeriesIdeal_quotient_eq_iff {d L : ℕ} {R : Type*} [CommRing R]
    (f g : MvPowerSeries (Fin d) R) :
    Ideal.Quotient.mk (paperBoundedSeriesIdeal d L R) f =
        Ideal.Quotient.mk (paperBoundedSeriesIdeal d L R) g ↔
      ∀ v : Fin d →₀ ℕ, IsQuotientSurvivingContent v → v.degree ≤ L →
        coeff v f = coeff v g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, mem_paperBoundedSeriesIdeal_iff]
  simp only [map_sub, sub_eq_zero]

/-- The bounded assertion of Lemma 3.1 in the literal additional quotient.
It consumes the original degree-local inverse recurrence and its actual
series-coefficient transport. -/
theorem literalClusterSeries_quotient_invariant_through
    {m d L : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ L) (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (Polynomial ℚ))
        (rename π (literalClusterSeries σ d)) =
      Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (Polynomial ℚ))
        (literalClusterSeries σ d) := by
  apply (paperBoundedSeriesIdeal_quotient_eq_iff _ _).mpr
  intro v hv hL
  rw [series_coeff_rename_permutation]
  apply Polynomial.ext
  intro r
  rw [literalClusterSeries_coefficient, literalClusterSeries_coefficient,
    Finsupp.degree_mapDomain]
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  have hc := singleRepeatTestThrough_clusterCoefficient_permute_of_surviving
    htest (by omega) hL v π.symm hv r
  change (clusterCoefficient σ v.degree d (fun j => (v.mapDomain π.symm) j) r : ℚ) = _
  rw [heq, ← hc]

end

/-! ### Literal Elementary -/

section

open MvPolynomial

noncomputable def subsetExponent {d : ℕ} (S : Finset (Fin d)) : Fin d →₀ ℕ :=
  ∑ j ∈ S, Finsupp.single j 1

theorem subsetExponent_apply {d : ℕ} (S : Finset (Fin d)) (j : Fin d) :
    subsetExponent S j = if j ∈ S then 1 else 0 := by
  classical
  simp [subsetExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem subsetExponent_injective {d : ℕ} :
    Function.Injective (subsetExponent (d := d)) := by
  intro S T h
  ext j
  have heq := congrArg (fun v : Fin d →₀ ℕ => v j) h
  simp only [subsetExponent_apply] at heq
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all

theorem elementaryContentCoefficient_nonzero_degree
    {d N : ℕ} (v : Fin d →₀ ℕ)
    (h : elementaryContentCoefficient N v ≠ 0) : v.degree = N := by
  classical
  unfold elementaryContentCoefficient at h
  split_ifs at h with hs
  · obtain ⟨S, hS, hv⟩ := hs
    rw [Finsupp.degree_eq_sum]
    simp only [hv]
    simpa using hS
  · exact False.elim (h rfl)

theorem elementaryPolynomial_coefficient {d : ℕ} (N : ℕ) (v : Fin d →₀ ℕ) :
    (esymm (Fin d) ℚ N).coeff v = (elementaryContentCoefficient N v : ℚ) := by
  classical
  rw [esymm_eq_sum_monomial]
  change (∑ S ∈ Finset.powersetCard N Finset.univ,
    monomial (subsetExponent S) (1 : ℚ)).coeff v = _
  rw [coeff_sum]
  simp only [coeff_monomial]
  unfold elementaryContentCoefficient
  by_cases h : ∃ S : Finset (Fin d), S.card = N ∧
      (v : Fin d → ℕ) = fun j => if j ∈ S then 1 else 0
  · rw [ite_eq_left h, Nat.cast_one]
    obtain ⟨S, hS, hv⟩ := h
    have hexp : subsetExponent S = v := by
      ext j
      rw [subsetExponent_apply]
      exact (congrFun hv j).symm
    rw [Finset.sum_eq_single S]
    · rw [ite_eq_left hexp]
    · intro T hT hTS
      rw [ite_eq_right]
      intro hTv
      exact hTS (subsetExponent_injective (hTv.trans hexp.symm))
    · simp [hS]
  · rw [ite_eq_right h, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro S hS
    rw [ite_eq_right]
    intro hexp
    apply h
    refine ⟨S, (Finset.mem_powersetCard_univ.mp hS), ?_⟩
    funext j
    rw [← hexp, subsetExponent_apply]

noncomputable def literalElementarySeries (d N : ℕ) : MvPowerSeries (Fin d) ℚ :=
  (esymm (Fin d) ℚ N : MvPowerSeries (Fin d) ℚ)

theorem literalElementarySeries_coefficient {d : ℕ} (N : ℕ) (v : Fin d →₀ ℕ) :
    MvPowerSeries.coeff v (literalElementarySeries d N) =
      (elementaryContentCoefficient N v : ℚ) := by
  rw [literalElementarySeries, coeff_coe, elementaryPolynomial_coefficient]

end

/-! ### Literal Generating Polynomial -/

section

noncomputable def chainClusterMarkPolynomial {m : ℕ} (σ : Pattern m) (N : ℕ) :
    Polynomial ℚ :=
  ∑ r ∈ Finset.Icc 1 (N - m + 1), Polynomial.monomial r (cNr σ N r : ℚ)

theorem chainClusterMarkPolynomial_coefficient {m : ℕ} (σ : Pattern m)
    (N r : ℕ) :
    (chainClusterMarkPolynomial σ N).coeff r = (cNr σ N r : ℚ) := by
  classical
  simp only [chainClusterMarkPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hr : r ∈ Finset.Icc 1 (N - m + 1)
  · rw [Finset.sum_eq_single r]
    · simp
    · intro s hs hsr
      simp [hsr]
    · exact fun h => False.elim (h hr)
  · have hz : cNr σ N r = 0 := by
      by_cases hzero : r = 0
      · subst r
        exact cNr_zeroMarks σ
      · exact cNr_eq_zero_of_markCount_gt_lengthBound σ
          (by simp only [Finset.mem_Icc] at hr; omega)
    rw [hz, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro s hs
    have hsr : s ≠ r := by intro h; subst s; exact hr hs
    simp [hsr]

/-- The finite polynomial sum in Proposition 4.1, before t=u-1. -/
noncomputable def chainClusterPolynomial {m : ℕ} (σ : Pattern m) (d : ℕ) :
    MvPolynomial (Fin d) (Polynomial ℚ) :=
  ∑ N ∈ Finset.Icc m d,
    MvPolynomial.C (chainClusterMarkPolynomial σ N) *
      MvPolynomial.map Polynomial.C (MvPolynomial.esymm (Fin d) ℚ N)

theorem chainClusterPolynomial_coefficient {m d : ℕ} (σ : Pattern m)
    (v : Fin d →₀ ℕ) (r : ℕ) :
    ((chainClusterPolynomial σ d).coeff v).coeff r =
      (cNr σ v.degree r * elementaryContentCoefficient v.degree v : ℕ) := by
  classical
  simp only [chainClusterPolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    elementaryPolynomial_coefficient, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C, chainClusterMarkPolynomial_coefficient]
  by_cases hv : v.degree ∈ Finset.Icc m d
  · rw [Finset.sum_eq_single v.degree]
    · simp only [Nat.cast_mul]
    · intro N hN hNv
      have he : elementaryContentCoefficient N v = 0 := by
        by_contra he
        exact hNv (elementaryContentCoefficient_nonzero_degree v he).symm
      simp [he]
    · exact fun h => False.elim (h hv)
  · have hz : cNr σ v.degree r * elementaryContentCoefficient v.degree v = 0 := by
      by_contra hz
      have hb := generalGFClusterTerm_nonzero_bounds σ v hz
      exact hv (Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩)
    rw [hz, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro N hN
    have he : elementaryContentCoefficient N v = 0 := by
      by_contra he
      have hn := elementaryContentCoefficient_nonzero_degree v he
      exact hv (hn.symm ▸ hN)
    simp [he]

/-- For a chain pattern the cluster series is a polynomial on every finite alphabet. -/
theorem IsChainPattern.literalClusterSeries_eq_polynomial
    {m d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) :
    literalClusterSeries σ d =
      (chainClusterPolynomial σ d : MvPowerSeries (Fin d) (Polynomial ℚ)) := by
  apply MvPowerSeries.ext
  intro v
  apply Polynomial.ext
  intro r
  rw [literalClusterSeries_coefficient, MvPolynomial.coeff_coe,
    chainClusterPolynomial_coefficient,
    hchain.clusterCoefficient_eq_cNr_mul_elementary]

end

/-! ### Substituting t = u − 1 -/

section

noncomputable def unmarkHom : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)

theorem unmark_literalMarkedSeries {m d : ℕ} (σ : Pattern m) :
    MvPowerSeries.map unmarkHom (literalMarkedSeries σ d) =
      literalOccurrenceSeries σ d := by
  classical
  apply MvPowerSeries.ext
  intro v
  rw [MvPowerSeries.coeff_map]
  simp [literalMarkedSeries, literalOccurrenceSeries, MvPowerSeries.coeff_apply,
    unmarkHom, Polynomial.eval₂_pow, Polynomial.eval₂_add]

theorem unmark_literalE1Series (d : ℕ) :
    MvPowerSeries.map unmarkHom (literalE1Series d) = literalE1Series d := by
  simp [literalE1Series]

theorem polynomial_map_series_transport {R S ι : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial ι R) :
    ((MvPolynomial.map f p) : MvPowerSeries ι S) =
      MvPowerSeries.map f (p : MvPowerSeries ι R) := by
  apply MvPowerSeries.ext
  intro v
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    MvPowerSeries.coeff_map, MvPolynomial.coeff_coe]

noncomputable def literalWeightedDenominator {m : ℕ} (σ : Pattern m) (d : ℕ) :
    MvPolynomial (Fin d) (Polynomial ℚ) :=
  1 - MvPolynomial.esymm (Fin d) (Polynomial ℚ) 1 -
    MvPolynomial.map unmarkHom (chainClusterPolynomial σ d)

theorem literalWeightedDenominator_coe {m d : ℕ} (σ : Pattern m) :
    (literalWeightedDenominator σ d : MvPowerSeries (Fin d) (Polynomial ℚ)) =
      1 - literalE1Series d -
        MvPowerSeries.map unmarkHom (chainClusterPolynomial σ d :
          MvPowerSeries (Fin d) (Polynomial ℚ)) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom
    (1 - MvPolynomial.esymm (Fin d) (Polynomial ℚ) 1 -
      MvPolynomial.map unmarkHom (chainClusterPolynomial σ d)) = _
  rw [map_sub, map_sub, map_one, MvPolynomial.esymm_one, map_sum]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, polynomial_map_series_transport, literalE1Series]

/-- Proposition 4.1, eq:generalGF, on the actual occurrence series. The
denominator has type MvPolynomial and is the exact finite overlap sum. -/
theorem IsChainPattern.literalWeightedGeneratingFunction_pos
    {m d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) (hm : 0 < m) :
    (literalWeightedDenominator σ d : MvPowerSeries (Fin d) (Polynomial ℚ)) *
      literalOccurrenceSeries σ d = 1 := by
  have h := congrArg (MvPowerSeries.map unmarkHom)
    (literalMarkedSeries_formal_inverse_pos (d := d) σ hm)
  rw [map_mul, map_sub, map_sub, map_one, unmark_literalE1Series,
    unmark_literalMarkedSeries, hchain.literalClusterSeries_eq_polynomial] at h
  rw [literalWeightedDenominator_coe]
  exact h

theorem IsChainPattern.literalWeightedGeneratingFunction
    {m d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) (hm : 2 ≤ m) :
    (literalWeightedDenominator σ d : MvPowerSeries (Fin d) (Polynomial ℚ)) *
      literalOccurrenceSeries σ d = 1 :=
  hchain.literalWeightedGeneratingFunction_pos (by omega)

end

/-! ### Prescribed positions and products of elementary polynomials -/

section

noncomputable def literalElementaryProduct (d : ℕ) (ells : List ℕ) :
    MvPolynomial (Fin d) ℚ :=
  (ells.map (MvPolynomial.esymm (Fin d) ℚ)).prod

theorem literalElementaryProduct_coefficient {d : ℕ} (ells : List ℕ)
    (v : Fin d →₀ ℕ) :
    (literalElementaryProduct d ells).coeff v =
      (elementaryProductCoefficient ells v : ℚ) := by
  classical
  induction ells generalizing v with
  | nil =>
      have hzero : (∀ j, v j = 0) ↔ v = 0 := by
        constructor
        · exact fun h => Finsupp.ext h
        · rintro rfl; simp
      simp only [literalElementaryProduct, List.map_nil, List.prod_nil,
        elementaryProductCoefficient, hzero, MvPolynomial.coeff_one,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp only [eq_comm]
  | cons ell ells ih =>
      change (MvPolynomial.esymm (Fin d) ℚ ell *
        literalElementaryProduct d ells).coeff v = _
      rw [MvPolynomial.coeff_mul, ← Finset.sum_coe_sort,
        ← (contentAntidiagonalEquiv v).sum_comp, elementaryProductCoefficient_cons]
      simp only [Nat.cast_sum, Nat.cast_mul]
      apply Fintype.sum_congr
      intro h
      rw [elementaryPolynomial_coefficient, ih]
      rfl

noncomputable def wordSetPolynomial {n d : ℕ} (W : Finset (Word n d)) :
    MvPolynomial (Fin d) ℚ :=
  ∑ w ∈ W, MvPolynomial.monomial (wordContentExponent w) 1

theorem wordSetPolynomial_coefficient {n d : ℕ} (W : Finset (Word n d))
    (v : Fin d →₀ ℕ) :
    (wordSetPolynomial W).coeff v =
      ((W.filter (fun w => ∀ j, content w j = v j)).card : ℚ) := by
  classical
  simp only [wordSetPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    wordContentExponent_eq_iff, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

noncomputable def literalPrescribedPolynomial {m : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (n d : ℕ) : MvPolynomial (Fin d) ℚ :=
  wordSetPolynomial (selectedConstraintWords σ S n d)

theorem literalPrescribedPolynomial_coefficient {m n d : ℕ} (σ : Pattern m)
    (S : Finset ℕ) (v : Fin d →₀ ℕ) :
    (literalPrescribedPolynomial σ S n d).coeff v =
      (selectedConstraintContentCount σ S n d v : ℚ) := by
  exact wordSetPolynomial_coefficient _ v

/-- Compatible branch of eq:product in the actual polynomial ring. The
literal witness supplies only compatibility; the equality holds on every
target alphabet, including an empty one. -/
theorem IsChainPattern.literalPrescribedPolynomial_eq_product
    {m n e d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ)
    (hm : 0 < m) (S : Finset ℕ) (w : Word n e)
    (hocc : ∀ i ∈ S, OccurrenceAt σ w i) :
    literalPrescribedPolynomial σ S n d =
      literalElementaryProduct d (prescribedFactorLengths n m S) := by
  apply MvPolynomial.ext
  intro v
  rw [literalPrescribedPolynomial_coefficient, literalElementaryProduct_coefficient,
    hchain.selectedConstraintContentCount_eq_prescribed hm S w hocc]
  rfl

theorem literalPrescribedPolynomial_zero_of_incompatible {m n d : ℕ}
    (σ : Pattern m) (S : Finset ℕ)
    (hnone : ¬ ∃ w : Word n d, ∀ i ∈ S, OccurrenceAt σ w i) :
    literalPrescribedPolynomial σ S n d = 0 := by
  have he : selectedConstraintWords σ S n d = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hnone ⟨w, by simpa [selectedConstraintWords] using hw⟩
  simp [literalPrescribedPolynomial, he, wordSetPolynomial]

end

/-! ### Finite Poset Chain -/

namespace FinitePosetChain

abbrev PosetLess {n : ℕ} (rel : Fin n → Fin n → Prop) (p q : Fin n) := rel p q

def IsStrictPosetLabeling {n d : ℕ} (rel : Fin n → Fin n → Prop)
    (w : Word n d) : Prop := ∀ p q, rel p q → w p < w q

noncomputable def strictPosetLabelWords {n : ℕ}
    (rel : Fin n → Fin n → Prop) (d : ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter (IsStrictPosetLabeling rel)

noncomputable def strictPosetLabelContentCount {n : ℕ}
    (rel : Fin n → Fin n → Prop) (d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ((strictPosetLabelWords rel d).filter fun w => ∀ j, content w j = k j).card

def PosetIsChain {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] : Prop :=
  ∀ p q : Fin n, p ≠ q →
    PosetLess rel p q ∨ PosetLess rel q p

theorem strictPosetLabeling_injective_of_chain
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (w : Word n d)
    (hchain : PosetIsChain (n := n) rel)
    (hlabel : IsStrictPosetLabeling rel w) : Function.Injective w := by
  intro p q hpq
  by_contra hpqne
  rcases hchain p q hpqne with hpqlt | hqplt
  · exact (ne_of_lt (hlabel p q hpqlt)) hpq
  · exact (ne_of_lt (hlabel q p hqplt)) hpq.symm

theorem strictPosetLabeling_range_card_eq
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (w : Word n d)
    (hchain : PosetIsChain (n := n) rel)
    (hlabel : IsStrictPosetLabeling rel w) :
    (Finset.univ.image w).card = n := by
  classical
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro p hp q hq hpq
    exact strictPosetLabeling_injective_of_chain rel w hchain hlabel hpq

theorem strictPosetLabeling_length_le_alphabet
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (w : Word n d)
    (hchain : PosetIsChain (n := n) rel)
    (hlabel : IsStrictPosetLabeling rel w) : n ≤ d := by
  have hinj := strictPosetLabeling_injective_of_chain rel w hchain hlabel
  simpa using Fintype.card_le_of_injective w hinj

theorem strictPosetLabeling_content_le_one
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (w : Word n d)
    (hchain : PosetIsChain (n := n) rel)
    (hlabel : IsStrictPosetLabeling rel w) (j : Fin d) :
    content w j ≤ 1 := by
  classical
  have hinj := strictPosetLabeling_injective_of_chain rel w hchain hlabel
  unfold content
  by_cases hp : ∃ p : Fin n, w p = j
  · rcases hp with ⟨p, hp⟩
    have hsub : (Finset.univ.filter fun i : Fin n => w i = j) ⊆ {p} := by
      intro q hq
      have hqj : w q = j := (Finset.mem_filter.mp hq).2
      have hqp : q = p := hinj (hqj.trans hp.symm)
      simp [hqp]
    calc
      (Finset.univ.filter fun i : Fin n => w i = j).card ≤ ({p} : Finset (Fin n)).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton p
  · have hempty : (Finset.univ.filter fun i : Fin n => w i = j) = ∅ := by
      ext p
      constructor
      · intro hpj
        exact (hp ⟨p, (Finset.mem_filter.mp hpj).2⟩).elim
      · intro hpj
        simp at hpj
    rw [hempty]
    simp

theorem strictPosetLabelContentCount_zero_of_repetition
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hchain : PosetIsChain (n := n) rel) (k : Fin d → ℕ)
    (j : Fin d) (hkj : 1 < k j) :
    strictPosetLabelContentCount rel d k = 0 := by
  classical
  unfold strictPosetLabelContentCount
  rw [Finset.card_eq_zero]
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, strictPosetLabelWords,
      Finset.mem_univ, true_and] at hw
    have hle := strictPosetLabeling_content_le_one rel w hchain hw.1 j
    have heq := hw.2 j
    omega
  · intro hw
    simp at hw

noncomputable def posetLowerSet {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (p : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun q => PosetLess rel q p

theorem mem_posetLowerSet_iff {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] (p q : Fin n) :
    q ∈ posetLowerSet rel p ↔ PosetLess rel q p := by
  classical
  simp [posetLowerSet]

theorem posetLess_trans {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel] {p q r : Fin n}
    (hpq : PosetLess rel p q)
    (hqr : PosetLess rel q r) :
    PosetLess rel p r :=
  IsTrans.trans p q r hpq hqr

theorem posetLowerSet_ssubset_of_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    {p q : Fin n} (hpq : PosetLess rel p q) :
    posetLowerSet rel p ⊂ posetLowerSet rel q := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro r hr
    exact (mem_posetLowerSet_iff rel q r).mpr
      (posetLess_trans rel
        ((mem_posetLowerSet_iff rel p r).mp hr) hpq)
  · intro heq
    have hpInQ : p ∈ posetLowerSet rel q :=
      (mem_posetLowerSet_iff rel q p).mpr hpq
    have hpInP : p ∈ posetLowerSet rel p := heq ▸ hpInQ
    exact hirr p ((mem_posetLowerSet_iff rel p p).mp hpInP)

theorem posetLowerSet_card_lt_of_less
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    {p q : Fin n} (hpq : PosetLess rel p q) :
    (posetLowerSet rel p).card < (posetLowerSet rel q).card := by
  exact Finset.card_lt_card
    (posetLowerSet_ssubset_of_less rel hirr hpq)

theorem posetLowerSet_card_lt_length
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (p : Fin n) : (posetLowerSet rel p).card < n := by
  classical
  have hsub : posetLowerSet rel p ⊆ (Finset.univ : Finset (Fin n)) :=
    fun q hq => Finset.mem_univ q
  have hne : posetLowerSet rel p ≠ (Finset.univ : Finset (Fin n)) := by
    intro heq
    have hp : p ∈ posetLowerSet rel p := heq.symm ▸ Finset.mem_univ p
    exact hirr p ((mem_posetLowerSet_iff rel p p).mp hp)
  have hss : posetLowerSet rel p ⊂ (Finset.univ : Finset (Fin n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hcard := Finset.card_lt_card hss
  simpa using hcard

noncomputable def posetChainRankWord
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p) : Word n n :=
  fun p => ⟨(posetLowerSet rel p).card,
    posetLowerSet_card_lt_length rel hirr p⟩

theorem posetChainRankWord_strict_labeling
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p) :
    IsStrictPosetLabeling rel (posetChainRankWord rel hirr) := by
  intro p q hpq
  exact posetLowerSet_card_lt_of_less rel hirr hpq

theorem posetChainRankWord_injective
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) :
    Function.Injective (posetChainRankWord rel hirr) := by
  exact strictPosetLabeling_injective_of_chain rel
    (posetChainRankWord rel hirr) hchain
    (posetChainRankWord_strict_labeling rel hirr)

theorem posetChainRankWord_content_one
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) (j : Fin n) :
    content (posetChainRankWord rel hirr) j = 1 := by
  classical
  have hinj := posetChainRankWord_injective rel hirr hchain
  have hsurj : Function.Surjective (posetChainRankWord rel hirr) :=
    Finite.surjective_of_injective hinj
  rcases hsurj j with ⟨p, hp⟩
  unfold content
  have hfilter :
      (Finset.univ.filter fun q : Fin n =>
        posetChainRankWord rel hirr q = j) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hq
      exact hinj (hq.trans hp.symm)
    · intro hq
      subst q
      exact hp
  rw [hfilter]
  exact Finset.card_singleton p

theorem strictPosetLabelContentCount_pos_all_one
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) :
    0 < strictPosetLabelContentCount rel n (fun _ => 1) := by
  classical
  unfold strictPosetLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨posetChainRankWord rel hirr, ?_⟩
  simp only [Finset.mem_filter, strictPosetLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨posetChainRankWord_strict_labeling rel hirr,
    posetChainRankWord_content_one rel hirr hchain⟩

theorem posetLess_iff_rank_lt
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) (p q : Fin n) :
    PosetLess rel p q ↔
      posetChainRankWord rel hirr p < posetChainRankWord rel hirr q := by
  constructor
  · exact posetLowerSet_card_lt_of_less rel hirr
  · intro hpq
    have hpqne : p ≠ q := by
      intro heq
      subst q
      exact (lt_irrefl _ hpq)
    rcases hchain p q hpqne with hpqRel | hqpRel
    · exact hpqRel
    · have hreverse := posetLowerSet_card_lt_of_less rel hirr hqpRel
      exact (lt_asymm hpq hreverse).elim

theorem posetLess_iff_label_lt
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hchain : PosetIsChain (n := n) rel)
    (w : Word n d) (hlabel : IsStrictPosetLabeling rel w)
    (p q : Fin n) :
    PosetLess rel p q ↔ w p < w q := by
  constructor
  · exact hlabel p q
  · intro hpq
    have hpqne : p ≠ q := by
      intro heq
      subst q
      exact (lt_irrefl _ hpq)
    rcases hchain p q hpqne with hpqRel | hqpRel
    · exact hpqRel
    · exact (lt_asymm hpq (hlabel q p hqpRel)).elim

theorem strictPosetLabeling_lower_value_card
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hchain : PosetIsChain (n := n) rel)
    (w : Word n n) (hlabel : IsStrictPosetLabeling rel w)
    (p : Fin n) :
    (Finset.univ.filter fun q : Fin n => w q < w p).card = (w p).val := by
  classical
  have hinj := strictPosetLabeling_injective_of_chain rel w hchain hlabel
  have hsurj : Function.Surjective w := Finite.surjective_of_injective hinj
  let A := Finset.univ.filter fun q : Fin n => w q < w p
  have himage : A.image w = Finset.Iio (w p) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hq).2
    · intro hy
      rcases hsurj y with ⟨q, hqy⟩
      apply Finset.mem_image.mpr
      refine ⟨q, ?_, hqy⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ q, hqy ▸ Finset.mem_Iio.mp hy⟩
  have hcardImage : (A.image w).card = A.card :=
    Finset.card_image_iff.mpr (fun x hx y hy hxy => hinj hxy)
  calc
    (Finset.univ.filter fun q : Fin n => w q < w p).card = A.card := rfl
    _ = (A.image w).card := hcardImage.symm
    _ = (Finset.Iio (w p)).card := congrArg Finset.card himage
    _ = (w p).val := by simp

theorem strictPosetLabeling_eq_rankWord
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (w : Word n n) (hlabel : IsStrictPosetLabeling rel w) :
    w = posetChainRankWord rel hirr := by
  funext p
  apply Fin.ext
  have hset : posetLowerSet rel p =
      Finset.univ.filter fun q : Fin n => w q < w p := by
    ext q
    simp only [mem_posetLowerSet_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact posetLess_iff_label_lt rel hchain w hlabel q p
  calc
    (w p).val = (Finset.univ.filter fun q : Fin n => w q < w p).card :=
      (strictPosetLabeling_lower_value_card rel hchain w hlabel p).symm
    _ = (posetLowerSet rel p).card := congrArg Finset.card hset.symm
    _ = (posetChainRankWord rel hirr p).val := rfl

theorem strictPosetLabelContentCount_all_one
    {n : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) :
    strictPosetLabelContentCount rel n (fun _ => 1) = 1 := by
  classical
  unfold strictPosetLabelContentCount
  have hset :
      (strictPosetLabelWords rel n).filter
          (fun w => ∀ j, content w j = 1) =
        {posetChainRankWord rel hirr} := by
    ext w
    simp only [Finset.mem_filter, strictPosetLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictPosetLabeling_eq_rankWord rel hirr hchain w hw.1
    · intro hw
      subst w
      exact ⟨posetChainRankWord_strict_labeling rel hirr,
        posetChainRankWord_content_one rel hirr hchain⟩
  rw [hset]
  exact Finset.card_singleton _

noncomputable def posetChainSupportWord
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (A : Finset (Fin d)) (hA : A.card = n) : Word n d :=
  fun p => A.orderEmbOfFin hA (posetChainRankWord rel hirr p)

theorem posetChainSupportWord_strict_labeling
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (A : Finset (Fin d)) (hA : A.card = n) :
    IsStrictPosetLabeling rel
      (posetChainSupportWord rel hirr A hA) := by
  intro p q hpq
  exact (A.orderEmbOfFin hA).lt_iff_lt.mpr
    (posetLowerSet_card_lt_of_less rel hirr hpq)

theorem posetChainSupportWord_injective
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Function.Injective (posetChainSupportWord rel hirr A hA) := by
  exact strictPosetLabeling_injective_of_chain rel
    (posetChainSupportWord rel hirr A hA) hchain
    (posetChainSupportWord_strict_labeling rel hirr A hA)

theorem posetChainSupportWord_range
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Finset.univ.image (posetChainSupportWord rel hirr A hA) = A := by
  classical
  have hrankSurj : Function.Surjective (posetChainRankWord rel hirr) :=
    Finite.surjective_of_injective
      (posetChainRankWord_injective rel hirr hchain)
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    exact A.orderEmbOfFin_mem hA _
  · intro hj
    let r : Fin n := (A.orderIsoOfFin hA).symm ⟨j, hj⟩
    rcases hrankSurj r with ⟨p, hp⟩
    apply Finset.mem_image.mpr
    refine ⟨p, Finset.mem_univ p, ?_⟩
    change A.orderEmbOfFin hA (posetChainRankWord rel hirr p) = j
    rw [hp]
    exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨j, hj⟩)

theorem posetChainSupportWord_content
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n) (j : Fin d) :
    content (posetChainSupportWord rel hirr A hA) j =
      if j ∈ A then 1 else 0 := by
  classical
  let w := posetChainSupportWord rel hirr A hA
  have hinj : Function.Injective w :=
    posetChainSupportWord_injective rel hirr hchain A hA
  by_cases hj : j ∈ A
  · have hjRange : j ∈ Finset.univ.image w := by
      rw [posetChainSupportWord_range rel hirr hchain A hA]
      exact hj
    rcases Finset.mem_image.mp hjRange with ⟨p, hp, hpj⟩
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hq
        exact hinj (hq.trans hpj.symm)
      · intro hq
        subst q
        exact hpj
    rw [hfilter]
    simp [hj]
  · have hnone : ∀ p : Fin n, w p ≠ j := by
      intro p hpj
      apply hj
      have hpRange : w p ∈ Finset.univ.image w :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      rw [posetChainSupportWord_range rel hirr hchain A hA] at hpRange
      exact hpj ▸ hpRange
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = ∅ := by
      ext q
      constructor
      · intro hq
        exact (hnone q (Finset.mem_filter.mp hq).2).elim
      · intro hq
        simp at hq
    rw [hfilter]
    simp [hj]

theorem strictPosetLabelContentCount_pos_support
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n) :
    0 < strictPosetLabelContentCount rel d
      (fun j => if j ∈ A then 1 else 0) := by
  classical
  unfold strictPosetLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨posetChainSupportWord rel hirr A hA, ?_⟩
  simp only [Finset.mem_filter, strictPosetLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨posetChainSupportWord_strict_labeling rel hirr A hA,
    posetChainSupportWord_content rel hirr hchain A hA⟩

theorem strictPosetLabeling_mem_support_of_content
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (w : Word n d) (A : Finset (Fin d))
    (hcontent : ∀ j, content w j = if j ∈ A then 1 else 0)
    (p : Fin n) : w p ∈ A := by
  classical
  by_contra hnot
  have hzero : content w (w p) = 0 := by simpa [hnot] using hcontent (w p)
  have hpos : 0 < content w (w p) := by
    unfold content
    apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  omega

theorem strictPosetLabeling_eq_supportWord
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n)
    (w : Word n d) (hlabel : IsStrictPosetLabeling rel w)
    (hcontent : ∀ j, content w j = if j ∈ A then 1 else 0) :
    w = posetChainSupportWord rel hirr A hA := by
  let wA : Word n n := fun p =>
    (A.orderIsoOfFin hA).symm
      ⟨w p, strictPosetLabeling_mem_support_of_content
        rel w A hcontent p⟩
  have hlabelA : IsStrictPosetLabeling rel wA := by
    intro p q hpq
    exact (A.orderIsoOfFin hA).symm.lt_iff_lt.mpr (hlabel p q hpq)
  have heq : wA = posetChainRankWord rel hirr :=
    strictPosetLabeling_eq_rankWord rel hirr hchain wA hlabelA
  funext p
  have hp := congrFun heq p
  have hp' : (A.orderIsoOfFin hA).symm
        ⟨w p, strictPosetLabeling_mem_support_of_content
          rel w A hcontent p⟩ =
      posetChainRankWord rel hirr p := by
    simpa [wA] using hp
  calc
    w p = ((A.orderIsoOfFin hA)
        ((A.orderIsoOfFin hA).symm
          ⟨w p, strictPosetLabeling_mem_support_of_content
            rel w A hcontent p⟩)).val := by
      exact congrArg Subtype.val
        ((A.orderIsoOfFin hA).apply_symm_apply
          ⟨w p, strictPosetLabeling_mem_support_of_content
            rel w A hcontent p⟩).symm
    _ = ((A.orderIsoOfFin hA)
        (posetChainRankWord rel hirr p)).val := by rw [hp']
    _ = posetChainSupportWord rel hirr A hA p := rfl

theorem strictPosetLabelContentCount_support
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel)
    (A : Finset (Fin d)) (hA : A.card = n) :
    strictPosetLabelContentCount rel d
      (fun j => if j ∈ A then 1 else 0) = 1 := by
  classical
  unfold strictPosetLabelContentCount
  have hset :
      (strictPosetLabelWords rel d).filter
          (fun w => ∀ j, content w j = if j ∈ A then 1 else 0) =
        {posetChainSupportWord rel hirr A hA} := by
    ext w
    simp only [Finset.mem_filter, strictPosetLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictPosetLabeling_eq_supportWord rel hirr hchain
        A hA w hw.1 hw.2
    · intro hw
      subst w
      exact ⟨posetChainSupportWord_strict_labeling rel hirr A hA,
        posetChainSupportWord_content rel hirr hchain A hA⟩
  rw [hset]
  exact Finset.card_singleton _

theorem strictPosetLabeling_content_eq_rangeIndicator
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hchain : PosetIsChain (n := n) rel)
    (w : Word n d) (hlabel : IsStrictPosetLabeling rel w)
    (j : Fin d) :
    content w j = if j ∈ Finset.univ.image w then 1 else 0 := by
  classical
  have hinj := strictPosetLabeling_injective_of_chain rel w hchain hlabel
  by_cases hj : j ∈ Finset.univ.image w
  · rcases Finset.mem_image.mp hj with ⟨p, hp, hpj⟩
    unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hq
        exact hinj (hq.trans hpj.symm)
      · intro hq
        subst q
        exact hpj
    rw [hfilter]
    simp [hj]
  · unfold content
    have hfilter : (Finset.univ.filter fun q : Fin n => w q = j) = ∅ := by
      ext q
      constructor
      · intro hq
        exact (hj (Finset.mem_image.mpr
          ⟨q, Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩)).elim
      · intro hq
        simp at hq
    rw [hfilter]
    simp [hj]

theorem strictPosetLabelContentCount_eq_elementary
    {n d : ℕ} (rel : Fin n → Fin n → Prop) [IsTrans (Fin n) rel]
    (hirr : ∀ p : Fin n, ¬ PosetLess rel p p)
    (hchain : PosetIsChain (n := n) rel) (k : Fin d → ℕ) :
    strictPosetLabelContentCount rel d k =
      elementaryContentCoefficient n k := by
  classical
  unfold elementaryContentCoefficient
  by_cases hsupport : ∃ A : Finset (Fin d), A.card = n ∧
      k = fun j => if j ∈ A then 1 else 0
  · rcases hsupport with ⟨A, hA, rfl⟩
    rw [ite_eq_left]
    exact strictPosetLabelContentCount_support rel hirr hchain A hA
    exact ⟨A, hA, rfl⟩
  · rw [ite_eq_right hsupport]
    unfold strictPosetLabelContentCount
    rw [Finset.card_eq_zero]
    ext w
    constructor
    · intro hw
      simp only [Finset.mem_filter, strictPosetLabelWords,
        Finset.mem_univ, true_and] at hw
      let A := Finset.univ.image w
      have hA : A.card = n :=
        strictPosetLabeling_range_card_eq rel w hchain hw.1
      have hk : k = fun j => if j ∈ A then 1 else 0 := by
        funext j
        exact (hw.2 j).symm.trans
          (strictPosetLabeling_content_eq_rangeIndicator
            rel hchain w hw.1 j)
      exact (hsupport ⟨A, hA, hk⟩).elim
    · intro hw
      simp at hw

end FinitePosetChain

/-! ### Strict labelings of a finite chain -/

section

noncomputable def finitePosetStrictContentCount {α : Type*}
    [Fintype α] [PartialOrder α] (d : ℕ) (k : Fin d → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : α → Fin d =>
    StrictMono f ∧ ∀ j, (Finset.univ.filter fun a => f a = j).card = k j).card

theorem finitePoset_chain_coefficient {α : Type*}
    [Fintype α] [PartialOrder α]
    (hchain : ∀ a b : α, a ≤ b ∨ b ≤ a)
    (d : ℕ) (k : Fin d → ℕ) :
    finitePosetStrictContentCount (α := α) d k =
      elementaryContentCoefficient (Fintype.card α) k := by
  classical
  let e := Fintype.equivFin α
  let rel : Fin (Fintype.card α) → Fin (Fintype.card α) → Prop :=
    fun p q => e.symm p < e.symm q
  let : IsTrans (Fin (Fintype.card α)) rel :=
    ⟨fun _ _ _ hpq hqr => lt_trans hpq hqr⟩
  let E : (α → Fin d) ≃ Word (Fintype.card α) d :=
    { toFun := fun f p => f (e.symm p)
      invFun := fun w a => w (e a)
      left_inv := by intro f; funext a; simp
      right_inv := by intro w; funext p; simp }
  have hrelChain : FinitePosetChain.PosetIsChain rel := by
    intro p q hpq
    have hne : e.symm p ≠ e.symm q := fun heq => hpq (e.symm.injective heq)
    rcases hchain (e.symm p) (e.symm q) with h | h
    · exact Or.inl (lt_of_le_of_ne h hne)
    · exact Or.inr (lt_of_le_of_ne h hne.symm)
  have htransport :
      finitePosetStrictContentCount (α := α) d k =
        FinitePosetChain.strictPosetLabelContentCount rel d k := by
    unfold finitePosetStrictContentCount FinitePosetChain.strictPosetLabelContentCount
    apply Finset.card_bijective E E.bijective
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      FinitePosetChain.strictPosetLabelWords]
    constructor
    · rintro ⟨hf, hk⟩
      refine ⟨?_, ?_⟩
      · intro p q hpq
        exact hf hpq
      · intro j
        rw [← labeling_content_transport e (E f) j]
        simpa [E] using hk j
    · rintro ⟨hf, hk⟩
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hrel : rel (e a) (e b) := by simpa [rel] using hab
        simpa [E] using hf (e a) (e b) hrel
      · intro j
        have ht := labeling_content_transport e (E f) j
        simpa [E] using ht.trans (hk j)
  rw [htransport]
  exact FinitePosetChain.strictPosetLabelContentCount_eq_elementary
    rel (fun p => lt_irrefl _) hrelChain k

end

/-! ### Exact occurrence polynomials -/

section

noncomputable def literalExactPositionPolynomial {m : ℕ} (σ : Pattern m)
    (T : Finset ℕ) (n d : ℕ) : MvPolynomial (Fin d) ℚ := by
  classical
  exact wordSetPolynomial (Finset.univ.filter fun w : Word n d =>
    occurrenceStarts σ w = T)

theorem literalExactPositionPolynomial_coefficient {m n d : ℕ} (σ : Pattern m)
    (T : Finset ℕ) (v : Fin d →₀ ℕ) :
    (literalExactPositionPolynomial σ T n d).coeff v =
      (exactOccurrenceContentCount σ T n d v : ℚ) := by
  classical
  rw [literalExactPositionPolynomial, wordSetPolynomial_coefficient]
  simp only [exactOccurrenceContentCount, exactOccurrenceContentWords,
    Finset.filter_filter, and_comm]

theorem literalExactPositionPolynomial_inclusionExclusion {m n d : ℕ}
    (σ : Pattern m) (T : Finset ℕ) (hT : T ⊆ availableStarts n m) :
    literalExactPositionPolynomial σ T n d =
      ∑ U ∈ (extraAvailableStarts n m T).powerset,
        MvPolynomial.C ((-1 : ℚ) ^ U.card) *
          literalPrescribedPolynomial σ (T ∪ U) n d := by
  classical
  apply MvPolynomial.ext
  intro v
  rw [literalExactPositionPolynomial_coefficient]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    literalPrescribedPolynomial_coefficient]
  exact_mod_cast exactOccurrenceContentCount_inclusionExclusion σ T hT v

noncomputable def literalFixedCountPolynomial {m : ℕ} (σ : Pattern m)
    (n d r : ℕ) : MvPolynomial (Fin d) ℚ := by
  classical
  exact wordSetPolynomial (Finset.univ.filter fun w : Word n d =>
    occurrenceCount σ w = r)

theorem literalFixedCountPolynomial_coefficient {m n d : ℕ} (σ : Pattern m)
    (r : ℕ) (v : Fin d →₀ ℕ) :
    (literalFixedCountPolynomial σ n d r).coeff v =
      (occurrenceContentCount σ n d v r : ℚ) := by
  classical
  rw [literalFixedCountPolynomial, wordSetPolynomial_coefficient]
  simp only [occurrenceContentCount, wordsWithContent, Finset.filter_filter, and_comm]

end

/-! ## Strict labelings and the counterexamples -/

/-- The exponent vector of the weight of a labeling of an arbitrary finite poset. -/
noncomputable def labelExponent {α : Type*} [Fintype α] {d : ℕ}
    (f : α → Fin d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter fun a => f a = j).card

/-- The strict-labeling enumerator of §2. The window version is
`windowStrictPolynomial`, which also permits inconsistent constraints. -/
noncomputable def K_P (α : Type*) [Fintype α] [PartialOrder α] (d : ℕ) :
    MvPolynomial (Fin d) ℚ := by
  classical
  exact ∑ f ∈ (Finset.univ.filter fun f : α → Fin d => StrictMono f),
    MvPolynomial.monomial (labelExponent f) 1

theorem K_P_coefficient (α : Type*) [Fintype α] [PartialOrder α]
    {d : ℕ} (v : Fin d →₀ ℕ) :
    (K_P α d).coeff v = (finitePosetStrictContentCount (α := α) d v : ℚ) := by
  classical
  have hv (f : α → Fin d) : labelExponent f = v ↔
      ∀ j, (Finset.univ.filter fun a => f a = j).card = v j :=
    ⟨fun h j => congrArg (fun e : Fin d →₀ ℕ => e j) h, fun h => Finsupp.ext h⟩
  simp only [K_P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hv,
    finitePosetStrictContentCount, ← Finset.filter_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem K_P_of_chain {α : Type*} [Fintype α] [PartialOrder α]
    (h : ∀ a b : α, a ≤ b ∨ b ≤ a) (d : ℕ) :
    K_P α d = MvPolynomial.esymm (Fin d) ℚ (Fintype.card α) := by
  apply MvPolynomial.ext
  intro v
  rw [K_P_coefficient, finitePoset_chain_coefficient h, elementaryPolynomial_coefficient]

/-- The order on positions induced by an acyclic set of marked windows.
It is kept explicit to distinguish it from the left-to-right order on `Fin n`. -/
@[instance_reducible] def windowOrder {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p) : PartialOrder (Fin n) where
  le p q := p = q ∨ WindowPosetLess σ S p q
  lt := WindowPosetLess σ S
  le_refl _ := Or.inl rfl
  le_trans p q r hpq hqr := by
    rcases hpq with rfl | hpq
    · exact hqr
    rcases hqr with rfl | hqr
    · exact Or.inr hpq
    exact Or.inr (windowPosetLess_trans σ S hpq hqr)
  le_antisymm p q hpq hqp := by
    rcases hpq with h | h
    · exact h
    rcases hqp with h' | h'
    · exact h'.symm
    exact (hirr p (windowPosetLess_trans σ S h h')).elim
  lt_iff_le_not_ge p q := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact hirr _ h
      exact hirr _ (windowPosetLess_trans σ S h h')
    · rintro ⟨rfl | h, hn⟩
      · exact (hn (Or.inl rfl)).elim
      exact h

/-- Thus the summands used in the cluster series are exactly the strict-labeling
polynomials of the associated position posets. -/
theorem windowStrictPolynomial_eq_K_P {m n : ℕ} (σ : Pattern m) (S : Finset ℕ)
    (hirr : ∀ p : Fin n, ¬ WindowPosetLess σ S p p) (d : ℕ) :
    windowStrictPolynomial σ S n d = @K_P (Fin n) _ (windowOrder σ S hirr) d := by
  classical
  unfold windowStrictPolynomial strictWindowLabelWords K_P
  apply Finset.sum_congr
  · ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h _ _ hlt => h _ _ hlt, fun h _ _ hlt => h hlt⟩
  · intro f _
    rfl

/-- Corollary 1.2. The swapped pair witnesses a descent, while the initial
two letters witness an ascent, even at the boundary length five. -/
theorem counterfamily_stable_nonmonotone {m : ℕ} (hm : 5 ≤ m) :
    IsStable (counterfamilyPattern m (by omega)) ∧
    ¬ Monotone (counterfamilyPattern m (by omega)) ∧
    ¬ Antitone (counterfamilyPattern m (by omega)) := by
  refine ⟨counterfamily_isStable hm, ?_, ?_⟩
  · intro h
    have hle : counterfamilyLeftIndex m (by omega) ≤ counterfamilyRightIndex m (by omega) :=
      Fin.mk_le_mk.mpr (by omega)
    have hrev := h hle
    rw [counterfamilyPattern_apply_left, counterfamilyPattern_apply_right] at hrev
    have hval : m - 2 ≤ m - 3 := hrev
    omega
  · intro h
    have he := h (show (⟨0, by omega⟩ : Fin m) ≤ ⟨1, by omega⟩ from
      Fin.mk_le_mk.mpr (by omega))
    have hval := Fin.le_def.mp he
    rw [counterfamilyPattern_first_val hm, counterfamilyPattern_second_val hm] at hval
    omega

/-- Proposition 4.3, including the positive length-one case. -/
theorem short_classification :
    (∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ σ : Pattern m,
      IsStable σ ↔ σ = Equiv.refl (Fin m) ∨ σ = Fin.revPerm) ∧
    (∀ σ : Pattern 5, IsStable σ ↔ σ ∈ shortStablePatterns5) :=
  ⟨fun _ h₁ h₄ => stable_pattern_at_most_four_iff_monotone h₁ h₄,
    stable_pattern5_iff_shortlist⟩

/-- Corollary 4.2 on arbitrary fixed multisets. -/
theorem overlap_equivalence {m : ℕ} {σ τ : Pattern m} (hm : 0 < m)
    (hσ : IsChainPattern σ) (hτ : IsChainPattern τ) :
    (SameOverlapShifts σ τ ↔ OccurrenceCountsEquidistributed σ τ) ∧
    (OccurrenceCountsEquidistributed σ τ ↔ ExactPositionSetsEquidistributed σ τ) := by
  have hc := sameOverlapShifts_iff_occurrenceCountsEquidistributed hσ hτ hm
  exact ⟨hc, hc.symm.trans (sameOverlapShifts_iff_exactPositionSetsEquidistributed hσ hτ hm)⟩

/-! ## Fixed ranks in arbitrary finite posets -/

section

noncomputable def finitePosetPredecessors {α : Type*}
    [Fintype α] [PartialOrder α] (c : α) : Finset α := by
  classical
  exact Finset.univ.filter fun a => a < c

theorem finitePosetPredecessors_card_lt {α : Type*}
    [Fintype α] [PartialOrder α] (c : α) :
    (finitePosetPredecessors c).card < Fintype.card α := by
  classical
  have hsub : finitePosetPredecessors c ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hc : c ∈ finitePosetPredecessors c := by rw [heq]; simp
    simp [finitePosetPredecessors] at hc
  simpa using Finset.card_lt_card hsub

theorem finitePoset_below_pivot {α : Type*}
    [Fintype α] [PartialOrder α] {d : ℕ}
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (f : α → Fin d) (hf : StrictMono f) :
    (Finset.univ.filter fun a => f a < f c) = finitePosetPredecessors c := by
  classical
  ext a
  simp only [finitePosetPredecessors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hne : a ≠ c := by intro heq; subst a; exact lt_irrefl _ h
    rcases hcomp a hne with hac | hca
    · exact hac
    · exact (lt_asymm h (hf hca)).elim
  · intro h
    exact hf h

/-- Zero-based rank in every strict linear extension; the paper rank is this
value plus one. The extension enumerates the original carrier bijectively. -/
theorem finitePoset_fixed_rank {α : Type*}
    [Fintype α] [PartialOrder α]
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (e : α ≃ Fin (Fintype.card α)) (he : StrictMono e) :
    (e c).val = (finitePosetPredecessors c).card := by
  classical
  have hcard : (Finset.univ.filter fun a => e a < e c).card =
      (Finset.Iio (e c)).card := by
    apply Finset.card_bijective e e.bijective
    intro a
    simp
  rw [finitePoset_below_pivot c hcomp e he] at hcard
  simpa using hcard.symm

theorem finitePoset_pivot_fiber_singleton {α : Type*}
    [Fintype α] [PartialOrder α] {d : ℕ}
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (f : α → Fin d) (hf : StrictMono f) :
    (Finset.univ.filter fun a => f a = f c) = {c} := by
  classical
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    rcases hcomp a hne with hac | hca
    · exact (ne_of_lt (hf hac)) h
    · exact (ne_of_gt (hf hca)) h
  · intro h
    subst a
    rfl

theorem finitePoset_singleRepeat_rank_equation {α : Type*}
    [Fintype α] [PartialOrder α] {d : ℕ}
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (f : α → Fin d) (hf : StrictMono f) (z : Fin d)
    (hcontent : ∀ j, (Finset.univ.filter fun a => f a = j).card =
      singleRepeatContent z j) :
    (finitePosetPredecessors c).card =
      (f c).val + if z < f c then 1 else 0 := by
  classical
  let e := Fintype.equivFin α
  let w : Word (Fintype.card α) d := fun p => f (e.symm p)
  have hcontentW : ∀ j, content w j = singleRepeatContent z j := by
    intro j
    rw [← labeling_content_transport e w j]
    simpa [w] using hcontent j
  have hbelow : (Finset.univ.filter fun a => f a < f c).card =
      (positionsBelowLabel w (f c)).card := by
    apply Finset.card_bijective e e.bijective
    intro a
    simp [positionsBelowLabel, w]
  rw [finitePoset_below_pivot c hcomp f hf] at hbelow
  rw [hbelow, positionsBelowLabel_card_eq_sum_content]
  simp_rw [hcontentW]
  exact sum_singleRepeatContent_below z (f c)

/-- A comparable pivot cannot occupy the doubled fiber. -/
theorem finitePoset_pivot_ne_doubled {α : Type*}
    [Fintype α] [PartialOrder α] {d : ℕ}
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (f : α → Fin d) (hf : StrictMono f) (z : Fin d)
    (hcontent : ∀ j, (Finset.univ.filter fun a => f a = j).card =
      singleRepeatContent z j) : f c ≠ z := by
  classical
  intro hcz
  have hone := congrArg Finset.card (finitePoset_pivot_fiber_singleton c hcomp f hf)
  have htwo := hcontent z
  rw [hcz] at hone
  rw [singleRepeatContent_self] at htwo
  simp only [Finset.card_singleton] at hone
  omega

/-- The exact missing doubled letter in the prose following Lemma 2.2.
When the paper rank is r=1 the forbidden letter is 1; otherwise it is r-1.
`Fin` stores these letters one lower. No window representation is assumed. -/
theorem finitePoset_fixedRank_missing_double {α : Type*}
    [Fintype α] [PartialOrder α]
    (hn : 2 ≤ Fintype.card α)
    (c : α) (hcomp : ∀ a : α, a ≠ c → a < c ∨ c < a)
    (f : α → Fin (Fintype.card α - 1)) (hf : StrictMono f) :
    ¬ (∀ j, (Finset.univ.filter fun a => f a = j).card =
      singleRepeatContent
        (fixedRankForbiddenLetter (finitePosetPredecessors c).card hn
          (finitePosetPredecessors_card_lt c)) j) := by
  classical
  intro hcontent
  let L := (finitePosetPredecessors c).card
  have hL : L < Fintype.card α := finitePosetPredecessors_card_lt c
  let z := fixedRankForbiddenLetter L hn hL
  have hrank := finitePoset_singleRepeat_rank_equation c hcomp f hf z
    (by simpa [z, L] using hcontent)
  have hne := finitePoset_pivot_ne_doubled c hcomp f hf z
    (by simpa [z, L] using hcontent)
  have hvalne : (f c).val ≠ z.val := fun h => hne (Fin.ext h)
  by_cases hzero : L = 0
  · have hzval : z.val = 0 := by simp [z, fixedRankForbiddenLetter_val, hzero]
    have hzlt : z < f c := by change z.val < (f c).val; omega
    rw [ite_eq_left hzlt] at hrank
    change L = (f c).val + 1 at hrank
    omega
  · have hzval : z.val = L - 1 := by
      simp [z, fixedRankForbiddenLetter_val, hzero]
    by_cases hzlt : z < f c
    · rw [ite_eq_left hzlt] at hrank
      change L = (f c).val + 1 at hrank
      have hlt : z.val < (f c).val := hzlt
      omega
    · rw [ite_eq_right hzlt] at hrank
      change L = (f c).val at hrank
      have hle : (f c).val ≤ z.val := le_of_not_gt hzlt
      omega

end

/-! ## Symmetry, marking variables, and the overlap formula -/

section

open MvPowerSeries

/-- Zero-based pattern `132`. -/
def pattern132 : Pattern 3 := Equiv.swap (1 : Fin 3) (2 : Fin 3)

/-- Zero-based word `13243` over the four-letter alphabet `[4]`. -/
def exampleWord13243 : Word 5 4 := ![0, 2, 1, 3, 2]

/-- Manuscript Section 1 example: `132` occurs in `13243` precisely at the two
starts `0` and `2` (1-based `1` and `3`), matching factors `132` and `243`,
with content `(1, 1, 2, 1)`. -/
theorem exampleWord13243_occurrences :
    occurrenceStarts pattern132 exampleWord13243 = ({0, 2} : Finset ℕ) ∧
      (fun j : Fin 4 => content exampleWord13243 j) = ![1, 1, 2, 1] ∧
      (fun a : Fin 3 => exampleWord13243 ⟨0 + a.val, by omega⟩) = ![0, 2, 1] ∧
      (fun a : Fin 3 => exampleWord13243 ⟨2 + a.val, by omega⟩) = ![1, 3, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    rw [mem_occurrenceStarts_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hb := h.1
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · left; rfl
      · exfalso
        have h13 : exampleWord13243 ⟨1 + (1 : Fin 3).val, by omega⟩ <
            exampleWord13243 ⟨1 + (2 : Fin 3).val, by omega⟩ := by decide
        have hpat : ¬ pattern132 (1 : Fin 3) < pattern132 (2 : Fin 3) := by decide
        exact hpat ((h.2 (1 : Fin 3) (2 : Fin 3)).mp h13)
      · right; rfl
    · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;>
        intro a b <;> fin_cases a <;> fin_cases b <;> decide
  · funext j; fin_cases j <;> decide
  · funext a; fin_cases a <;> decide
  · funext a; fin_cases a <;> decide

/-- Length-one patterns occur at every position of every word and are trivially
stable. -/
theorem pattern1_occurrenceStarts_and_isStable (σ : Pattern 1) :
    (∀ (n d : ℕ) (w : Word n d),
      occurrenceStarts σ w = Finset.range n ∧ occurrenceCount σ w = n) ∧
      IsStable σ := by
  have hstarts : ∀ (n d : ℕ) (w : Word n d),
      occurrenceStarts σ w = Finset.range n := by
    intro n d w
    ext i
    rw [mem_occurrenceStarts_iff, Finset.mem_range]
    constructor
    · intro h; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h.1
    · intro hi
      refine ⟨hi, ?_⟩
      intro a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha hb
      simp
  exact ⟨fun n d w => ⟨hstarts n d w, by simp [occurrenceCount, hstarts n d w]⟩, pattern_length_one_isStable σ⟩

private theorem wordsWithContent_eq_empty_of_sum_ne {n d : ℕ} (k : Fin d → ℕ)
    (hne : ∑ j : Fin d, k j ≠ n) :
    wordsWithContent n d k = ∅ := by
  classical
  unfold wordsWithContent
  rw [Finset.filter_eq_empty_iff]
  intro w _ hw
  apply hne
  calc
    ∑ j : Fin d, k j = ∑ j : Fin d, content w j := by
      refine Finset.sum_congr rfl (fun j _ => (hw j).symm)
    _ = n := word_content_total w

private theorem sum_permuteContent {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    ∑ j : Fin d, permuteContent π k j = ∑ j : Fin d, k j :=
  Equiv.sum_comp π.symm k

/-- Equivalence between `IsStable σ` (`eq:stability`) and variable-permutation
symmetry of the full occurrence series `F_σ(x, u)` for every `d`. -/
theorem isStable_iff_literalOccurrenceSeries_symmetric {m : ℕ} (σ : Pattern m) :
    IsStable σ ↔
      ∀ (d : ℕ) (π : Equiv.Perm (Fin d)),
        rename π (literalOccurrenceSeries σ d) = literalOccurrenceSeries σ d := by
  classical
  constructor
  · intro hstable d π
    by_cases hd : 1 ≤ d
    · apply MvPowerSeries.ext
      intro v
      rw [series_coeff_rename_permutation]
      apply Polynomial.ext
      intro s
      have heq : ⇑(v.mapDomain π.symm) = permuteContent π.symm ⇑v := by
        funext j
        simp [permuteContent, Finsupp.mapDomain_equiv_apply]
      have hmap : ∀ (u : Fin d →₀ ℕ),
          (MvPowerSeries.coeff u (literalOccurrenceSeries σ d)).coeff s =
            ((wordsWithContent u.degree d u).filter fun w =>
              occurrenceCount σ w = s).card := by
        intro u
        simp only [literalOccurrenceSeries, coeff_apply, Polynomial.finsetSum_coeff,
          Polynomial.coeff_X_pow, Finset.sum_boole]
        congr 2
        ext w
        simp [eq_comm]
      rw [hmap, hmap, Finsupp.degree_mapDomain, heq]
      change (((wordsWithContent v.degree d (permuteContent π.symm v)).filter
        fun w => occurrenceCount σ w = s).card : ℚ) =
          (((wordsWithContent v.degree d v).filter fun w => occurrenceCount σ w = s).card : ℚ)
      exact congrArg (Nat.cast (R := ℚ)) (hstable d v.degree s hd v π.symm).symm
    · have h0 : d = 0 := by omega
      subst h0
      have hpi : π = Equiv.refl _ := Subsingleton.elim π _
      subst hpi
      simp
  · intro hsym d n s _ k π
    let v : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm k
    by_cases hsum : ∑ j : Fin d, k j = n
    · have hdeg : v.degree = n := by
        rw [Finsupp.degree_eq_sum]
        simpa [v] using hsum
      have hcoeff := congrArg (fun F => (MvPowerSeries.coeff v F).coeff s) (hsym d π.symm)
      rw [series_coeff_rename_permutation] at hcoeff
      have hmap : ∀ (u : Fin d →₀ ℕ),
          (MvPowerSeries.coeff u (literalOccurrenceSeries σ d)).coeff s =
            ((wordsWithContent u.degree d u).filter fun w =>
              occurrenceCount σ w = s).card := by
        intro u
        simp only [literalOccurrenceSeries, coeff_apply, Polynomial.finsetSum_coeff,
          Polynomial.coeff_X_pow, Finset.sum_boole]
        congr 2
        ext w
        simp [eq_comm]
      rw [hmap, hmap, Finsupp.degree_mapDomain, hdeg] at hcoeff
      have hv : ⇑v = k := by funext j; simp [v]
      have hvp : ⇑(v.mapDomain π) = permuteContent π k := by
        funext j
        simp [permuteContent, Finsupp.mapDomain_equiv_apply, v]
      have hnat : ((wordsWithContent n d (permuteContent π k)).filter
          fun w => occurrenceCount σ w = s).card =
          ((wordsWithContent n d k).filter fun w => occurrenceCount σ w = s).card := by
        have hrat : ((wordsWithContent n d ⇑(v.mapDomain π)).filter
            fun w => occurrenceCount σ w = s).card =
            ((wordsWithContent n d ⇑v).filter
              fun w => occurrenceCount σ w = s).card := by
          have hi := Nat.cast_injective (R := ℚ) hcoeff
          exact hi
        rw [hvp, hv] at hrat
        exact hrat
      exact hnat.symm
    · have he1 := wordsWithContent_eq_empty_of_sum_ne k hsum
      have he2 := wordsWithContent_eq_empty_of_sum_ne (permuteContent π k) (by
        rw [sum_permuteContent]; exact hsum)
      change ({w ∈ wordsWithContent n d k | occurrenceCount σ w = s}.card : ℕ) =
        {w ∈ wordsWithContent n d (permuteContent π k) | occurrenceCount σ w = s}.card
      rw [he1, he2]

/-- Base case `A_∅(x) = e_1(x)^n` of `eq:product`. -/
theorem literalPrescribedPolynomial_empty {m : ℕ} (σ : Pattern m) (n d : ℕ) :
    literalPrescribedPolynomial σ ∅ n d = (MvPolynomial.esymm (Fin d) ℚ 1) ^ n := by
  classical
  unfold literalPrescribedPolynomial selectedConstraintWords wordSetPolynomial
  have huniv :
      (Finset.univ.filter fun w : Word n d => ∀ i ∈ (∅ : Finset ℕ), OccurrenceAt σ w i) =
        Finset.univ := by
    ext w; simp
  rw [huniv]
  have hmono : ∀ t : Word n d,
      MvPolynomial.monomial (wordContentExponent t) (1 : ℚ) =
        ∏ r : Fin n, MvPolynomial.X (t r) := by
    intro t
    have hexp : wordContentExponent t = ∑ r : Fin n, Finsupp.single (t r) 1 := by
      ext j
      simp only [wordContentExponent, content, Finsupp.equivFunOnFinite_symm_apply_apply,
        Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.card_filter]
    rw [hexp]
    have hprod : ∀ (S : Finset (Fin n)),
        MvPolynomial.monomial (∑ r ∈ S, Finsupp.single (t r) 1) (1 : ℚ) =
          ∏ r ∈ S, MvPolynomial.X (t r) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
    exact hprod Finset.univ
  simp_rw [hmono]
  rw [← Fintype.prod_sum
    (fun (_ : Fin n) (j : Fin d) => (MvPolynomial.X j : MvPolynomial (Fin d) ℚ))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, MvPolynomial.esymm_one]

/-- Support-set monomial exponent in `ℕ →₀ ℕ` for the literal position-marked
polynomial `eq:positionmarked`. -/
noncomputable def positionMarkExponent (S : Finset ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

theorem positionMarkExponent_apply (S : Finset ℕ) (i : ℕ) :
    positionMarkExponent S i = if i ∈ S then 1 else 0 := by
  classical
  unfold positionMarkExponent
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia, Ne.symm hia]

theorem positionMarkExponent_injective : Function.Injective positionMarkExponent := by
  intro S T h
  ext i
  have hi := congrArg (fun f : ℕ →₀ ℕ => f i) h
  simp only [positionMarkExponent_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Equation `eq:positionmarked`: full position-marked enumerator over words of
length `n` on `[d]`. -/
noncomputable def literalPositionMarkedPolynomial {m : ℕ} (σ : Pattern m)
    (n d : ℕ) : MvPolynomial ℕ (MvPolynomial (Fin d) ℚ) :=
  ∑ w : Word n d,
    MvPolynomial.C (MvPolynomial.monomial (wordContentExponent w) 1) *
      ∏ i ∈ occurrenceStarts σ w, (1 + MvPolynomial.X i)

theorem literalPositionMarkedPolynomial_coeff_eq_prescribed
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) :
    (literalPositionMarkedPolynomial σ n d).coeff (positionMarkExponent S) =
      if S ⊆ availableStarts n m then literalPrescribedPolynomial σ S n d else 0 := by
  classical
  have hmono : ∀ U : Finset ℕ,
      (∏ i ∈ U, MvPolynomial.X i : MvPolynomial ℕ (MvPolynomial (Fin d) ℚ)) =
        MvPolynomial.monomial (positionMarkExponent U) 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [positionMarkExponent]
    | @insert a U ha ih =>
        rw [Finset.prod_insert ha, positionMarkExponent, Finset.sum_insert ha, ih]
        change MvPolynomial.X a * MvPolynomial.monomial (∑ i ∈ U, Finsupp.single i 1) 1 =
          MvPolynomial.monomial (Finsupp.single a 1 + ∑ i ∈ U, Finsupp.single i 1) 1
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hprod : ∀ T : Finset ℕ,
      (∏ i ∈ T, (1 + MvPolynomial.X i) : MvPolynomial ℕ (MvPolynomial (Fin d) ℚ)) =
        ∑ U ∈ T.powerset, MvPolynomial.monomial (positionMarkExponent U) 1 := by
    intro T
    rw [Finset.prod_one_add]
    simp_rw [hmono]
  unfold literalPositionMarkedPolynomial
  rw [MvPolynomial.coeff_sum]
  simp_rw [hprod, Finset.mul_sum, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  have hterm : ∀ w : Word n d,
      (∑ U ∈ (occurrenceStarts σ w).powerset,
        if positionMarkExponent U = positionMarkExponent S then
          MvPolynomial.monomial (wordContentExponent w) (1 : ℚ)
        else 0) =
      if S ⊆ occurrenceStarts σ w then
        MvPolynomial.monomial (wordContentExponent w) (1 : ℚ)
      else 0 := by
    intro w
    have hinj : ∀ U : Finset ℕ,
        (positionMarkExponent U = positionMarkExponent S) ↔ U = S := fun U =>
      positionMarkExponent_injective.eq_iff
    simp_rw [hinj]
    rw [← Finset.sum_filter]
    by_cases hS : S ⊆ occurrenceStarts σ w
    · have hfilt : ((occurrenceStarts σ w).powerset.filter fun U => U = S) = {S} := by
        ext U
        simp [Finset.mem_powerset]
        rintro rfl
        exact hS
      rw [hfilt, Finset.sum_singleton, ite_eq_left hS]
    · have hfilt : ((occurrenceStarts σ w).powerset.filter fun U => U = S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro U hU hUS
        rw [hUS] at hU
        exact hS (Finset.mem_powerset.mp hU)
      rw [hfilt, Finset.sum_empty, ite_eq_right hS]
  simp_rw [hterm]
  split_ifs with hSav
  · unfold literalPrescribedPolynomial selectedConstraintWords wordSetPolynomial
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hiff : S ⊆ occurrenceStarts σ w ↔ ∀ i ∈ S, OccurrenceAt σ w i := by
      constructor
      · intro hsub i hi
        exact (mem_occurrenceStarts_iff σ w).mp (hsub hi)
      · intro hocc i hi
        exact (mem_occurrenceStarts_iff σ w).mpr (hocc i hi)
    by_cases h1 : S ⊆ occurrenceStarts σ w
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun hm => h1 (hiff.mpr hm))]
  · rw [Finset.sum_eq_zero]
    intro w _
    have hnot : ¬ S ⊆ occurrenceStarts σ w := fun hsub =>
      hSav (fun i hi => mem_availableStarts_iff.mpr ((mem_occurrenceStarts_iff σ w).mp (hsub hi)).1)
    rw [ite_eq_right hnot]

/-- Under `IsChainPattern σ`, every mark coefficient of `eq:positionmarked` is
either `0` or the elementary product `eq:product`. -/
theorem IsChainPattern.literalPositionMarkedPolynomial_coeff_zero_or_product
    {m n d : ℕ} {σ : Pattern m} (hchain : IsChainPattern σ) (hm : 0 < m)
    (S : Finset ℕ) :
    (literalPositionMarkedPolynomial σ n d).coeff (positionMarkExponent S) = 0 ∨
      (literalPositionMarkedPolynomial σ n d).coeff (positionMarkExponent S) =
        literalElementaryProduct d (prescribedFactorLengths n m S) := by
  rw [literalPositionMarkedPolynomial_coeff_eq_prescribed]
  by_cases hSav : S ⊆ availableStarts n m
  · rw [ite_eq_left hSav]
    by_cases hw : ∃ e : ℕ, ∃ w : Word n e, ∀ i ∈ S, OccurrenceAt σ w i
    · obtain ⟨e, w, hocc⟩ := hw
      exact Or.inr (hchain.literalPrescribedPolynomial_eq_product hm S w hocc)
    · exact Or.inl (literalPrescribedPolynomial_zero_of_incompatible σ S
        (fun ⟨w, h⟩ => hw ⟨d, w, h⟩))
  · rw [ite_eq_right hSav]
    exact Or.inl rfl

/-- Diagonal evaluation `x_1 = ⋯ = x_d = z` of `e_N(x)`, turning it into
`C(d, N) z^N`. -/
theorem esymm_eval_const_eq_choose_mul_pow (d N : ℕ) :
    MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin d => (Polynomial.X : Polynomial ℚ))
        (MvPolynomial.esymm (Fin d) ℚ N) =
      Polynomial.C (Nat.choose d N : ℚ) * Polynomial.X ^ N := by
  classical
  have hmono : ∀ S : Finset (Fin d),
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (1 : ℚ) =
        ∏ i ∈ S, MvPolynomial.X i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard N,
      MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin d => (Polynomial.X : Polynomial ℚ))
        (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (1 : ℚ)) = Polynomial.X ^ N := by
    intro S hS
    rw [hmono S, map_prod]
    simp only [MvPolynomial.eval₂Hom_X', Finset.prod_const,
      (Finset.mem_powersetCard.mp hS).2]
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard N,
        MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin d => (Polynomial.X : Polynomial ℚ))
          (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (1 : ℚ))) =
      ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard N,
        (Polynomial.X : Polynomial ℚ) ^ N :=
    Finset.sum_congr rfl hterm
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_natCast]

/-- Diagonal evaluation `x_1 = ⋯ = x_d = z` of any elementary product
`literalElementaryProduct d ells`. -/
theorem literalElementaryProduct_eval_const (d : ℕ) (ells : List ℕ) :
    MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin d => (Polynomial.X : Polynomial ℚ))
        (literalElementaryProduct d ells) =
      Polynomial.C ((ells.map (Nat.choose d)).prod : ℚ) * Polynomial.X ^ ells.sum := by
  induction ells with
  | nil => simp [literalElementaryProduct]
  | cons a ells ih =>
      change MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin d => (Polynomial.X : Polynomial ℚ))
          (MvPolynomial.esymm (Fin d) ℚ a * literalElementaryProduct d ells) = _
      rw [map_mul, esymm_eval_const_eq_choose_mul_pow, ih]
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul, map_mul, pow_add]
      ring

/-- Extract a mark degree while retaining all letter variables. -/
noncomputable def seriesMarkCoefficient {d : ℕ} (r : ℕ) :
    MvPowerSeries (Fin d) (Polynomial ℚ) →+ MvPowerSeries (Fin d) ℚ where
  toFun F := fun v => (coeff v F).coeff r
  map_zero' := by
    apply MvPowerSeries.ext
    intro v
    change (coeff v (0 : MvPowerSeries (Fin d) (Polynomial ℚ))).coeff r = 0
    simp
  map_add' F G := by
    apply MvPowerSeries.ext
    intro v
    change (coeff v (F + G)).coeff r = (coeff v F).coeff r + (coeff v G).coeff r
    rw [map_add, Polynomial.coeff_add]

@[simp] theorem coeff_seriesMarkCoefficient {d : ℕ} (r : ℕ)
    (F : MvPowerSeries (Fin d) (Polynomial ℚ)) (v : Fin d →₀ ℕ) :
    coeff v (seriesMarkCoefficient r F) = (coeff v F).coeff r := rfl

/-- Every actual overlap tuple has the base degree of the binomial formula
plus the number of its long shifts. This also proves the missing lower-degree
boundary, instead of extrapolating a truncated natural subtraction. -/
theorem counterfamily_tuple_degree {m N q : ℕ} (hm : 5 ≤ m)
    (shifts : List ℕ)
    (h : shifts ∈ overlapShiftTuples
      (counterfamilyPattern m (by omega)) N (q + 1)) :
    ∃ j, j ≤ q ∧ N = m + q * (m - 2) + j := by
  rcases (mem_overlapShiftTuples_iff _ shifts).mp h with
    ⟨_, hlen, hcompat, hsum⟩
  have hentries : ∀ s ∈ shifts, s = m - 2 ∨ s = m - 1 := by
    intro s hs
    exact (counterfamily_compatibleOverlapShift_iff hm).mp (hcompat s hs)
  obtain ⟨A, hA⟩ := exists_counterfamilyShiftList_of_entries shifts hentries
  have hlen' : shifts.length = q := by omega
  have hcard : A.card ≤ q := by
    have hc := Finset.card_le_univ A
    simpa only [Fintype.card_fin, hlen'] using hc
  have hsumA := congrArg List.sum hA
  rw [counterfamilyShiftList_sum (by omega)] at hsumA
  have hprod : shifts.length * (m - 2) = q * (m - 2) :=
    congrArg (fun l => l * (m - 2)) hlen'
  exact ⟨A.card, hcard, by omega⟩

theorem counterfamily_cNr_all_degrees {m N q : ℕ} (hm : 5 ≤ m) :
    cNr (counterfamilyPattern m (by omega)) N (q + 1) =
      if m + q * (m - 2) ≤ N then
        Nat.choose q (N - (m + q * (m - 2))) else 0 := by
  classical
  by_cases hbase : m + q * (m - 2) ≤ N
  · rw [ite_eq_left hbase]
    have hN : N = m + q * (m - 2) + (N - (m + q * (m - 2))) := by omega
    conv_lhs => rw [hN]
    exact counterfamily_cNr_eq_choose hm
  · rw [ite_eq_right hbase, cNr, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro shifts hs
    obtain ⟨j, _, hN⟩ := counterfamily_tuple_degree hm shifts hs
    omega

/-- Complete coefficientwise form of the displayed counterfamily series.
It includes every physical degree N, zero marks, and the region below the
base degree, as well as the binomial coefficients already in the package. -/
theorem counterfamily_clusterCoefficient_all_degrees
    {m N r d : ℕ} (hm : 5 ≤ m) (k : Fin d → ℕ) :
    clusterCoefficient (counterfamilyPattern m (by omega)) N d k r =
      (if r = 0 then 0 else
        if m + (r - 1) * (m - 2) ≤ N then
          Nat.choose (r - 1) (N - (m + (r - 1) * (m - 2))) else 0) *
        elementaryContentCoefficient N k := by
  rw [IsChainPattern.clusterCoefficient_eq_cNr_mul_elementary
    (counterfamily_isChainPattern hm)]
  cases r with
  | zero => rw [cNr_zeroMarks]; simp
  | succ q =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
      rw [counterfamily_cNr_all_degrees hm]

/-- Equation `eq:familyGF` at the exact mark-r series level `literalClusterSeries`:
for `m ≥ 5`, every mark coefficient `r = q + 1 ≥ 1` equals the binomial sum
`∑_{j=0}^{q} C(q, j) e_{m + q(m - 2) + j}`. -/
theorem counterfamily_literalClusterSeries_mark_eq_sum_choose
    {m d q : ℕ} (hm : 5 ≤ m) :
    seriesMarkCoefficient (q + 1)
        (literalClusterSeries (counterfamilyPattern m (by omega)) d) =
      ∑ j ∈ Finset.range (q + 1),
        (Nat.choose q j : ℚ) • literalElementarySeries d (m + q * (m - 2) + j) := by
  classical
  apply MvPowerSeries.ext
  intro v
  rw [coeff_seriesMarkCoefficient, literalClusterSeries_coefficient]
  simp only [map_sum, MvPowerSeries.coeff_smul, literalElementarySeries_coefficient]
  rw [counterfamily_clusterCoefficient_all_degrees hm v]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, Nat.cast_mul, Nat.cast_ite,
    Nat.cast_zero]
  by_cases hbase : m + q * (m - 2) ≤ v.degree
  · rw [ite_eq_left hbase]
    let j₀ := v.degree - (m + q * (m - 2))
    have hj₀eq : m + q * (m - 2) + j₀ = v.degree := by omega
    by_cases hj₀q : j₀ ∈ Finset.range (q + 1)
    · have hunique : ∀ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℚ) *
            (elementaryContentCoefficient (m + q * (m - 2) + j) v : ℚ) =
          if j = j₀ then (Nat.choose q j₀ : ℚ) *
            (elementaryContentCoefficient v.degree v : ℚ) else 0 := by
        intro j _
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀eq]
        · have hne : m + q * (m - 2) + j ≠ v.degree := by omega
          have he : elementaryContentCoefficient (m + q * (m - 2) + j) v = 0 := by
            by_contra hnz
            exact hne (elementaryContentCoefficient_nonzero_degree v hnz).symm
          simp [hjj, he]
      rw [Finset.sum_congr rfl hunique, Finset.sum_ite_eq', ite_eq_left hj₀q]
    · have hgt : q < j₀ := by simpa [Finset.mem_range] using hj₀q
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, Finset.sum_eq_zero]
      intro j hj
      have hjq : j < q + 1 := Finset.mem_range.mp hj
      have hne : m + q * (m - 2) + j ≠ v.degree := by omega
      have he : elementaryContentCoefficient (m + q * (m - 2) + j) v = 0 := by
        by_contra hnz
        exact hne (elementaryContentCoefficient_nonzero_degree v hnz).symm
      simp [he]
  · rw [ite_eq_right hbase, zero_mul, Finset.sum_eq_zero]
    intro j _
    have hne : m + q * (m - 2) + j ≠ v.degree := by omega
    have he : elementaryContentCoefficient (m + q * (m - 2) + j) v = 0 := by
      by_contra hnz
      exact hne (elementaryContentCoefficient_nonzero_degree v hnz).symm
    simp [he]

/-- First three cluster mark terms for `12435` displayed after `eq:familyGF`:
`t e_5 + t^2 (e_8 + e_9) + t^3 (e_{11} + 2 e_{12} + e_{13})`. -/
theorem pattern12435_cluster_first_three_terms (d : ℕ) :
    seriesMarkCoefficient 1 (literalClusterSeries pattern12435 d) =
        literalElementarySeries d 5 ∧
      seriesMarkCoefficient 2 (literalClusterSeries pattern12435 d) =
        literalElementarySeries d 8 + literalElementarySeries d 9 ∧
      seriesMarkCoefficient 3 (literalClusterSeries pattern12435 d) =
        literalElementarySeries d 11 +
          (2 : ℚ) • literalElementarySeries d 12 +
          literalElementarySeries d 13 := by
  have h0 := counterfamily_literalClusterSeries_mark_eq_sum_choose (m := 5) (d := d) (q := 0) (by omega)
  have h1 := counterfamily_literalClusterSeries_mark_eq_sum_choose (m := 5) (d := d) (q := 1) (by omega)
  have h2 := counterfamily_literalClusterSeries_mark_eq_sum_choose (m := 5) (d := d) (q := 2) (by omega)
  change seriesMarkCoefficient 1 (literalClusterSeries pattern12435 d) = _ at h0
  change seriesMarkCoefficient 2 (literalClusterSeries pattern12435 d) = _ at h1
  change seriesMarkCoefficient 3 (literalClusterSeries pattern12435 d) = _ at h2
  refine ⟨?_, ?_, ?_⟩
  · simpa [Finset.sum_range_succ] using h0
  · simpa [Finset.sum_range_succ, add_assoc] using h1
  · simpa [Finset.sum_range_succ, add_assoc] using h2

/-- Equation `eq:twooverlaprestriction` (`prop:short` proof): every oriented
chain pattern of length `m ≥ 4` satisfies `σ_2 = 2 ∨ σ_{m-1} = m - 1`
(zero-based `(σ ⟨1, _⟩).val = 1 ∨ (σ ⟨m - 2, _⟩).val = m - 2`). -/
theorem IsChainPattern.twoOverlapRestriction {m : ℕ} (hm : 4 ≤ m)
    {σ : Pattern m} (hchain : IsChainPattern σ)
    (hfirst : (σ ⟨0, by omega⟩).val = 0)
    (hlast : (σ ⟨m - 1, by omega⟩).val = m - 1) :
    (σ ⟨1, by omega⟩).val = 1 ∨ (σ ⟨m - 2, by omega⟩).val = m - 2 := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hne1, hneM2⟩
  have hne10 : (σ ⟨1, by omega⟩).val ≠ 0 := by
    intro heq
    have hinj := σ.injective (Fin.ext (heq.trans hfirst.symm))
    have hval : (1 : ℕ) = 0 := congrArg Fin.val hinj
    omega
  have hneLast : (σ ⟨m - 2, by omega⟩).val ≠ m - 1 := by
    intro heq
    have hinj := σ.injective (Fin.ext (heq.trans hlast.symm))
    have hval : m - 2 = m - 1 := congrArg Fin.val hinj
    omega
  have h1gt : 1 < (σ ⟨1, by omega⟩).val := by omega
  have hm2lt : (σ ⟨m - 2, by omega⟩).val < m - 2 := by
    have := (σ ⟨m - 2, by omega⟩).isLt
    omega
  let N := 2 * m - 2
  let S : Finset ℕ := {0, m - 2}
  have hstarts : ClusterStarts m N S := by
    refine ⟨by dsimp [N]; omega, by simp [S], ?_, ?_, ?_⟩
    · have hnm : N - m = m - 2 := by dsimp [N]; omega
      rw [hnm]
      simp [S]
    · intro i hi
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> dsimp [N] <;> omega
    · intro i hi j hj hij _
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
  have hcompat : IsCompatibleOverlapShift σ (m - 2) := by
    refine ⟨by omega, by omega, ?_⟩
    intro a b
    have ha2 : a.val < 2 := by have := a.isLt; omega
    have hb2 : b.val < 2 := by have := b.isLt; omega
    have hsa : (m - 2 + a.val = m - 2 ∧ a.val = 0) ∨ (m - 2 + a.val = m - 1 ∧ a.val = 1) := by
      omega
    have hsb : (m - 2 + b.val = m - 2 ∧ b.val = 0) ∨ (m - 2 + b.val = m - 1 ∧ b.val = 1) := by
      omega
    rcases hsa with ⟨ha1, ha0⟩ | ⟨ha1, ha0⟩ <;> rcases hsb with ⟨hb1, hb0⟩ | ⟨hb1, hb0⟩
    · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
      subst hab; simp
    · simp only [show (⟨m - 2 + a.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ from Fin.ext ha1,
        show (⟨m - 2 + b.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext hb1,
        show (⟨a.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext ha0,
        show (⟨b.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext hb0]
      change ((σ ⟨m - 2, by omega⟩).val < (σ ⟨m - 1, by omega⟩).val) ↔
        ((σ ⟨0, by omega⟩).val < (σ ⟨1, by omega⟩).val)
      rw [hfirst, hlast]
      constructor <;> intro _ <;> omega
    · simp only [show (⟨m - 2 + a.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext ha1,
        show (⟨m - 2 + b.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ from Fin.ext hb1,
        show (⟨a.val, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext ha0,
        show (⟨b.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hb0]
      change ((σ ⟨m - 1, by omega⟩).val < (σ ⟨m - 2, by omega⟩).val) ↔
        ((σ ⟨1, by omega⟩).val < (σ ⟨0, by omega⟩).val)
      rw [hfirst, hlast]
      constructor <;> intro h <;> omega
    · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
      subst hab; simp
  have hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p := by
    have herase : S.erase 0 = {m - 2} := by
      ext x
      simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hshifts : clusterSuccessiveShifts S = [m - 2] := by
      rw [clusterSuccessiveShifts, clusterStarts_sort_eq_zero_cons hstarts, herase,
        Finset.sort_singleton]
      simp [successiveStartGaps]
    apply (compatibleClusterStartSet_iff_successiveShifts σ hstarts).mpr
    rw [hshifts]
    intro shift hshift
    simp only [List.mem_singleton] at hshift
    subst hshift
    exact hcompat.2
  let pMid : Fin m := σ.symm ⟨(σ ⟨m - 2, by omega⟩).val + 1, by omega⟩
  have hpMidVal : (σ pMid).val = (σ ⟨m - 2, by omega⟩).val + 1 :=
    congrArg Fin.val (σ.apply_symm_apply _)
  have hpMidLt : pMid.val < m - 2 := by
    have hneqLast : pMid ≠ ⟨m - 1, by omega⟩ := fun h => by
      have hv := congrArg (fun x => (σ x).val) h
      rw [hpMidVal, hlast] at hv
      omega
    have hneqPen : pMid ≠ ⟨m - 2, by omega⟩ := fun h => by
      have hv := congrArg (fun x => (σ x).val) h
      rw [hpMidVal] at hv
      omega
    have hne1' : pMid.val ≠ m - 1 := fun h => hneqLast (Fin.ext (by simpa using h))
    have hne2' : pMid.val ≠ m - 2 := fun h => hneqPen (Fin.ext (by simpa using h))
    have := pMid.isLt
    omega
  let qMid : Fin m := σ.symm ⟨1, by omega⟩
  have hqMidVal : (σ qMid).val = 1 :=
    congrArg Fin.val (σ.apply_symm_apply _)
  have hqMidGe : 2 ≤ qMid.val := by
    have hneq0 : qMid ≠ ⟨0, by omega⟩ := fun h => by
      have hv := congrArg (fun x => (σ x).val) h
      rw [hqMidVal, hfirst] at hv
      omega
    have hneq1 : qMid ≠ ⟨1, by omega⟩ := fun h => by
      have hv := congrArg (fun x => (σ x).val) h
      rw [hqMidVal] at hv
      omega
    have hne0' : qMid.val ≠ 0 := fun h => hneq0 (Fin.ext (by simpa using h))
    have hne1' : qMid.val ≠ 1 := fun h => hneq1 (Fin.ext (by simpa using h))
    omega
  let xA : Fin N := ⟨pMid.val, by omega⟩
  let yB : Fin N := ⟨m - 2 + qMid.val, by omega⟩
  have hxyNe : xA ≠ yB := fun h => by
    have hv := congrArg Fin.val h
    dsimp [xA, yB] at hv
    omega
  let MidA (z : Fin N) : Prop :=
    ∃ hz : z.val < m - 2, (σ ⟨m - 2, by omega⟩).val < (σ ⟨z.val, by omega⟩).val
  let TopA (z : Fin N) : Prop :=
    z.val = m - 1 ∨ ∃ hz : m ≤ z.val, (σ ⟨1, by omega⟩).val ≤ (σ ⟨z.val - (m - 2), by omega⟩).val
  let BelowB (z : Fin N) : Prop :=
    z.val = m - 2 ∨ ∃ hz : z.val < m - 2, (σ ⟨z.val, by omega⟩).val ≤ (σ ⟨m - 2, by omega⟩).val
  let MidB (z : Fin N) : Prop :=
    ∃ hz : m ≤ z.val, (σ ⟨z.val - (m - 2), by omega⟩).val < (σ ⟨1, by omega⟩).val
  have stepA : ∀ u v : Fin N, WindowChainLess σ S u v →
      (MidA u ∨ TopA u) → (MidA v ∨ TopA v) := by
    intro u v huv hu
    rcases huv with ⟨i, hi, a, b, hua, hvb, hab⟩
    have hu_eq : u.val = i + a.val := hua
    have hv_eq : v.val = i + b.val := hvb
    have habv : (σ a).val < (σ b).val := Fin.lt_def.mp hab
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have huval : u.val < m := by omega
      rcases hu with ⟨hum2, hm2lt⟩ | (hum1 | ⟨hum, _⟩)
      · have hae : a = ⟨u.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hae] at habv
        have hva : (σ ⟨m - 2, by omega⟩).val < (σ b).val := lt_trans hm2lt habv
        by_cases hbm2 : b.val < m - 2
        · left
          refine ⟨by omega, ?_⟩
          rw [show (⟨v.val, by omega⟩ : Fin m) = b from Fin.ext (by dsimp only; omega)]
          exact hva
        · have hbm2ne : b.val ≠ m - 2 := fun h => by
            have hv : (σ ⟨m - 2, by omega⟩).val = (σ b).val :=
              congrArg (fun x => (σ x).val) (Fin.ext (by simp [h]))
            omega
          have hbv : b.val = m - 1 := by omega
          right; left; omega
      · have ham1 : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ham1] at habv
        have hlt : m - 1 < (σ b).val := by simpa [hlast] using habv
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_pred_of_lt (σ b).isLt))
      · omega
    · rcases hu with ⟨hum2, _⟩ | (hum1 | ⟨hum, hge⟩)
      · omega
      · have ha1 : a = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha1] at habv
        have hb01 : ¬ b.val = 0 := by
          intro hb0
          have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
          rw [hb'] at habv
          have : (σ ⟨1, by omega⟩).val < 0 := by simp [hfirst] at habv
          omega
        have hb1 : ¬ b.val = 1 := by
          intro hb1'
          have hb' : b = ⟨1, by omega⟩ := Fin.ext hb1'
          rw [hb'] at habv
          exact lt_irrefl _ habv
        right; right
        refine ⟨by omega, ?_⟩
        have hbEq : (⟨v.val - (m - 2), by omega⟩ : Fin m) = b := Fin.ext (by dsimp only; omega)
        rw [hbEq]
        exact le_of_lt habv
      · have haEq : a = ⟨u.val - (m - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [haEq] at habv
        have hlt : (σ ⟨1, by omega⟩).val < (σ b).val := lt_of_le_of_lt hge habv
        have hb0 : b.val ≠ 0 := by
          intro h0
          rw [show b = ⟨0, by omega⟩ from Fin.ext h0] at hlt
          rw [hfirst] at hlt
          omega
        have hb1 : b.val ≠ 1 := by
          intro h1'
          rw [show b = ⟨1, by omega⟩ from Fin.ext h1'] at hlt
          exact lt_irrefl _ hlt
        right; right
        refine ⟨by omega, ?_⟩
        have hbEq : (⟨v.val - (m - 2), by omega⟩ : Fin m) = b := Fin.ext (by dsimp only; omega)
        rw [hbEq]
        exact le_of_lt hlt
  have reachA : ∀ v : Fin N, WindowPosetLess σ S xA v → (MidA v ∨ TopA v) := by
    intro v hv
    have hxA : MidA xA := ⟨hpMidLt, by
      show (σ ⟨m - 2, by omega⟩).val < (σ ⟨pMid.val, by omega⟩).val
      rw [show (⟨pMid.val, by omega⟩ : Fin m) = pMid from Fin.ext rfl, hpMidVal]
      omega⟩
    induction hv with
    | single h => exact stepA xA _ h (Or.inl hxA)
    | tail _ hlastStep ih => exact stepA _ _ hlastStep ih
  have stepGeM1 : ∀ u v : Fin N, WindowChainLess σ S u v →
      m - 1 ≤ u.val → m - 1 ≤ v.val := by
    intro u v huv hum1
    rcases huv with ⟨i, hi, a, b, hua, hvb, hab⟩
    have hu_eq : u.val = i + a.val := hua
    have hv_eq : v.val = i + b.val := hvb
    have habv : (σ a).val < (σ b).val := Fin.lt_def.mp hab
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have ham1 : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ham1] at habv
      have hlt : m - 1 < (σ b).val := by simpa [hlast] using habv
      exact absurd hlt (Nat.not_lt.mpr (Nat.le_pred_of_lt (σ b).isLt))
    · have ha1 : a.val ≠ 0 := by omega
      have hb0 : b.val ≠ 0 := by
        intro hb0'
        have hbEq : b = ⟨0, by omega⟩ := Fin.ext hb0'
        rw [hbEq] at habv
        have hlt : (σ a).val < 0 := by simp [hfirst] at habv
        omega
      omega
  have reachGeM1 : ∀ v : Fin N, WindowPosetLess σ S yB v → m - 1 ≤ v.val := by
    intro v hv
    have hyGe : m - 1 ≤ yB.val := by dsimp [yB]; omega
    induction hv with
    | single h => exact stepGeM1 yB _ h hyGe
    | tail _ hlastStep ih => exact stepGeM1 _ _ hlastStep ih
  rcases hchain hstarts hirr xA yB hxyNe with hxy | hyx
  · rcases reachA yB hxy with ⟨hyLt, _⟩ | (hyM1 | ⟨_, hyGe⟩)
    · dsimp [yB] at hyLt; omega
    · dsimp [yB] at hyM1; omega
    · have hqEq : (⟨yB.val - (m - 2), by omega⟩ : Fin m) = qMid := Fin.ext (by dsimp [yB]; omega)
      rw [hqEq] at hyGe
      change (σ ⟨1, by omega⟩).val ≤ (σ qMid).val at hyGe
      rw [hqMidVal] at hyGe
      omega
  · have hxGe := reachGeM1 xA hyx
    dsimp [xA] at hxGe
    omega

end

/-- At the pattern length the sole possible prescribed occurrence orders
the entire word, so it contributes exactly one elementary polynomial. -/
theorem literalPrescribedPolynomial_fullWindow {m : ℕ} (σ : Pattern m) (d : ℕ) :
    literalPrescribedPolynomial σ {0} m d = MvPolynomial.esymm (Fin d) ℚ m := by
  have hchain : WindowPosetIsChain (n := m) σ {0} := by
    intro p q hpq
    rcases lt_or_gt_of_ne (σ.injective.ne hpq) with h | h
    · exact Or.inl (Relation.TransGen.single
        ⟨0, by simp, p, q, (Nat.zero_add _).symm, (Nat.zero_add _).symm, h⟩)
    · exact Or.inr (Relation.TransGen.single
        ⟨0, by simp, q, p, (Nat.zero_add _).symm, (Nat.zero_add _).symm, h⟩)
  apply MvPolynomial.ext
  intro v
  rw [literalPrescribedPolynomial_coefficient, elementaryPolynomial_coefficient,
    selectedConstraintContentCount_eq_strictWindowLabelContentCount σ {0} v (by simp),
    strictWindowLabelContentCount_eq_elementary σ {0} (singleton_windowPosetLess_irrefl σ 0)
      hchain]

/-- The length-two avoidance example after Theorem 1.1. -/
theorem literalAvoid12Polynomial (d : ℕ) :
    literalFixedCountPolynomial (Equiv.refl (Fin 2)) 2 d 0 =
      (MvPolynomial.esymm (Fin d) ℚ 1) ^ 2 - MvPolynomial.esymm (Fin d) ℚ 2 := by
  classical
  let σ : Pattern 2 := Equiv.refl _
  have hzero : literalFixedCountPolynomial σ 2 d 0 = literalExactPositionPolynomial σ ∅ 2 d := by
    simp [literalFixedCountPolynomial, literalExactPositionPolynomial, occurrenceCount]
  have hj : (extraAvailableStarts 2 2 ∅).powerset = {∅, {0}} := by
    have hs : extraAvailableStarts 2 2 ∅ = {0} := by
      ext i
      simp [extraAvailableStarts, mem_availableStarts_iff]
    rw [hs]
    decide
  rw [hzero, literalExactPositionPolynomial_inclusionExclusion σ ∅ (Finset.empty_subset _),
    hj, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [literalPrescribedPolynomial_empty, literalPrescribedPolynomial_fullWindow, sub_eq_add_neg]

/-! ## Formal inverses and the assembly theorem -/

private theorem eq_ringInverse {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    b = Ring.inverse a := by
  let u : Rˣ := ⟨a, b, h, (mul_comm b a).trans h⟩
  exact (Ring.inverse_unit u).symm

/-- Lemma 2.1 in the ring ℚ[t][[x₁,…,x_d]]. The occurrence series is
evaluated at 1+t by the coefficient homomorphism in `literalMarkedSeries_substitution`. -/
theorem marked_cluster_decomposition {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) (d : ℕ) :
    literalMarkedSeries σ d =
      Ring.inverse (1 - literalE1Series d - literalClusterSeries σ d) :=
  eq_ringInverse (literalMarkedSeries_formal_inverse σ hm)

/-- Proposition 4.1. The weighted denominator is a finite multivariate
polynomial. Its coefficients are given by `chainClusterPolynomial_coefficient`
followed by the substitution t = u−1. -/
theorem IsChainPattern.generating_function {m : ℕ} {σ : Pattern m}
    (hσ : IsChainPattern σ) (hm : 0 < m) (d : ℕ) :
    literalOccurrenceSeries σ d =
      Ring.inverse (literalWeightedDenominator σ d : MvPowerSeries (Fin d) (Polynomial ℚ)) :=
  eq_ringInverse (hσ.literalWeightedGeneratingFunction_pos hm)

universe u

/-- Sections 1–4. The equivalences, formal identities, quotient tests,
endpoint obstruction, and explicit families use the same physical start sets.
The merge assertion is polymorphic in the finite poset. -/
theorem sc_a1_main :
    (∀ (m : ℕ) (σ : Pattern m), 2 ≤ m →
      (IsStable σ ↔ SatisfiesSingleRepeatTest σ) ∧
      (SatisfiesSingleRepeatTest σ ↔ IsChainPattern σ) ∧
      (IsChainPattern σ ↔ HasExactPositionContentSymmetry σ)) ∧
    (∀ (m : ℕ) (σ : Pattern m), 2 ≤ m → ∀ d : ℕ,
      literalMarkedSeries σ d =
        Ring.inverse (1 - literalE1Series d - literalClusterSeries σ d)) ∧
    (∀ (α : Type u) [Fintype α] [PartialOrder α],
      (¬ ∀ a b : α, a ≤ b ∨ b ≤ a) →
        (∃ (f : α → Fin (Fintype.card α - 1)) (c : Fin (Fintype.card α - 1)),
          StrictMono f ∧ Function.Surjective f ∧
            ∀ j, (Finset.univ.filter fun a : α => f a = j).card =
              singleRepeatContent c j) ∧
        (∀ (_hmin : ∃! z : α, Minimal (fun _ => True) z)
          (f : α → Fin (Fintype.card α - 1)) (c : Fin (Fintype.card α - 1)),
          StrictMono f →
          (∀ j, (Finset.univ.filter fun a : α => f a = j).card =
            singleRepeatContent c j) → c.val ≠ 0)) ∧
    (∀ (m d : ℕ) (σ : Pattern m), 2 ≤ m → SatisfiesSingleRepeatTest σ →
      ∀ π : Equiv.Perm (Fin d),
        Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ))
          (MvPowerSeries.rename π (literalClusterSeries σ d)) =
        Ideal.Quotient.mk (paperSeriesIdeal d (Polynomial ℚ)) (literalClusterSeries σ d)) ∧
    (∀ (m d L : ℕ) (σ : Pattern m), 2 ≤ m → SatisfiesSingleRepeatTestThrough σ L →
      ∀ π : Equiv.Perm (Fin d),
        Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (Polynomial ℚ))
          (MvPowerSeries.rename π (literalClusterSeries σ d)) =
        Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (Polynomial ℚ)) (literalClusterSeries σ d)) ∧
    (∀ (m : ℕ) (σ : Pattern m) (hm : 2 ≤ m), SatisfiesSingleRepeatTest σ →
      ({σ (patternFirst hm), σ (patternLast hm)} : Finset (Fin m)) =
        {patternFirst hm, patternLast hm}) ∧
    (∀ (m : ℕ) (σ : Pattern m), IsChainPattern σ → 0 < m → ∀ d : ℕ,
      literalOccurrenceSeries σ d =
        Ring.inverse (literalWeightedDenominator σ d : MvPowerSeries (Fin d) (Polynomial ℚ))) ∧
    (∀ (m : ℕ) (σ τ : Pattern m), 0 < m → IsChainPattern σ → IsChainPattern τ →
      (SameOverlapShifts σ τ ↔ OccurrenceCountsEquidistributed σ τ) ∧
      (OccurrenceCountsEquidistributed σ τ ↔ ExactPositionSetsEquidistributed σ τ)) ∧
    (∀ (m : ℕ) (hm : 5 ≤ m),
      IsStable (counterfamilyPattern m (by omega)) ∧
      ¬ Monotone (counterfamilyPattern m (by omega)) ∧
      ¬ Antitone (counterfamilyPattern m (by omega))) ∧
    (∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ σ : Pattern m,
      IsStable σ ↔ σ = Equiv.refl (Fin m) ∨ σ = Fin.revPerm) ∧
    (∀ σ : Pattern 5, IsStable σ ↔ σ ∈ shortStablePatterns5) :=
  ⟨fun _ => mainTheorem_conditions_equivalent,
    fun _ => marked_cluster_decomposition,
    fun α _ _ => finitePoset_merge_lemma (α := α),
    fun _ _ => literalClusterSeries_quotient_invariant,
    fun _ _ _ => literalClusterSeries_quotient_invariant_through,
    fun _ => extreme_endpoints_of_singleRepeatTest,
    fun _ _ hσ => hσ.generating_function,
    fun _ _ _ => overlap_equivalence,
    fun _ => counterfamily_stable_nonmonotone,
    short_classification⟩

end Proofs.StableChainPatterns.SC_A1
