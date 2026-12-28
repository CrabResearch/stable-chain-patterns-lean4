import Proofs.StableChainPatterns.SC_A1_ClustersAndCharacterization

/-!
# Stable consecutive patterns, §§5–6 and assembly

Adapted from Alex Chengyu Li's accompanying StableChain proofs. The single-pattern
objects are those of SC_A1. Mixed marks retain their physical start and their
family member throughout decomposition, coefficient extraction and overlap tests.
Ranks and letters are zero-based.
-/

namespace Proofs.StableChainPatterns.SC_ASM

open Proofs.StableChainPatterns.SC_A1

section

/-! ## Joint occurrences and pattern-labelled marks -/

/-- The number of positions below `a` in the strict order induced by a
permutation is exactly the zero-based value of `σ a`. -/
theorem patternLowerPositions_card {m : ℕ} (σ : Pattern m) (a : Fin m) :
    (Finset.univ.filter fun b : Fin m => σ b < σ a).card = (σ a).val := by
  classical
  calc
    (Finset.univ.filter fun b : Fin m => σ b < σ a).card =
        (Finset.univ : Finset (Fin (σ a).val)).card := by
      apply Finset.card_bij
          (fun b hb =>
            ⟨(σ b).val, by
              exact Fin.mk_lt_mk.mp (Finset.mem_filter.mp hb).2⟩)
      · intro b hb
        exact Finset.mem_univ _
      · intro b hb c hc hbc
        have hval : (σ b).val = (σ c).val :=
          congrArg (fun x : Fin (σ a).val => x.val) hbc
        exact σ.injective (Fin.ext hval)
      · intro c hc
        let v : Fin m := ⟨c.val, by
          exact lt_trans c.isLt (σ a).isLt⟩
        let b : Fin m := σ.symm v
        have hbValue : σ b = v := σ.apply_symm_apply v
        have hbLt : σ b < σ a := by
          apply Fin.mk_lt_mk.mpr
          have hbVal : (σ b).val = c.val := by
            simpa [v] using congrArg Fin.val hbValue
          exact hbVal ▸ c.isLt
        refine ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbLt⟩, ?_⟩
        apply Fin.ext
        simp [hbValue, v]
    _ = (σ a).val := by simp

/-- Two occurrences on the same literal window determine the same pattern.
Thus distinct patterns cannot both occur at one physical start. -/
theorem occurrenceAt_pattern_unique
    {m n d i : ℕ} {σ τ : Pattern m} {w : Word n d}
    (hσ : OccurrenceAt σ w i) (hτ : OccurrenceAt τ w i) : σ = τ := by
  rcases hσ with ⟨hboundσ, hcmpσ⟩
  rcases hτ with ⟨hboundτ, hcmpτ⟩
  apply Equiv.ext
  intro a
  apply Fin.ext
  have hfilters :
      (Finset.univ.filter fun b : Fin m => σ b < σ a) =
        (Finset.univ.filter fun b : Fin m => τ b < τ a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      σ b < σ a ↔
          w ⟨i + b.val, by omega⟩ < w ⟨i + a.val, by omega⟩ :=
        (hcmpσ b a).symm
      _ ↔ τ b < τ a := hcmpτ b a
  have hcard := congrArg Finset.card hfilters
  simpa [patternLowerPositions_card] using hcard

/-- A member of the finite family, retaining the proof of family membership. -/
abbrev PatternMember {m : ℕ} (B : Finset (Pattern m)) :=
  {τ : Pattern m // τ ∈ B}

/-- One mixed mark is a pattern identity and one physical occurrence start. -/
abbrev MixedMark {m : ℕ} (B : Finset (Pattern m)) :=
  PatternMember B × ℕ

/-- All actual pattern-and-position occurrences in one literal host word. -/
noncomputable def mixedOccurrenceMarks
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d) :
    Finset (MixedMark B) := by
  classical
  exact Finset.univ.biUnion fun τ : PatternMember B =>
    (occurrenceStarts τ.1 w).image fun i => (τ, i)

theorem mem_mixedOccurrenceMarks_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (z : MixedMark B) :
    z ∈ mixedOccurrenceMarks B w ↔ OccurrenceAt z.1.1 w z.2 := by
  classical
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨τ, -, hτ⟩
    rcases Finset.mem_image.mp hτ with ⟨i, hi, hzi⟩
    have hpattern : τ = z.1 := congrArg Prod.fst hzi
    have hstart : i = z.2 := congrArg Prod.snd hzi
    simpa [hpattern, hstart] using
      (mem_occurrenceStarts_iff τ.1 w).mp hi
  · intro hz
    apply Finset.mem_biUnion.mpr
    refine ⟨z.1, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨z.2, (mem_occurrenceStarts_iff z.1.1 w).mpr hz, rfl⟩

theorem mixedOccurrenceMarks_same_start_pattern_eq
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {x y : MixedMark B}
    (hx : x ∈ mixedOccurrenceMarks B w)
    (hy : y ∈ mixedOccurrenceMarks B w)
    (hstart : x.2 = y.2) : x.1 = y.1 := by
  apply Subtype.ext
  apply occurrenceAt_pattern_unique
  · exact (mem_mixedOccurrenceMarks_iff B w x).mp hx
  · simpa [hstart] using (mem_mixedOccurrenceMarks_iff B w y).mp hy

/-- Every actual mixed occurrence may be marked or unmarked independently. -/
noncomputable def mixedMarkedSelections
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d) :
    Finset (Finset (MixedMark B)) :=
  (mixedOccurrenceMarks B w).powerset

theorem mem_mixedMarkedSelections_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (M : Finset (MixedMark B)) :
    M ∈ mixedMarkedSelections B w ↔ M ⊆ mixedOccurrenceMarks B w := by
  exact Finset.mem_powerset

/-- The literal vector of occurrence counts, indexed by actual family members. -/
noncomputable def jointOccurrenceCounts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d) :
    PatternMember B → ℕ :=
  fun τ => occurrenceCount τ.1 w

/-- Exact-content, exact joint-count fiber. -/
noncomputable def jointOccurrenceContentCount
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ)
    (k : Fin d → ℕ) (c : PatternMember B → ℕ) : ℕ :=
  ((wordsWithContent n d k).filter fun w =>
    jointOccurrenceCounts B w = c).card

/-- Condition (i) of manuscript Theorem `thm:joint`. -/
def IsJointlyStable {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ (d n : ℕ), 1 ≤ d →
    ∀ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
      (c : PatternMember B → ℕ),
      jointOccurrenceContentCount B n d k c =
        jointOccurrenceContentCount B n d (permuteContent π k) c

/-- Condition (ii) of manuscript Theorem `thm:joint`. -/
def SatisfiesJointSingleRepeatTest
    {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → ∀ a b : Fin d,
    ∀ c : PatternMember B → ℕ,
      jointOccurrenceContentCount B n d (singleRepeatContent a) c =
        jointOccurrenceContentCount B n d (singleRepeatContent b) c

/-- Strict comparisons imposed by the selected labelled windows. -/
def MixedWindowChainLess
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (p q : Fin n) : Prop :=
  ∃ z ∈ M, ∃ a b : Fin m,
    p.val = z.2 + a.val ∧ q.val = z.2 + b.val ∧ z.1.1 a < z.1.1 b

def MixedWindowPosetLess
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (p q : Fin n) : Prop :=
  Relation.TransGen (MixedWindowChainLess M) p q

def IsStrictMixedWindowLabeling
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d) : Prop :=
  ∀ p q : Fin n, MixedWindowPosetLess M p q → w p < w q

def MixedWindowPosetIsChain
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : Prop :=
  ∀ p q : Fin n, p ≠ q →
    MixedWindowPosetLess M p q ∨ MixedWindowPosetLess M q p

/-- The physical starts underlying a labelled mixed selection. -/
def mixedSelectedStarts
    {m : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B)) :
    Finset ℕ :=
  M.image Prod.snd

/-- Condition (iii): every consistent connected mixed marked-window system is
a chain on all of its literal physical positions. -/
def IsMixedChainFamily {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ {N : ℕ} (M : Finset (MixedMark B)),
    ClusterStarts m N (mixedSelectedStarts M) →
    (∀ p : Fin N, ¬ MixedWindowPosetLess M p p) →
      MixedWindowPosetIsChain (n := N) M

end

section

/-! ### Strict labelings of mixed windows -/

/-- Actual selected mixed occurrences realize every generating comparison. -/
theorem mixed_selected_occurrences_strict_on_generators
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hocc : ∀ z ∈ M, OccurrenceAt z.1.1 w z.2) :
    ∀ p q : Fin n, MixedWindowChainLess M p q → w p < w q := by
  intro p q hpq
  rcases hpq with ⟨z, hz, a, b, hpa, hqb, hab⟩
  rcases hocc z hz with ⟨hbound, hcmp⟩
  have hp : p = ⟨z.2 + a.val, by omega⟩ := Fin.ext hpa
  have hq : q = ⟨z.2 + b.val, by omega⟩ := Fin.ext hqb
  have hpw := congrArg w hp
  have hqw := congrArg w hq
  calc
    w p = w ⟨z.2 + a.val, by omega⟩ := hpw
    _ < w ⟨z.2 + b.val, by omega⟩ := (hcmp a b).mpr hab
    _ = w q := hqw.symm

/-- Actual selected mixed occurrences strictly label the full transitive mixed
window relation. -/
theorem mixed_selected_occurrences_strict_labeling
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hocc : ∀ z ∈ M, OccurrenceAt z.1.1 w z.2) :
    IsStrictMixedWindowLabeling M w := by
  intro p q hpq
  have hgen := mixed_selected_occurrences_strict_on_generators M w hocc
  induction hpq with
  | single h => exact hgen _ _ h
  | tail _ hlast ih => exact lt_trans ih (hgen _ _ hlast)

/-- A literal subset of the actual mixed occurrence marks has the required
strict mixed labeling. -/
theorem mixed_marked_selection_strict_labeling
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (M : Finset (MixedMark B))
    (hM : M ⊆ mixedOccurrenceMarks B w) :
    IsStrictMixedWindowLabeling M w := by
  apply mixed_selected_occurrences_strict_labeling M w
  intro z hz
  exact (mem_mixedOccurrenceMarks_iff B w z).mp (hM hz)

/-- Conversely, a strict mixed labeling realizes every selected labelled
window as the occurrence of its retained pattern, provided the literal window
is in bounds. -/
theorem strict_mixed_labeling_selected_occurrences
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    (hlabel : IsStrictMixedWindowLabeling M w) :
    ∀ z ∈ M, OccurrenceAt z.1.1 w z.2 := by
  intro z hz
  have hb := hbound z hz
  refine ⟨hb, ?_⟩
  intro a b
  have haBound : z.2 + a.val < n :=
    lt_of_lt_of_le (Nat.add_lt_add_left a.isLt z.2) hb
  have hbBound : z.2 + b.val < n :=
    lt_of_lt_of_le (Nat.add_lt_add_left b.isLt z.2) hb
  constructor
  · intro hw
    rcases lt_trichotomy (z.1.1 a) (z.1.1 b) with hab | heq | hba
    · exact hab
    · have hae : a = b := z.1.1.injective heq
      subst b
      exact (lt_irrefl (w ⟨z.2 + a.val, haBound⟩) hw).elim
    · have hrel : MixedWindowPosetLess M
          ⟨z.2 + b.val, hbBound⟩ ⟨z.2 + a.val, haBound⟩ :=
        Relation.TransGen.single ⟨z, hz, b, a, rfl, rfl, hba⟩
      have hreverse := hlabel _ _ hrel
      exact (lt_asymm hw hreverse).elim
  · intro hab
    exact hlabel _ _ (Relation.TransGen.single
      ⟨z, hz, a, b, rfl, rfl, hab⟩)

theorem mixed_selected_occurrences_iff_strict_labeling
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hbound : ∀ z ∈ M, z.2 + m ≤ n) :
    (∀ z ∈ M, OccurrenceAt z.1.1 w z.2) ↔
      IsStrictMixedWindowLabeling M w := by
  constructor
  · exact mixed_selected_occurrences_strict_labeling M w
  · exact strict_mixed_labeling_selected_occurrences M w hbound

theorem mixedWindowPosetLess_irrefl_of_labeling
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hlabel : IsStrictMixedWindowLabeling M w) (p : Fin n) :
    ¬ MixedWindowPosetLess M p p := by
  intro hcycle
  exact (lt_irrefl (w p)) (hlabel p p hcycle)

theorem mixed_marked_selection_acyclic
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (M : Finset (MixedMark B))
    (hM : M ⊆ mixedOccurrenceMarks B w) :
    ∀ p : Fin n, ¬ MixedWindowPosetLess M p p := by
  exact mixedWindowPosetLess_irrefl_of_labeling M w
    (mixed_marked_selection_strict_labeling B w M hM)

/-- Literal lower set in the mixed transitive relation. -/
noncomputable def mixedWindowLowerSet
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (p : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun q => MixedWindowPosetLess M q p

theorem mem_mixedWindowLowerSet_iff
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (p q : Fin n) :
    q ∈ mixedWindowLowerSet M p ↔ MixedWindowPosetLess M q p := by
  classical
  simp [mixedWindowLowerSet]

theorem mixedWindowLowerSet_ssubset_of_less
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    {p q : Fin n} (hpq : MixedWindowPosetLess M p q) :
    mixedWindowLowerSet M p ⊂ mixedWindowLowerSet M q := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro r hr
    exact (mem_mixedWindowLowerSet_iff M q r).mpr
      (Relation.TransGen.trans
        ((mem_mixedWindowLowerSet_iff M p r).mp hr) hpq)
  · intro heq
    have hpInQ : p ∈ mixedWindowLowerSet M q :=
      (mem_mixedWindowLowerSet_iff M q p).mpr hpq
    have hpInP : p ∈ mixedWindowLowerSet M p := heq ▸ hpInQ
    exact hirr p ((mem_mixedWindowLowerSet_iff M p p).mp hpInP)

theorem mixedWindowLowerSet_card_lt_of_less
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    {p q : Fin n} (hpq : MixedWindowPosetLess M p q) :
    (mixedWindowLowerSet M p).card < (mixedWindowLowerSet M q).card := by
  exact Finset.card_lt_card
    (mixedWindowLowerSet_ssubset_of_less M hirr hpq)

theorem mixedWindowLowerSet_card_lt_length
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (p : Fin n) : (mixedWindowLowerSet M p).card < n := by
  classical
  have hsub : mixedWindowLowerSet M p ⊆ (Finset.univ : Finset (Fin n)) :=
    fun q hq => Finset.mem_univ q
  have hne : mixedWindowLowerSet M p ≠ (Finset.univ : Finset (Fin n)) := by
    intro heq
    have hp : p ∈ mixedWindowLowerSet M p := heq.symm ▸ Finset.mem_univ p
    exact hirr p ((mem_mixedWindowLowerSet_iff M p p).mp hp)
  have hcard := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  simpa using hcard

/-- Canonical strict labeling of any acyclic mixed relation by lower-set
cardinality. -/
noncomputable def mixedWindowRankWord
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p) : Word n n :=
  fun p => ⟨(mixedWindowLowerSet M p).card,
    mixedWindowLowerSet_card_lt_length M hirr p⟩

theorem mixedWindowRankWord_strict_labeling
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p) :
    IsStrictMixedWindowLabeling M (mixedWindowRankWord M hirr) := by
  intro p q hpq
  exact mixedWindowLowerSet_card_lt_of_less M hirr hpq

/-- Acyclicity plus literal bounds produces all selected mixed occurrences in
one host word. -/
theorem acyclic_mixed_selected_occurrences
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p) :
    ∀ z ∈ M, OccurrenceAt z.1.1 (mixedWindowRankWord M hirr) z.2 :=
  strict_mixed_labeling_selected_occurrences M
    (mixedWindowRankWord M hirr) hbound
    (mixedWindowRankWord_strict_labeling M hirr)

/-- A consistent literal mixed system cannot carry two distinct patterns at
the same physical start. -/
theorem acyclic_mixed_same_start_pattern_eq
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    {x y : MixedMark B} (hx : x ∈ M) (hy : y ∈ M)
    (hstart : x.2 = y.2) : x.1 = y.1 := by
  apply Subtype.ext
  apply occurrenceAt_pattern_unique
  · exact acyclic_mixed_selected_occurrences M hbound hirr x hx
  · simpa [hstart] using
      (acyclic_mixed_selected_occurrences M hbound hirr y hy)

end

section

/-! ### The multivariate binomial transform -/

/-- Uniform finite code for the exact joint occurrence-count vector. -/
abbrev JointCountCode {m : ℕ} (B : Finset (Pattern m)) (n : ℕ) :=
  PatternMember B → Fin (n + 2)

noncomputable def jointOccurrenceCountCode
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d) :
    JointCountCode B n :=
  fun τ => ⟨occurrenceCount τ.1 w,
    occurrenceCount_lt_length_add_two τ.1 w⟩

@[simp] theorem jointOccurrenceCountCode_val
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (τ : PatternMember B) :
    (jointOccurrenceCountCode B w τ).val = occurrenceCount τ.1 w := rfl

/-- Fixed-length, fixed-content coefficient of the separate substitutions,
indexed by the complete selected-mark count vector. -/
noncomputable def jointMarkedCoefficient
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  ∑ w ∈ wordsWithContent n d k,
    ∏ τ : PatternMember B, Nat.choose (occurrenceCount τ.1 w) (r τ)

/-- The exact finite multivariate binomial transform from joint occurrence
fibers to separately marked coefficients. -/
theorem jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      ∑ c : JointCountCode B n,
        jointOccurrenceContentCount B n d k (fun τ => (c τ).val) *
          ∏ τ : PatternMember B, Nat.choose (c τ).val (r τ) := by
  classical
  unfold jointMarkedCoefficient
  let W := wordsWithContent n d k
  have hmaps : ∀ w ∈ W,
      jointOccurrenceCountCode B w ∈
        (Finset.univ : Finset (JointCountCode B n)) := by
    intro w hw
    exact Finset.mem_univ _
  calc
    (∑ w ∈ W,
        ∏ τ : PatternMember B,
          Nat.choose (occurrenceCount τ.1 w) (r τ)) =
        ∑ c : JointCountCode B n,
          ∑ w ∈ W with jointOccurrenceCountCode B w = c,
            ∏ τ : PatternMember B,
              Nat.choose (occurrenceCount τ.1 w) (r τ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps
        (fun w => ∏ τ : PatternMember B,
          Nat.choose (occurrenceCount τ.1 w) (r τ))
    _ = ∑ c : JointCountCode B n,
        jointOccurrenceContentCount B n d k (fun τ => (c τ).val) *
          ∏ τ : PatternMember B, Nat.choose (c τ).val (r τ) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hfiber :
          (W.filter fun w => jointOccurrenceCountCode B w = c) =
            (W.filter fun w =>
              jointOccurrenceCounts B w = fun τ => (c τ).val) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hcode⟩
          refine ⟨hw, ?_⟩
          funext τ
          exact congrArg (fun f => (f τ).val) hcode
        · rintro ⟨hw, hcount⟩
          refine ⟨hw, ?_⟩
          funext τ
          apply Fin.ext
          exact congrFun hcount τ
      rw [Finset.sum_const_nat]
      · rw [hfiber]
        rfl
      · intro w hw
        have hcode := (Finset.mem_filter.mp hw).2
        apply Finset.prod_congr rfl
        intro τ hτ
        exact congrArg (fun s => Nat.choose s (r τ))
          (congrArg (fun f => (f τ).val) hcode)

/-- Equality of every exact joint count fiber implies equality of every
separately marked coefficient. -/
theorem jointMarkedCoefficient_eq_of_jointOccurrenceContentCount_eq
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ)
    (k l : Fin d → ℕ)
    (hcount : ∀ c : PatternMember B → ℕ,
      jointOccurrenceContentCount B n d k c =
        jointOccurrenceContentCount B n d l c)
    (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      jointMarkedCoefficient B n d l r := by
  rw [jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose,
    jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose]
  apply Finset.sum_congr rfl
  intro c hc
  rw [hcount]

/-- Manuscript condition (ii), after the literal independent substitutions,
at every finite multidegree. -/
theorem jointSingleRepeatTest_markedCoefficient
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B)
    {d n : ℕ} (hd : 1 ≤ d) (a b : Fin d)
    (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d (singleRepeatContent a) r =
      jointMarkedCoefficient B n d (singleRepeatContent b) r := by
  apply jointMarkedCoefficient_eq_of_jointOccurrenceContentCount_eq
  intro c
  exact htest d n hd a b c

end

section

/-! ### The single-repeat test follows from joint stability -/

theorem IsJointlyStable.satisfiesJointSingleRepeatTest
    {m : ℕ} {B : Finset (Pattern m)} (hstable : IsJointlyStable B) :
    SatisfiesJointSingleRepeatTest B := by
  intro d n hd a b c
  have h := hstable d n hd (singleRepeatContent a) (Equiv.swap a b) c
  change jointOccurrenceContentCount B n d (singleRepeatContent a) c =
      jointOccurrenceContentCount B n d
        (permuteContent (Equiv.swap a b) (singleRepeatContent a)) c at h
  rw [permuteContent_swap_singleRepeatContent a b] at h
  exact h

theorem IsJointlyStable.singleRepeat_markedCoefficient
    {m : ℕ} {B : Finset (Pattern m)} (hstable : IsJointlyStable B)
    {d n : ℕ} (hd : 1 ≤ d) (a b : Fin d)
    (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d (singleRepeatContent a) r =
      jointMarkedCoefficient B n d (singleRepeatContent b) r :=
  jointSingleRepeatTest_markedCoefficient
    hstable.satisfiesJointSingleRepeatTest hd a b r

end

section

/-! ### The first position is the unique minimum -/

def MixedWindowPosetHasUniqueMinimum
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : Prop :=
  ∃ z : Fin n, ∀ p : Fin n, p ≠ z → MixedWindowPosetLess M z p

theorem mixedWindowStart_lt_laterPosition_of_first_min
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    {i p : ℕ}
    (hiS : i ∈ mixedSelectedStarts M) (hiN : i < N) (hpN : p < N)
    (hip : i < p) (hpWindow : p < i + m) :
    MixedWindowPosetLess M (⟨i, hiN⟩ : Fin N) ⟨p, hpN⟩ := by
  classical
  rcases Finset.mem_image.mp hiS with ⟨z, hzM, hzi⟩
  have hzStart : z.2 = i := hzi
  let b : Fin m := ⟨p - i, by omega⟩
  have hbne : b ≠ patternFirst hm := by
    intro hb
    have hval := congrArg Fin.val hb
    simp [b, patternFirst] at hval
    omega
  have hσne : z.1.1 b ≠ patternFirst hm := by
    intro hσ
    have : z.1.1 b = z.1.1 (patternFirst hm) :=
      hσ.trans (hfirst z.1).symm
    exact hbne (z.1.1.injective this)
  have hlt : z.1.1 (patternFirst hm) < z.1.1 b := by
    rw [hfirst z.1]
    exact patternFirst_lt_of_ne hm hσne
  exact Relation.TransGen.single
    ⟨z, hzM, patternFirst hm, b,
      by simp [patternFirst, hzStart],
      by simp [b, hzStart]; omega, hlt⟩

theorem mixed_cluster_selectedStart_above_first
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (j : ℕ) (hjS : j ∈ mixedSelectedStarts M) (hj0 : j ≠ 0) :
    MixedWindowPosetLess M
      (⟨0, by have := hS.1; omega⟩ : Fin N)
      ⟨j, by have := hS.2.2.2.1 j hjS; omega⟩ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      have h0j : 0 < j := Nat.pos_of_ne_zero hj0
      let T := (mixedSelectedStarts M).filter fun i => i < j
      have hT : T.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ?_⟩
        exact ⟨hS.2.1, h0j⟩
      let i := T.max' hT
      have hiT : i ∈ T := T.max'_mem hT
      have hiS : i ∈ mixedSelectedStarts M := (Finset.mem_filter.mp hiT).1
      have hij : i < j := (Finset.mem_filter.mp hiT).2
      have hadj : ∀ k ∈ mixedSelectedStarts M,
          ¬ (i < k ∧ k < j) := by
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
      have hijPos : MixedWindowPosetLess M
          (⟨i, hiN⟩ : Fin N) ⟨j, hjN⟩ :=
        mixedWindowStart_lt_laterPosition_of_first_min M hm hfirst
          hiS hiN hjN hij hover
      by_cases hi0 : i = 0
      · have hfin : (⟨i, hiN⟩ : Fin N) =
            (⟨0, by have := hS.1; omega⟩ : Fin N) := Fin.ext hi0
        simpa [hfin] using hijPos
      · have hzeroI := ih i hij hiS hi0
        exact Relation.TransGen.trans hzeroI hijPos

theorem mixed_cluster_firstPosition_uniqueMinimum
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M)) :
    MixedWindowPosetHasUniqueMinimum (n := N) M := by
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
    have hzp := mixedWindowStart_lt_laterPosition_of_first_min M hm hfirst
      hiS (by simpa [z] using z.isLt) p.isLt hpPos hpWindow
    simpa [z] using hzp
  · have hzeroI := mixed_cluster_selectedStart_above_first M hm hfirst
      hS i hiS hi0
    by_cases hipEq : i = p.val
    · have hipFin : (⟨i, hiN⟩ : Fin N) = p := Fin.ext hipEq
      simpa [z, hipFin] using hzeroI
    · have hipLt : i < p.val := by omega
      have hiP := mixedWindowStart_lt_laterPosition_of_first_min M hm hfirst
        hiS hiN p.isLt hipLt hpWindow
      have htrans := Relation.TransGen.trans hzeroI hiP
      simpa [z] using! htrans

end

section

/-! ### Strict labelings with prescribed content -/

noncomputable def strictMixedWindowLabelWords
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (n d : ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter fun w => IsStrictMixedWindowLabeling M w

noncomputable def strictMixedWindowLabelContentCount
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ((strictMixedWindowLabelWords M n d).filter fun w =>
    ∀ j, content w j = k j).card

/-- Literal words with prescribed content that realize every retained
pattern-and-start occurrence in M. -/
noncomputable def mixedSelectedConstraintContentCount
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (n d : ℕ) (k : Fin d → ℕ) : ℕ := by
  classical
  exact ((wordsWithContent n d k).filter fun w =>
    ∀ z ∈ M, OccurrenceAt z.1.1 w z.2).card

/-- Under the literal window bounds, prescribed mixed occurrences are exactly
strict labelings of the mixed window relation. -/
theorem mixedSelectedConstraintContentCount_eq_strict
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (k : Fin d → ℕ)
    (hbound : ∀ z ∈ M, z.2 + m ≤ n) :
    mixedSelectedConstraintContentCount M n d k =
      strictMixedWindowLabelContentCount M n d k := by
  classical
  unfold mixedSelectedConstraintContentCount
  unfold strictMixedWindowLabelContentCount strictMixedWindowLabelWords
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    wordsWithContent]
  constructor
  · rintro ⟨hcontent, hocc⟩
    exact ⟨mixed_selected_occurrences_strict_labeling M w hocc, hcontent⟩
  · rintro ⟨hlabel, hcontent⟩
    exact ⟨hcontent,
      strict_mixed_labeling_selected_occurrences M w hbound hlabel⟩

/-- A unique minimum forbids the content in which the smallest alphabet
letter is doubled: every other physical position must receive a larger label. -/
theorem strictMixedWindowLabelContentCount_singleRepeat_zero_eq_zero_of_uniqueMinimum
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hn : 2 ≤ n)
    (hmin : MixedWindowPosetHasUniqueMinimum (n := n) M) :
    strictMixedWindowLabelContentCount M n (n - 1)
      (singleRepeatContent (⟨0, by omega⟩ : Fin (n - 1))) = 0 := by
  classical
  rcases hmin with ⟨z, hz⟩
  unfold strictMixedWindowLabelContentCount
  rw [Finset.card_eq_zero]
  ext w
  constructor
  · intro hw
    simp only [Finset.mem_filter, strictMixedWindowLabelWords,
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

/-- Every acyclic mixed relation has at least one strict-labeling content
fiber, witnessed by its canonical lower-set-rank word. -/
theorem strictMixedWindowLabelContentCount_pos_of_acyclic
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p) :
    0 < strictMixedWindowLabelContentCount M n n
      (content (mixedWindowRankWord M hirr)) := by
  classical
  unfold strictMixedWindowLabelContentCount strictMixedWindowLabelWords
  apply Finset.card_pos.mpr
  refine ⟨mixedWindowRankWord M hirr, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨mixedWindowRankWord_strict_labeling M hirr, fun j => trivial⟩

end

section

/-! ### Mixed cluster coefficients -/

def mixedMarkCounts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : PatternMember B → ℕ :=
  fun τ => (M.filter fun z => z.1 = τ).card

/-- Every family member paired with every physically available start. -/
noncomputable def mixedAvailableMarks
    {m : ℕ} (B : Finset (Pattern m)) (N : ℕ) :
    Finset (MixedMark B) := by
  classical
  exact Finset.univ.biUnion fun τ : PatternMember B =>
    (availableStarts N m).image fun i => (τ, i)

theorem mem_mixedAvailableMarks_iff
    {m : ℕ} (B : Finset (Pattern m)) (N : ℕ)
    (z : MixedMark B) :
    z ∈ mixedAvailableMarks B N ↔ z.2 ∈ availableStarts N m := by
  classical
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨τ, hτ, hzτ⟩
    rcases Finset.mem_image.mp hzτ with ⟨i, hi, hzi⟩
    have hiStart : i = z.2 := congrArg Prod.snd hzi
    simpa [hiStart] using hi
  · intro hz
    apply Finset.mem_biUnion.mpr
    refine ⟨z.1, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨z.2, hz, rfl⟩

theorem mixedAvailableMark_bound
    {m : ℕ} (B : Finset (Pattern m)) (N : ℕ)
    {z : MixedMark B} (hz : z ∈ mixedAvailableMarks B N) :
    z.2 + m ≤ N := by
  exact (Finset.mem_filter.mp
    ((mem_mixedAvailableMarks_iff B N z).mp hz)).2

/-- Consistent connected mixed clusters of a fixed literal length and exact
pattern-indexed mark-count vector. -/
noncomputable def mixedClusterMarkSets
    {m : ℕ} (B : Finset (Pattern m)) (N : ℕ)
    (r : PatternMember B → ℕ) : Finset (Finset (MixedMark B)) := by
  classical
  exact (mixedAvailableMarks B N).powerset.filter fun M =>
    ClusterStarts m N (mixedSelectedStarts M) ∧
      mixedMarkCounts M = r ∧
        ∀ p : Fin N, ¬ MixedWindowPosetLess M p p

theorem mem_mixedClusterMarkSets_iff
    {m : ℕ} (B : Finset (Pattern m)) (N : ℕ)
    (r : PatternMember B → ℕ) (M : Finset (MixedMark B)) :
    M ∈ mixedClusterMarkSets B N r ↔
      M ⊆ mixedAvailableMarks B N ∧
      ClusterStarts m N (mixedSelectedStarts M) ∧
      mixedMarkCounts M = r ∧
      ∀ p : Fin N, ¬ MixedWindowPosetLess M p p := by
  classical
  simp [mixedClusterMarkSets]

/-- Coefficient of a fixed content and fixed pattern-indexed mark-count vector
in the finite mixed cluster sum. -/
noncomputable def mixedClusterCoefficient
    {m : ℕ} (B : Finset (Pattern m)) (N d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  ∑ M ∈ mixedClusterMarkSets B N r,
    strictMixedWindowLabelContentCount M N d k

/-- The common first-value orientation makes the coefficient with doubled
minimum vanish in every mixed-cluster summand. -/
theorem mixedClusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
    {m N : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hN : 2 ≤ N)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B N (N - 1)
      (singleRepeatContent (⟨0, by omega⟩ : Fin (N - 1))) r = 0 := by
  classical
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  change mixedClusterCoefficient B N (N - 1)
    (singleRepeatContent zero) r = 0
  unfold mixedClusterCoefficient
  apply Finset.sum_eq_zero
  intro M hM
  have hdata := (mem_mixedClusterMarkSets_iff B N r M).mp hM
  exact strictMixedWindowLabelContentCount_singleRepeat_zero_eq_zero_of_uniqueMinimum
    M hN (mixed_cluster_firstPosition_uniqueMinimum M hm hfirst hdata.2.1)

end

section

/-! ## Mixed marked words and their unique decomposition -/

/-- Mixed marked selections in one host word with the exact complete
pattern-indexed mark-count vector. -/
noncomputable def mixedMarkedSelectionsWithCounts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) : Finset (Finset (MixedMark B)) := by
  classical
  exact (mixedMarkedSelections B w).filter fun M => mixedMarkCounts M = r

theorem mem_mixedMarkedSelectionsWithCounts_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) (M : Finset (MixedMark B)) :
    M ∈ mixedMarkedSelectionsWithCounts B w r ↔
      M ⊆ mixedOccurrenceMarks B w ∧ mixedMarkCounts M = r := by
  classical
  simp [mixedMarkedSelectionsWithCounts, mem_mixedMarkedSelections_iff]

/-- The physical starts selected for one retained pattern. -/
noncomputable def mixedSelectionPatternStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (τ : PatternMember B) : Finset ℕ := by
  classical
  exact (M.filter fun z => z.1 = τ).image Prod.snd

theorem mem_mixedSelectionPatternStarts_iff
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (τ : PatternMember B) (i : ℕ) :
    i ∈ mixedSelectionPatternStarts M τ ↔ (τ, i) ∈ M := by
  classical
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨z, hz, hzi⟩
    have hpattern : z.1 = τ := (Finset.mem_filter.mp hz).2
    have hzpair : z = (τ, i) := Prod.ext hpattern hzi
    simpa [hzpair] using (Finset.mem_filter.mp hz).1
  · intro hi
    apply Finset.mem_image.mpr
    exact ⟨(τ, i), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩

theorem card_mixedSelectionPatternStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (τ : PatternMember B) :
    (mixedSelectionPatternStarts M τ).card = mixedMarkCounts M τ := by
  classical
  unfold mixedSelectionPatternStarts mixedMarkCounts
  apply (Finset.card_image_iff).mpr
  intro x hx y hy hxy
  have hxPattern : x.1 = τ := (Finset.mem_filter.mp hx).2
  have hyPattern : y.1 = τ := (Finset.mem_filter.mp hy).2
  exact Prod.ext (hxPattern.trans hyPattern.symm) hxy

theorem mixedSelectionPatternStarts_subset_occurrenceStarts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w) (τ : PatternMember B) :
    mixedSelectionPatternStarts M τ ⊆ occurrenceStarts τ.1 w := by
  intro i hi
  have hmark : (τ, i) ∈ M :=
    (mem_mixedSelectionPatternStarts_iff M τ i).mp hi
  have hocc : OccurrenceAt τ.1 w i :=
    (mem_mixedOccurrenceMarks_iff B w (τ, i)).mp (hM hmark)
  exact (mem_occurrenceStarts_iff τ.1 w).mpr hocc

/-- Reconstruct the literal mixed mark set from every pattern's selected
physical starts. -/
noncomputable def patternStartsToMixedSelection
    {m : ℕ} {B : Finset (Pattern m)}
    (f : PatternMember B → Finset ℕ) : Finset (MixedMark B) := by
  classical
  exact Finset.univ.biUnion fun τ : PatternMember B =>
    (f τ).image fun i => (τ, i)

theorem mem_patternStartsToMixedSelection_iff
    {m : ℕ} {B : Finset (Pattern m)}
    (f : PatternMember B → Finset ℕ) (τ : PatternMember B) (i : ℕ) :
    (τ, i) ∈ patternStartsToMixedSelection f ↔ i ∈ f τ := by
  classical
  constructor
  · intro hmark
    rcases Finset.mem_biUnion.mp hmark with ⟨υ, -, hυ⟩
    rcases Finset.mem_image.mp hυ with ⟨j, hj, hpair⟩
    have hpattern : υ = τ := congrArg Prod.fst hpair
    have hstart : j = i := congrArg Prod.snd hpair
    simpa [hpattern, hstart] using hj
  · intro hi
    apply Finset.mem_biUnion.mpr
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem patternStartsToMixedSelection_patternStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (f : PatternMember B → Finset ℕ) (τ : PatternMember B) :
    mixedSelectionPatternStarts (patternStartsToMixedSelection f) τ = f τ := by
  ext i
  rw [mem_mixedSelectionPatternStarts_iff,
    mem_patternStartsToMixedSelection_iff]

theorem patternStartsToMixedSelection_mixedSelectionPatternStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) :
    patternStartsToMixedSelection (mixedSelectionPatternStarts M) = M := by
  ext z
  rw [mem_patternStartsToMixedSelection_iff,
    mem_mixedSelectionPatternStarts_iff]

/-- Independent fixed-cardinality choices of physical occurrence starts for
every actual family member. -/
noncomputable def mixedPatternSelectionFamilies
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) :
    Finset (PatternMember B → Finset ℕ) := by
  classical
  exact Fintype.piFinset fun τ : PatternMember B =>
    (occurrenceStarts τ.1 w).powersetCard (r τ)

theorem mem_mixedPatternSelectionFamilies_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) (f : PatternMember B → Finset ℕ) :
    f ∈ mixedPatternSelectionFamilies B w r ↔
      ∀ τ : PatternMember B,
        f τ ⊆ occurrenceStarts τ.1 w ∧ (f τ).card = r τ := by
  classical
  simp [mixedPatternSelectionFamilies, Finset.mem_powersetCard]

theorem mixedSelectionPatternStarts_mem_mixedPatternSelectionFamilies
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) {M : Finset (MixedMark B)}
    (hM : M ∈ mixedMarkedSelectionsWithCounts B w r) :
    mixedSelectionPatternStarts M ∈ mixedPatternSelectionFamilies B w r := by
  rw [mem_mixedPatternSelectionFamilies_iff]
  intro τ
  have hdata := (mem_mixedMarkedSelectionsWithCounts_iff B w r M).mp hM
  constructor
  · exact mixedSelectionPatternStarts_subset_occurrenceStarts B w hdata.1 τ
  · rw [card_mixedSelectionPatternStarts]
    exact congrFun hdata.2 τ

theorem patternStartsToMixedSelection_mem_mixedMarkedSelectionsWithCounts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) {f : PatternMember B → Finset ℕ}
    (hf : f ∈ mixedPatternSelectionFamilies B w r) :
    patternStartsToMixedSelection f ∈
      mixedMarkedSelectionsWithCounts B w r := by
  rw [mem_mixedMarkedSelectionsWithCounts_iff]
  have hfamily :=
    (mem_mixedPatternSelectionFamilies_iff B w r f).mp hf
  constructor
  · intro z hz
    have hzStart : z.2 ∈ f z.1 :=
      (mem_patternStartsToMixedSelection_iff f z.1 z.2).mp hz
    have hzOcc : z.2 ∈ occurrenceStarts z.1.1 w :=
      (hfamily z.1).1 hzStart
    exact (mem_mixedOccurrenceMarks_iff B w z).mpr
      ((mem_occurrenceStarts_iff z.1.1 w).mp hzOcc)
  · funext τ
    calc
      mixedMarkCounts (patternStartsToMixedSelection f) τ =
          (mixedSelectionPatternStarts
            (patternStartsToMixedSelection f) τ).card :=
        (card_mixedSelectionPatternStarts _ _).symm
      _ = (f τ).card := by
        rw [patternStartsToMixedSelection_patternStarts]
      _ = r τ := (hfamily τ).2

/-- The literal mixed marked selections of one word are in exact bijection with
the independent pattern-indexed start choices. -/
theorem card_mixedMarkedSelectionsWithCounts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (r : PatternMember B → ℕ) :
    (mixedMarkedSelectionsWithCounts B w r).card =
      ∏ τ : PatternMember B,
        Nat.choose (occurrenceCount τ.1 w) (r τ) := by
  classical
  calc
    (mixedMarkedSelectionsWithCounts B w r).card =
        (mixedPatternSelectionFamilies B w r).card := by
      apply Finset.card_bij'
          (fun M _ => mixedSelectionPatternStarts M)
          (fun f _ => patternStartsToMixedSelection f)
      · intro M hM
        exact mixedSelectionPatternStarts_mem_mixedPatternSelectionFamilies
          B w r hM
      · intro f hf
        exact patternStartsToMixedSelection_mem_mixedMarkedSelectionsWithCounts
          B w r hf
      · intro M hM
        exact patternStartsToMixedSelection_mixedSelectionPatternStarts M
      · intro f hf
        funext τ
        exact patternStartsToMixedSelection_patternStarts f τ
    _ = ∏ τ : PatternMember B,
        Nat.choose (occurrenceCount τ.1 w) (r τ) := by
      unfold mixedPatternSelectionFamilies
      rw [Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro τ hτ
      rw [Finset.card_powersetCard]
      rfl

/-- A fixed-length mixed marked coefficient retains the complete host word and
every pattern-labelled selected physical start. -/
abbrev MixedMarkedSelectionPair
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ) :=
  Word n d × Finset (MixedMark B)

/-- Literal finite carrier for fixed host length, exact content, and the exact
complete pattern-indexed mark-count vector. -/
noncomputable def mixedMarkedCoefficientSelections
    {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (MixedMarkedSelectionPair B n d) := by
  classical
  exact (wordsWithContent n d k).biUnion fun w =>
    (mixedMarkedSelectionsWithCounts B w r).image fun M => (w, M)

theorem mem_mixedMarkedCoefficientSelections_iff
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : MixedMarkedSelectionPair B n d) :
    q ∈ mixedMarkedCoefficientSelections B n d k r ↔
      (∀ j, content q.1 j = k j) ∧
      q.2 ⊆ mixedOccurrenceMarks B q.1 ∧ mixedMarkCounts q.2 = r := by
  classical
  constructor
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨w, hw, hpair⟩
    rcases Finset.mem_image.mp hpair with ⟨M, hM, hqM⟩
    have hwq : w = q.1 := congrArg Prod.fst hqM
    have hMq : M = q.2 := congrArg Prod.snd hqM
    have hcontent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp hw).2
    have hmarked :=
      (mem_mixedMarkedSelectionsWithCounts_iff B w r M).mp hM
    exact ⟨by simpa [hwq] using hcontent,
      by simpa [hwq, hMq] using hmarked.1,
      by simpa [hMq] using hmarked.2⟩
  · rintro ⟨hcontent, hsubset, hcounts⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontent⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨q.2, ?_, rfl⟩
    exact (mem_mixedMarkedSelectionsWithCounts_iff B q.1 r q.2).mpr
      ⟨hsubset, hcounts⟩

/-- The fixed-content literal carrier has exactly the manuscript's finite
multivariate marked coefficient cardinality. -/
theorem card_mixedMarkedCoefficientSelections
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (mixedMarkedCoefficientSelections B n d k r).card =
      jointMarkedCoefficient B n d k r := by
  classical
  let fiber : Word n d → Finset (MixedMarkedSelectionPair B n d) := fun w =>
    (mixedMarkedSelectionsWithCounts B w r).image fun M => (w, M)
  have hdisjoint :
      ((wordsWithContent n d k : Finset (Word n d)) : Set (Word n d)).PairwiseDisjoint
        fiber := by
    intro u hu v hv huv
    change Disjoint (fiber u) (fiber v)
    rw [Finset.disjoint_left]
    intro q hqu hqv
    rcases Finset.mem_image.mp hqu with ⟨M, hM, hqM⟩
    rcases Finset.mem_image.mp hqv with ⟨L, hL, hqL⟩
    apply huv
    calc
      u = q.1 := congrArg Prod.fst hqM
      _ = v := (congrArg Prod.fst hqL).symm
  change ((wordsWithContent n d k).biUnion fiber).card = _
  rw [Finset.card_biUnion hdisjoint]
  unfold jointMarkedCoefficient
  apply Finset.sum_congr rfl
  intro w hw
  calc
    (fiber w).card = (mixedMarkedSelectionsWithCounts B w r).card :=
      Finset.card_image_of_injective _ (fun M L h => congrArg Prod.snd h)
    _ = ∏ τ : PatternMember B,
        Nat.choose (occurrenceCount τ.1 w) (r τ) :=
      card_mixedMarkedSelectionsWithCounts B w r

end

section

/-! ### Connected components of the selected windows -/

/-- Restrict a literal mixed mark set to one physical start set. -/
noncomputable def mixedMarksOverStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (C : Finset ℕ) : Finset (MixedMark B) := by
  classical
  exact M.filter fun z => z.2 ∈ C

theorem mem_mixedMarksOverStarts_iff
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (C : Finset ℕ) (z : MixedMark B) :
    z ∈ mixedMarksOverStarts M C ↔ z ∈ M ∧ z.2 ∈ C := by
  classical
  exact Finset.mem_filter

theorem selectedComponent_subset {m : ℕ} {S C : Finset ℕ}
    (hC : C ∈ selectedComponents m S) : C ⊆ S := by
  rcases mem_selectedComponents_iff.mp hC with ⟨i, hi, rfl⟩
  intro j hj
  exact (mem_startComponent_iff.mp hj).1

theorem mixedSelectedStarts_mixedMarksOverStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (C : Finset ℕ) :
    mixedSelectedStarts (mixedMarksOverStarts M C) =
      mixedSelectedStarts M ∩ C := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨z, hz, hzi⟩
    have hdata := (mem_mixedMarksOverStarts_iff M C z).mp hz
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_image.mpr ⟨z, hdata.1, hzi⟩, hzi ▸ hdata.2⟩
  · intro hi
    rcases Finset.mem_inter.mp hi with ⟨hiM, hiC⟩
    rcases Finset.mem_image.mp hiM with ⟨z, hzM, hzi⟩
    apply Finset.mem_image.mpr
    refine ⟨z, (mem_mixedMarksOverStarts_iff M C z).mpr ?_, hzi⟩
    exact ⟨hzM, hzi ▸ hiC⟩

theorem mixedSelectedStarts_mixedMarksOverComponent
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    mixedSelectedStarts (mixedMarksOverStarts M C) = C := by
  rw [mixedSelectedStarts_mixedMarksOverStarts]
  exact Finset.inter_eq_right.mpr (selectedComponent_subset hC)

theorem mixedComponentMarks_union_eq
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) :
    (selectedComponents m (mixedSelectedStarts M)).biUnion
        (mixedMarksOverStarts M) = M := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨C, hC, hzC⟩
    exact (mem_mixedMarksOverStarts_iff M C z).mp hzC |>.1
  · intro hz
    have hzStart : z.2 ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨z, hz, rfl⟩
    rcases selectedComponents_cover (m := m) hzStart with
      ⟨C, hC, hzC⟩
    exact Finset.mem_biUnion.mpr
      ⟨C, hC, (mem_mixedMarksOverStarts_iff M C z).mpr ⟨hz, hzC⟩⟩

theorem mixedMarksOverStarts_disjoint_of_components_ne
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C D : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M))
    (hD : D ∈ selectedComponents m (mixedSelectedStarts M))
    (hne : C ≠ D) :
    Disjoint (mixedMarksOverStarts M C) (mixedMarksOverStarts M D) := by
  classical
  rw [Finset.disjoint_left]
  intro z hzC hzD
  have hstartC := (mem_mixedMarksOverStarts_iff M C z).mp hzC |>.2
  have hstartD := (mem_mixedMarksOverStarts_iff M D z).mp hzD |>.2
  exact distinct_components_no_common hC hD hne z.2 hstartC hstartD

/-- The complete pattern-indexed mark-count vector is the componentwise sum.
No pattern coordinate is merged with another coordinate. -/
theorem mixedMarkCounts_eq_sum_components
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (τ : PatternMember B) :
    mixedMarkCounts M τ =
      ∑ C ∈ selectedComponents m (mixedSelectedStarts M),
        mixedMarkCounts (mixedMarksOverStarts M C) τ := by
  classical
  let comps := selectedComponents m (mixedSelectedStarts M)
  let fiber : Finset ℕ → Finset (MixedMark B) := fun C =>
    (mixedMarksOverStarts M C).filter fun z => z.1 = τ
  have hdisjoint :
      ((comps : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
        fiber := by
    intro C hC D hD hne
    change Disjoint (fiber C) (fiber D)
    rw [Finset.disjoint_left]
    intro z hzC hzD
    have hzC' : z ∈ mixedMarksOverStarts M C :=
      (Finset.mem_filter.mp hzC).1
    have hzD' : z ∈ mixedMarksOverStarts M D :=
      (Finset.mem_filter.mp hzD).1
    exact (Finset.disjoint_left.mp
      (mixedMarksOverStarts_disjoint_of_components_ne M hC hD hne))
        hzC' hzD'
  have hunion : comps.biUnion fiber = M.filter fun z => z.1 = τ := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨C, hC, hzC⟩
      have hdata := Finset.mem_filter.mp hzC
      exact Finset.mem_filter.mpr
        ⟨(mem_mixedMarksOverStarts_iff M C z).mp hdata.1 |>.1,
          hdata.2⟩
    · intro hz
      have hdata := Finset.mem_filter.mp hz
      have hzStart : z.2 ∈ mixedSelectedStarts M :=
        Finset.mem_image.mpr ⟨z, hdata.1, rfl⟩
      rcases selectedComponents_cover (m := m) hzStart with
        ⟨C, hC, hzC⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨C, hC, Finset.mem_filter.mpr ?_⟩
      exact ⟨(mem_mixedMarksOverStarts_iff M C z).mpr
        ⟨hdata.1, hzC⟩, hdata.2⟩
  calc
    mixedMarkCounts M τ = (M.filter fun z => z.1 = τ).card := rfl
    _ = (comps.biUnion fiber).card := congrArg Finset.card hunion.symm
    _ = ∑ C ∈ comps, (fiber C).card := Finset.card_biUnion hdisjoint
    _ = ∑ C ∈ selectedComponents m (mixedSelectedStarts M),
        mixedMarkCounts (mixedMarksOverStarts M C) τ := by
      rfl

/-- Translate every pattern-labelled mark of one component by the component's
actual first physical start. -/
noncomputable def localMixedComponentMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (C : Finset ℕ) (hne : C.Nonempty) :
    Finset (MixedMark B) := by
  classical
  exact (mixedMarksOverStarts M C).image fun z =>
    (z.1, z.2 - C.min' hne)

theorem mixedSelectedStarts_localMixedComponentMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    mixedSelectedStarts
        (localMixedComponentMarks M C (selectedComponent_nonempty hC)) =
      localComponentStarts C (selectedComponent_nonempty hC) := by
  classical
  let hne := selectedComponent_nonempty hC
  ext u
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, hzu⟩
    rcases Finset.mem_image.mp hz with ⟨x, hx, hxz⟩
    have hxC : x.2 ∈ C :=
      (mem_mixedMarksOverStarts_iff M C x).mp hx |>.2
    apply (mem_localComponentStarts_iff hne u).mpr
    refine ⟨x.2, hxC, ?_⟩
    calc
      u = z.2 := hzu.symm
      _ = x.2 - C.min' hne := (congrArg Prod.snd hxz).symm
  · intro hu
    rcases (mem_localComponentStarts_iff hne u).mp hu with
      ⟨i, hiC, hui⟩
    have hiStart : i ∈ mixedSelectedStarts M :=
      selectedComponent_subset hC hiC
    rcases Finset.mem_image.mp hiStart with ⟨x, hxM, hxi⟩
    apply Finset.mem_image.mpr
    refine ⟨(x.1, u), ?_, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨x, (mem_mixedMarksOverStarts_iff M C x).mpr ?_, ?_⟩
    · exact ⟨hxM, hxi ▸ hiC⟩
    · apply Prod.ext
      · rfl
      · calc
          x.2 - C.min' hne = i - C.min' hne := congrArg (fun q => q - C.min' hne) hxi
          _ = u := hui.symm

theorem mixedMarkCounts_localMixedComponentMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M))
    (τ : PatternMember B) :
    mixedMarkCounts
        (localMixedComponentMarks M C (selectedComponent_nonempty hC)) τ =
      mixedMarkCounts (mixedMarksOverStarts M C) τ := by
  classical
  let hne := selectedComponent_nonempty hC
  let shift : MixedMark B → MixedMark B := fun z =>
    (z.1, z.2 - C.min' hne)
  have hfilter :
      (localMixedComponentMarks M C hne).filter (fun z => z.1 = τ) =
        ((mixedMarksOverStarts M C).filter fun z => z.1 = τ).image shift := by
    ext z
    constructor
    · intro hz
      have hdata := Finset.mem_filter.mp hz
      rcases Finset.mem_image.mp hdata.1 with ⟨x, hx, hxz⟩
      apply Finset.mem_image.mpr
      refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, hxz⟩
      exact (congrArg Prod.fst hxz).trans hdata.2
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, hxz⟩
      have hdata := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨x, hdata.1, hxz⟩
      · exact (congrArg Prod.fst hxz).symm.trans hdata.2
  unfold mixedMarkCounts
  rw [hfilter]
  apply (Finset.card_image_iff).mpr
  intro x hx y hy hxy
  have hxOver := (Finset.mem_filter.mp hx).1
  have hyOver := (Finset.mem_filter.mp hy).1
  have hxC := (mem_mixedMarksOverStarts_iff M C x).mp hxOver |>.2
  have hyC := (mem_mixedMarksOverStarts_iff M C y).mp hyOver |>.2
  have hloX : C.min' hne ≤ x.2 := C.min'_le x.2 hxC
  have hloY : C.min' hne ≤ y.2 := C.min'_le y.2 hyC
  apply Prod.ext
  · have hpattern := congrArg Prod.fst hxy
    simpa [shift] using hpattern
  · have hstart := congrArg Prod.snd hxy
    dsimp [shift] at hstart
    omega

theorem localMixedComponentMarks_clusterStarts
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    ClusterStarts m
      (componentLength m C (selectedComponent_nonempty hC))
      (mixedSelectedStarts
        (localMixedComponentMarks M C (selectedComponent_nonempty hC))) := by
  rw [mixedSelectedStarts_localMixedComponentMarks M hC]
  exact component_local_clusterStarts hC

/-- The final selected window of a mixed component lies inside the literal
host.  The proof uses the actual pattern-labelled mark at that final start. -/
theorem mixedComponent_bound
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    C.max' (selectedComponent_nonempty hC) + m ≤ n := by
  let hne := selectedComponent_nonempty hC
  have hmaxC : C.max' hne ∈ C := C.max'_mem hne
  have hmaxStart : C.max' hne ∈ mixedSelectedStarts M :=
    selectedComponent_subset hC hmaxC
  rcases Finset.mem_image.mp hmaxStart with ⟨z, hzM, hzStart⟩
  have hzOcc : OccurrenceAt z.1.1 w z.2 :=
    (mem_mixedOccurrenceMarks_iff B w z).mp (hM hzM)
  simpa [hzStart] using hzOcc.1

/-- Every translated pattern-labelled component mark remains an occurrence in
the literal component slice.  Unselected and boundary-crossing occurrences are
not constrained. -/
theorem localMixedComponentMarks_occurs
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    ∀ z ∈ localMixedComponentMarks M C (selectedComponent_nonempty hC),
      OccurrenceAt z.1.1
        (componentSlice m C (selectedComponent_nonempty hC)
          (mixedComponent_bound B w hM hC) w) z.2 := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  have hdata := (mem_mixedMarksOverStarts_iff M C x).mp hx
  have hxOcc : OccurrenceAt x.1.1 w x.2 :=
    (mem_mixedOccurrenceMarks_iff B w x).mp (hM hdata.1)
  exact (componentSlice_occurrenceAt_iff x.1.1 hC
    (mixedComponent_bound B w hM hC) w x.2 hdata.2).mpr hxOcc

end

section

/-! ### Local factors -/

/-- A literal host word with a selected subset of actual mixed occurrences. -/
structure MixedMarkedWord {m : ℕ} (B : Finset (Pattern m)) (n d : ℕ) where
  word : Word n d
  marks : Finset (MixedMark B)
  marks_occur : marks ⊆ mixedOccurrenceMarks B word

/-- The two factor kinds in the mixed marked decomposition. -/
inductive MixedLocalFactor {m : ℕ} (B : Finset (Pattern m)) (d : ℕ) where
  | singleton (letter : Fin d)
  | cluster (N : ℕ) (marks : Finset (MixedMark B))
      (hstarts : ClusterStarts m N (mixedSelectedStarts marks))
      (word : Word N d)
      (selected_occurs : ∀ z ∈ marks, OccurrenceAt z.1.1 word z.2)

def MixedLocalFactor.length
    {m d : ℕ} {B : Finset (Pattern m)} : MixedLocalFactor B d → ℕ
  | .singleton _ => 1
  | .cluster N _ _ _ _ => N

def MixedLocalFactor.word
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) : Word F.length d :=
  match F with
  | .singleton letter => fun _ => letter
  | .cluster _ _ _ word _ => word

def MixedLocalFactor.marks
    {m d : ℕ} {B : Finset (Pattern m)} :
    MixedLocalFactor B d → Finset (MixedMark B)
  | .singleton _ => ∅
  | .cluster _ marks _ _ _ => marks

def MixedLocalFactor.packedWord
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) : PackedWord d := ⟨F.length, F.word⟩

theorem MixedLocalFactor.selected_occurs
    {m d : ℕ} {B : Finset (Pattern m)} (F : MixedLocalFactor B d) :
    ∀ z ∈ F.marks, OccurrenceAt z.1.1 F.word z.2 := by
  cases F with
  | singleton letter => simp [MixedLocalFactor.marks]
  | cluster N marks hstarts word hocc => exact hocc

theorem MixedLocalFactor.marks_subset_mixedOccurrenceMarks
    {m d : ℕ} {B : Finset (Pattern m)} (F : MixedLocalFactor B d) :
    F.marks ⊆ mixedOccurrenceMarks B F.word := by
  intro z hz
  exact (mem_mixedOccurrenceMarks_iff B F.word z).mpr
    (F.selected_occurs z hz)

/-- The actual local factor associated with one canonical physical component. -/
noncomputable def mixedLocalFactorOfComponent
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)}) :
    MixedLocalFactor B d :=
  .cluster
    (componentLength m C.val (selectedComponent_nonempty C.property))
    (localMixedComponentMarks M C.val
      (selectedComponent_nonempty C.property))
    (localMixedComponentMarks_clusterStarts M C.property)
    (componentSlice m C.val (selectedComponent_nonempty C.property)
      (mixedComponent_bound B w hM C.property) w)
    (localMixedComponentMarks_occurs B w hM C.property)

@[simp] theorem mixedLocalFactorOfComponent_length
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)}) :
    (mixedLocalFactorOfComponent B w hM C).length =
      componentLength m C.val (selectedComponent_nonempty C.property) := rfl

@[simp] theorem mixedLocalFactorOfComponent_marks
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)}) :
    (mixedLocalFactorOfComponent B w hM C).marks =
      localMixedComponentMarks M C.val
        (selectedComponent_nonempty C.property) := rfl

@[simp] theorem mixedLocalFactorOfComponent_word
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)}) :
    (mixedLocalFactorOfComponent B w hM C).word =
      componentSlice m C.val (selectedComponent_nonempty C.property)
        (mixedComponent_bound B w hM C.property) w := rfl

theorem mixedLocalFactorOfComponent_markCounts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)})
    (τ : PatternMember B) :
    mixedMarkCounts (mixedLocalFactorOfComponent B w hM C).marks τ =
      mixedMarkCounts (mixedMarksOverStarts M C.val) τ := by
  rw [mixedLocalFactorOfComponent_marks]
  exact mixedMarkCounts_localMixedComponentMarks M C.property τ

theorem mixedLocalFactorOfComponent_clusterStarts
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    {M : Finset (MixedMark B)}
    (hM : M ⊆ mixedOccurrenceMarks B w)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts M)}) :
    ClusterStarts m (mixedLocalFactorOfComponent B w hM C).length
      (mixedSelectedStarts (mixedLocalFactorOfComponent B w hM C).marks) := by
  exact localMixedComponentMarks_clusterStarts M C.property

end

section

/-! ### Ordering the factors -/

inductive MixedMarkedFactor
    {m n d : ℕ} {B : Finset (Pattern m)} (W : MixedMarkedWord B n d) where
  | singleton (p : Fin n)
      (hp : p ∈ uncoveredPositions n m (mixedSelectedStarts W.marks))
  | component
      (C : {C : Finset ℕ //
        C ∈ selectedComponents m (mixedSelectedStarts W.marks)})
  deriving DecidableEq

def MixedMarkedFactor.geometry
    {m n d : ℕ} {B : Finset (Pattern m)} {W : MixedMarkedWord B n d} :
    MixedMarkedFactor W → GeometryPiece
  | .singleton p _ => singletonGeometryPiece p
  | .component C => componentGeometryPiece m C

theorem exists_mixedMarkedFactor_geometry
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks)) :
    ∃ F : MixedMarkedFactor W, F.geometry = P := by
  rcases (mem_geometryPieces_iff P).mp (orderedGeometryPieces_mem hP) with
    ⟨p, hp, hpiece⟩ | ⟨C, hpiece⟩
  · exact ⟨.singleton p hp, by simpa [MixedMarkedFactor.geometry] using hpiece.symm⟩
  · exact ⟨.component C, by simpa [MixedMarkedFactor.geometry] using hpiece.symm⟩

noncomputable def mixedMarkedFactorOfGeometry
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks)) :
    MixedMarkedFactor W :=
  Classical.choose (exists_mixedMarkedFactor_geometry W P hP)

theorem mixedMarkedFactorOfGeometry_geometry
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks)) :
    (mixedMarkedFactorOfGeometry W P hP).geometry = P := by
  exact Classical.choose_spec (exists_mixedMarkedFactor_geometry W P hP)

noncomputable def orderedMixedMarkedFactors
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) : List (MixedMarkedFactor W) :=
  (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach.map
    fun P => mixedMarkedFactorOfGeometry W P.1 P.2

theorem orderedMixedMarkedFactors_geometry_map
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) :
    (orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry =
      orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
  classical
  unfold orderedMixedMarkedFactors
  rw [List.map_map]
  calc
    List.map
        (MixedMarkedFactor.geometry ∘ fun P =>
          mixedMarkedFactorOfGeometry W P.1 P.2)
        (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach =
      List.map
        (fun P : {P // P ∈
          orderedGeometryPieces n m (mixedSelectedStarts W.marks)} => P.1)
        (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach := by
          apply List.map_congr_left
          intro P hP
          exact mixedMarkedFactorOfGeometry_geometry W P.1 P.2
    _ = orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
      simp

/-- Decode a mixed marked factor without dropping any pattern label. -/
noncomputable def mixedLocalFactorOfMarkedFactor
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) : MixedMarkedFactor W → MixedLocalFactor B d
  | .singleton p _ => .singleton (W.word p)
  | .component C => mixedLocalFactorOfComponent B W.word W.marks_occur C

noncomputable def orderedMixedLocalFactors
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) : List (MixedLocalFactor B d) :=
  (orderedMixedMarkedFactors W).map (mixedLocalFactorOfMarkedFactor W)

@[simp] theorem mixedLocalFactorOfMarkedFactor_singleton_marks
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (p : Fin n)
    (hp : p ∈ uncoveredPositions n m (mixedSelectedStarts W.marks)) :
    (mixedLocalFactorOfMarkedFactor W (.singleton p hp)).marks = ∅ := rfl

@[simp] theorem mixedLocalFactorOfMarkedFactor_component_marks
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts W.marks)}) :
    (mixedLocalFactorOfMarkedFactor W (.component C)).marks =
      localMixedComponentMarks W.marks C.val
        (selectedComponent_nonempty C.property) := rfl

theorem mixedLocalFactorOfMarkedFactor_component_markCounts
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d)
    (C : {C : Finset ℕ //
      C ∈ selectedComponents m (mixedSelectedStarts W.marks)})
    (τ : PatternMember B) :
    mixedMarkCounts
        (mixedLocalFactorOfMarkedFactor W (.component C)).marks τ =
      mixedMarkCounts (mixedMarksOverStarts W.marks C.val) τ := by
  exact mixedLocalFactorOfComponent_markCounts
    B W.word W.marks_occur C τ

end

section

/-! ### Physical intervals occupied by factors -/

theorem mixedSelectedStarts_bound
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) {i : ℕ}
    (hi : i ∈ mixedSelectedStarts W.marks) :
    i + m ≤ n := by
  rcases Finset.mem_image.mp hi with ⟨z, hz, hzi⟩
  have hocc : OccurrenceAt z.1.1 W.word z.2 :=
    (mem_mixedOccurrenceMarks_iff B W.word z).mp (W.marks_occur hz)
  simpa [hzi] using hocc.1

theorem mixed_geometryPiece_valid
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks)) :
    P.start < P.stop ∧ P.stop ≤ n := by
  rcases (mem_geometryPieces_iff P).mp hP with
    ⟨p, hp, rfl⟩ | ⟨C, rfl⟩
  · dsimp [singletonGeometryPiece]
    omega
  · dsimp [componentGeometryPiece]
    have hlohi : C.val.min' (selectedComponent_nonempty C.property) ≤
        C.val.max' (selectedComponent_nonempty C.property) :=
      C.val.min'_le _ (C.val.max'_mem _)
    have hbound := mixedComponent_bound B W.word W.marks_occur C.property
    omega

theorem mixed_geometryPieces_start_injective
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hQ : Q ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hstart : P.start = Q.start) : P = Q := by
  have hvalidP := mixed_geometryPiece_valid W hm P hP
  have hvalidQ := mixed_geometryPiece_valid W hm Q hQ
  exact geometryPieces_unique_at hP hQ
    ⟨le_refl _, hvalidP.1⟩ ⟨by omega, by omega⟩

theorem mixed_geometryPieces_ordered_nonoverlap
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hQ : Q ∈ geometryPieces n m (mixedSelectedStarts W.marks))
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
      have hnot : ¬ SelectedCover m (mixedSelectedStarts W.marks) a.val :=
        mem_uncoveredPositions_iff.mp ha
      have hneMin : a.val ≠
          D.val.min' (selectedComponent_nonempty D.property) := by
        intro heq
        exact hnot (heq ▸ selectedCover_iff_componentCover.mpr
          ⟨D.val, D.property, hminD⟩)
      dsimp [singletonGeometryPiece, componentGeometryPiece] at horder ⊢
      omega
  · rcases (mem_geometryPieces_iff Q).mp hQ with
      ⟨b, hb, rfl⟩ | ⟨D, rfl⟩
    · have hnot : ¬ SelectedCover m (mixedSelectedStarts W.marks) b.val :=
        mem_uncoveredPositions_iff.mp hb
      have hnotC : ¬ SelectedCover m C.val b.val := by
        intro hbC
        exact hnot (selectedCover_iff_componentCover.mpr
          ⟨C.val, C.property, hbC⟩)
      have hminC : C.val.min' (selectedComponent_nonempty C.property) ≤ b.val :=
        horder
      have hbFar : C.val.max' (selectedComponent_nonempty C.property) + m ≤
          b.val := by
        by_contra hfar
        exact hnotC ((selectedComponent_cover_iff_interval C.property).mpr
          ⟨hminC, by omega⟩)
      dsimp [componentGeometryPiece, singletonGeometryPiece]
      exact hbFar
    · have hCD : C.val ≠ D.val := by
        intro hcd
        have : C = D := Subtype.ext hcd
        exact hne (by simp [this])
      have hCDorder :
          C.val.min' (selectedComponent_nonempty C.property) ≤
            D.val.min' (selectedComponent_nonempty D.property) := horder
      dsimp [componentGeometryPiece]
      exact ordered_components_separated hm C.property D.property
        hCD hCDorder

theorem mixed_orderedGeometryPieces_complete
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P : GeometryPiece}
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks)) :
    P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
  classical
  have hk : P.start ∈ pieceStarts n m (mixedSelectedStarts W.marks) :=
    Finset.mem_image.mpr ⟨P, hP, rfl⟩
  have hkList : P.start ∈ orderedPieceStarts n m (mixedSelectedStarts W.marks) :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr hk
  let k : {u // u ∈ orderedPieceStarts n m (mixedSelectedStarts W.marks)} :=
    ⟨P.start, hkList⟩
  have hkAttach : k ∈
      (orderedPieceStarts n m (mixedSelectedStarts W.marks)).attach := by
    simp [k]
  have hchosen : pieceAtStart n m (mixedSelectedStarts W.marks) P.start hk = P := by
    apply mixed_geometryPieces_start_injective W hm
      (pieceAtStart_mem n m (mixedSelectedStarts W.marks) P.start hk) hP
    exact pieceAtStart_start n m (mixedSelectedStarts W.marks) P.start hk
  simp only [orderedGeometryPieces, List.mem_map]
  exact ⟨k, hkAttach, hchosen⟩

theorem mixed_orderedGeometryPieces_iff
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) (P : GeometryPiece) :
    P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks) ↔
      P ∈ geometryPieces n m (mixedSelectedStarts W.marks) :=
  ⟨orderedGeometryPieces_mem, mixed_orderedGeometryPieces_complete W hm⟩

theorem mixed_orderedGeometryPieces_selectedStarts_union
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).toFinset.biUnion
        GeometryPiece.selectedStarts = mixedSelectedStarts W.marks := by
  classical
  ext i
  have hgeom := geometryPieces_selectedStarts_union n m
    (mixedSelectedStarts W.marks)
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨P, hP, hiP⟩
    have hP' : P ∈ geometryPieces n m (mixedSelectedStarts W.marks) :=
      (mixed_orderedGeometryPieces_iff W hm P).mp (List.mem_toFinset.mp hP)
    exact hgeom ▸ Finset.mem_biUnion.mpr ⟨P, hP', hiP⟩
  · intro hi
    have hi' : i ∈
        (geometryPieces n m (mixedSelectedStarts W.marks)).biUnion
          GeometryPiece.selectedStarts := hgeom.symm ▸ hi
    rcases Finset.mem_biUnion.mp hi' with ⟨P, hP, hiP⟩
    exact Finset.mem_biUnion.mpr
      ⟨P, List.mem_toFinset.mpr
        ((mixed_orderedGeometryPieces_iff W hm P).mpr hP), hiP⟩

theorem mixed_orderedGeometryPieces_start_map
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) :
    (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).map
        GeometryPiece.start =
      orderedPieceStarts n m (mixedSelectedStarts W.marks) := by
  classical
  unfold orderedGeometryPieces
  dsimp
  rw [List.map_map]
  calc
    List.map (GeometryPiece.start ∘ fun k =>
        pieceAtStart n m (mixedSelectedStarts W.marks) k.val
          ((Finset.mem_sort (r := (· ≤ ·))).mp k.property))
        (orderedPieceStarts n m (mixedSelectedStarts W.marks)).attach =
      List.map (fun k :
          {x // x ∈ orderedPieceStarts n m (mixedSelectedStarts W.marks)} =>
            k.val)
        (orderedPieceStarts n m (mixedSelectedStarts W.marks)).attach := by
          apply List.map_congr_left
          intro k hk
          exact pieceAtStart_start n m (mixedSelectedStarts W.marks) k.val
            ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)
    _ = orderedPieceStarts n m (mixedSelectedStarts W.marks) := by
      exact List.attach_map_subtype_val _

theorem mixed_orderedGeometryPieces_nodup
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) :
    (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).Nodup := by
  classical
  unfold orderedGeometryPieces
  dsimp
  apply List.Nodup.map_on
  · intro k hk l hl heq
    have hkstart := pieceAtStart_start n m (mixedSelectedStarts W.marks) k.val
      ((Finset.mem_sort (r := (· ≤ ·))).mp k.property)
    have hlstart := pieceAtStart_start n m (mixedSelectedStarts W.marks) l.val
      ((Finset.mem_sort (r := (· ≤ ·))).mp l.property)
    have hval : k.val = l.val := by
      rw [← hkstart, ← hlstart]
      exact congrArg GeometryPiece.start heq
    exact Subtype.ext hval
  · exact List.Nodup.attach (Finset.sort_nodup
      (pieceStarts n m (mixedSelectedStarts W.marks)) (· ≤ ·))

end

section

/-! ### Recovering the word on each interval -/

noncomputable def mixedPiecePackedWord
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks)) :
    PackedWord d :=
  let hv := mixed_geometryPiece_valid W hm P (orderedGeometryPieces_mem hP)
  ⟨P.stop - P.start, geometryPieceSlice W.word P hv.1 hv.2⟩

noncomputable def orderedMixedPiecePackedWords
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) : List (PackedWord d) :=
  (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach.map
    fun P => mixedPiecePackedWord W hm P.1 P.2

noncomputable def orderedMixedPieceWordFold
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) : PackedWord d :=
  packedFold (orderedMixedPiecePackedWords W hm)

theorem mixedPiecePackedWord_length
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks)) :
    (mixedPiecePackedWord W hm P hP).1 = P.stop - P.start := by
  simp [mixedPiecePackedWord]

theorem mixedPiecePackedWord_congr
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks))
    (hQ : Q ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks))
    (hPQ : P = Q) :
    mixedPiecePackedWord W hm P hP = mixedPiecePackedWord W hm Q hQ := by
  subst Q
  rfl

theorem mixedPiecePackedWord_letter
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (P : GeometryPiece)
    (hP : P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks))
    (q : Fin (mixedPiecePackedWord W hm P hP).1) :
    (mixedPiecePackedWord W hm P hP).2 q =
      W.word ⟨P.start + q.val, by
        have hv := mixed_geometryPiece_valid W hm P
          (orderedGeometryPieces_mem hP)
        have hq := q.isLt
        change q.val < P.stop - P.start at hq
        omega⟩ := by
  have hv := mixed_geometryPiece_valid W hm P
    (orderedGeometryPieces_mem hP)
  simp only [mixedPiecePackedWord] at q ⊢
  exact geometryPieceSlice_letter W.word P hv.1 hv.2 q

theorem mixedMarkedFactor_geometry_mem_ordered
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (F : MixedMarkedFactor W) :
    F.geometry ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
  apply mixed_orderedGeometryPieces_complete W hm
  cases F with
  | singleton p hp =>
      exact (mem_geometryPieces_iff _).mpr (Or.inl ⟨p, hp, rfl⟩)
  | component C =>
      exact (mem_geometryPieces_iff _).mpr (Or.inr ⟨C, rfl⟩)

theorem mixedLocalFactorOfMarkedFactor_packedWord
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (F : MixedMarkedFactor W) :
    (mixedLocalFactorOfMarkedFactor W F).packedWord =
      mixedPiecePackedWord W hm F.geometry
        (mixedMarkedFactor_geometry_mem_ordered W hm F) := by
  cases F with
  | singleton p hp =>
      have hlen :
          (mixedLocalFactorOfMarkedFactor W (.singleton p hp)).packedWord.1 =
            (mixedPiecePackedWord W hm
              (MixedMarkedFactor.singleton p hp).geometry
              (mixedMarkedFactor_geometry_mem_ordered W hm
                (.singleton p hp))).1 := by
        simp [mixedLocalFactorOfMarkedFactor, MixedLocalFactor.packedWord,
          MixedLocalFactor.length, MixedMarkedFactor.geometry,
          singletonGeometryPiece, mixedPiecePackedWord]
      apply packedWord_ext _ _ hlen
      intro q
      simp only [mixedLocalFactorOfMarkedFactor,
        MixedLocalFactor.packedWord, MixedLocalFactor.word,
        MixedLocalFactor.length, MixedMarkedFactor.geometry,
        mixedPiecePackedWord] at q ⊢
      have hv := mixed_geometryPiece_valid W hm (singletonGeometryPiece p)
        (orderedGeometryPieces_mem
          (mixedMarkedFactor_geometry_mem_ordered W hm (.singleton p hp)))
      let qR : Fin ((singletonGeometryPiece p).stop -
          (singletonGeometryPiece p).start) :=
        ⟨q.val, by
          have hq := q.isLt
          dsimp [singletonGeometryPiece]
          omega⟩
      exact (singletonGeometryPieceSlice_eq W.word p hv.1 hv.2 qR).symm
  | component C =>
      have hminmax : C.val.min' (selectedComponent_nonempty C.property) ≤
          C.val.max' (selectedComponent_nonempty C.property) :=
        C.val.min'_le _ (C.val.max'_mem _)
      have hlen :
          (mixedLocalFactorOfMarkedFactor W (.component C)).packedWord.1 =
            (mixedPiecePackedWord W hm
              (MixedMarkedFactor.component C).geometry
              (mixedMarkedFactor_geometry_mem_ordered W hm
                (.component C))).1 := by
        simp only [mixedLocalFactorOfMarkedFactor,
          MixedLocalFactor.packedWord,
          mixedLocalFactorOfComponent_length, MixedMarkedFactor.geometry,
          componentGeometryPiece, componentLength, mixedPiecePackedWord]
        omega
      apply packedWord_ext _ _ hlen
      intro q
      simp only [mixedLocalFactorOfMarkedFactor,
        MixedLocalFactor.packedWord, MixedLocalFactor.word,
        mixedLocalFactorOfComponent_word, MixedLocalFactor.length,
        mixedLocalFactorOfComponent_length, MixedMarkedFactor.geometry,
        mixedPiecePackedWord] at q ⊢
      have hv := mixed_geometryPiece_valid W hm
        (componentGeometryPiece m C)
        (orderedGeometryPieces_mem
          (mixedMarkedFactor_geometry_mem_ordered W hm (.component C)))
      let qR : Fin ((componentGeometryPiece m C).stop -
          (componentGeometryPiece m C).start) :=
        ⟨q.val, by
          have hq := q.isLt
          simp only [componentLength] at hq
          simp only [componentGeometryPiece]
          omega⟩
      simpa [qR] using (componentGeometryPieceSlice_eq_componentSlice
        (C := C) (mixedComponent_bound B W.word W.marks_occur C.property)
        W.word hv.1 hv.2 qR).symm

theorem orderedMixedLocalFactors_packedWords
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (orderedMixedLocalFactors W).map MixedLocalFactor.packedWord =
      orderedMixedPiecePackedWords W hm := by
  unfold orderedMixedLocalFactors orderedMixedMarkedFactors
    orderedMixedPiecePackedWords
  simp only [List.map_map]
  apply List.map_congr_left
  intro P hP
  let F := mixedMarkedFactorOfGeometry W P.1 P.2
  have hgeom : F.geometry = P.1 :=
    mixedMarkedFactorOfGeometry_geometry W P.1 P.2
  have hfactor := mixedLocalFactorOfMarkedFactor_packedWord W hm F
  change (mixedLocalFactorOfMarkedFactor W F).packedWord =
    mixedPiecePackedWord W hm P.1 P.2
  exact hfactor.trans (mixedPiecePackedWord_congr W hm
    (mixedMarkedFactor_geometry_mem_ordered W hm F) P.2 hgeom)

theorem mixed_geometryPieces_span_union
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (geometryPieces n m (mixedSelectedStarts W.marks)).biUnion
        geometryPieceSpan = Finset.range n := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨P, hP, hiP⟩
    have hv := mixed_geometryPiece_valid W hm P hP
    have hcov : P.Covers i := (mem_geometryPieceSpan_iff P i).mp hiP
    rcases hcov with ⟨hstart, hstop⟩
    exact Finset.mem_range.mpr (by omega)
  · intro hi
    have hfin : i < n := Finset.mem_range.mp hi
    let p : Fin n := ⟨i, hfin⟩
    rcases geometryPieces_cover (mixedSelectedStarts W.marks) p with
      ⟨P, hP, hcov⟩
    exact Finset.mem_biUnion.mpr
      ⟨P, hP, (mem_geometryPieceSpan_iff P i).mpr hcov⟩

theorem mixed_geometryPieces_span_pairwiseDisjoint
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) :
    (↑(geometryPieces n m (mixedSelectedStarts W.marks)) : Set GeometryPiece).PairwiseDisjoint
      geometryPieceSpan := by
  classical
  intro P hP Q hQ hne
  apply Finset.disjoint_left.mpr
  intro i hiP hiQ
  have hcovP : P.Covers i := (mem_geometryPieceSpan_iff P i).mp hiP
  have hcovQ : Q.Covers i := (mem_geometryPieceSpan_iff Q i).mp hiQ
  exact hne (geometryPieces_unique_at hP hQ hcovP hcovQ)

theorem mixed_geometryPieces_length_sum
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (geometryPieces n m (mixedSelectedStarts W.marks)).sum
        (fun P => P.stop - P.start) = n := by
  classical
  have hdisj := mixed_geometryPieces_span_pairwiseDisjoint W
  calc
    (geometryPieces n m (mixedSelectedStarts W.marks)).sum
        (fun P => P.stop - P.start) =
      (geometryPieces n m (mixedSelectedStarts W.marks)).sum
        (fun P => (geometryPieceSpan P).card) := by
          apply Finset.sum_congr rfl
          intro P hP
          exact (geometryPieceSpan_card P
            (mixed_geometryPiece_valid W hm P hP).1).symm
    _ = ((geometryPieces n m (mixedSelectedStarts W.marks)).biUnion
          geometryPieceSpan).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.range n).card := by rw [mixed_geometryPieces_span_union W hm]
    _ = n := Finset.card_range n

theorem orderedMixedPiecePackedWords_length_sum
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    ((orderedMixedPiecePackedWords W hm).map Sigma.fst).sum =
      ((orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach.map
        (fun P => P.1.stop - P.1.start)).sum := by
  unfold orderedMixedPiecePackedWords
  induction (orderedGeometryPieces n m
    (mixedSelectedStarts W.marks)).attach with
  | nil => rfl
  | cons P tail ih =>
      simp only [List.map_cons, List.sum_cons]
      have hP := mixedPiecePackedWord_length W hm P.1 P.2
      change (mixedPiecePackedWord W hm P.1 P.2).1 +
          ((tail.map (fun Q => mixedPiecePackedWord W hm Q.1 Q.2)).map
            Sigma.fst).sum =
        (P.1.stop - P.1.start) +
          (tail.map (fun Q => Q.1.stop - Q.1.start)).sum
      rw [hP, ih]

theorem orderedMixedPieceWordFold_length_eq_host
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (orderedMixedPieceWordFold W hm).1 = n := by
  unfold orderedMixedPieceWordFold
  rw [packedFold_length, orderedMixedPiecePackedWords_length_sum W hm]
  have hattach : ∀ (l : List GeometryPiece),
      (l.attach.map (fun P => P.1.stop - P.1.start)).sum =
        (l.map (fun P => P.stop - P.start)).sum := by
    intro l
    exact congrArg List.sum
      (List.attach_map_val (l := l)
        (f := fun P : GeometryPiece => P.stop - P.start))
  rw [hattach]
  rw [← List.sum_toFinset (fun P : GeometryPiece => P.stop - P.start)
    (mixed_orderedGeometryPieces_nodup W)]
  have hset :
      (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).toFinset =
        geometryPieces n m (mixedSelectedStarts W.marks) := by
    apply Finset.ext
    intro P
    simp only [List.mem_toFinset]
    exact mixed_orderedGeometryPieces_iff W hm P
  rw [hset]
  exact mixed_geometryPieces_length_sum W hm

noncomputable def orderedMixedLocalFactorFold
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) : PackedWord d :=
  packedFold ((orderedMixedLocalFactors W).map MixedLocalFactor.packedWord)

theorem orderedMixedLocalFactorFold_eq_pieceFold
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    orderedMixedLocalFactorFold W = orderedMixedPieceWordFold W hm := by
  unfold orderedMixedLocalFactorFold orderedMixedPieceWordFold
  rw [orderedMixedLocalFactors_packedWords W hm]

theorem orderedMixedLocalFactorFold_length_eq_host
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (orderedMixedLocalFactorFold W).1 = n := by
  rw [orderedMixedLocalFactorFold_eq_pieceFold W hm]
  exact orderedMixedPieceWordFold_length_eq_host W hm

end

section

/-! ### Reconstructing the host word -/

theorem mixed_gap_has_intermediate_piece
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hQ : Q ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hgap : P.stop < Q.start) :
    ∃ R ∈ geometryPieces n m (mixedSelectedStarts W.marks),
      P.start < R.start ∧ R.start < Q.start := by
  have hvalidP := mixed_geometryPiece_valid W hm P hP
  have hvalidQ := mixed_geometryPiece_valid W hm Q hQ
  have hstopN : P.stop < n := by omega
  let p : Fin n := ⟨P.stop, hstopN⟩
  rcases geometryPieces_cover (mixedSelectedStarts W.marks) p with
    ⟨R, hR, hpR⟩
  change R.start ≤ P.stop ∧ P.stop < R.stop at hpR
  have hRneP : R ≠ P := by
    intro heq
    subst R
    omega
  have hRafter : P.start < R.start := by
    by_contra hnot
    have hnot' : R.start ≤ P.start := Nat.le_of_not_gt hnot
    have hstopR := mixed_geometryPieces_ordered_nonoverlap W hm hR hP
      hRneP hnot'
    omega
  exact ⟨R, hR, hRafter, by omega⟩

theorem mixed_adjacent_piece_stop_eq_start
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hQ : Q ∈ geometryPieces n m (mixedSelectedStarts W.marks))
    (hne : P ≠ Q) (horder : P.start ≤ Q.start)
    (hno : ∀ R ∈ geometryPieces n m (mixedSelectedStarts W.marks),
      ¬ (P.start < R.start ∧ R.start < Q.start)) :
    P.stop = Q.start := by
  have hnon := mixed_geometryPieces_ordered_nonoverlap W hm hP hQ hne horder
  by_contra hneq
  have hlt : P.stop < Q.start := by omega
  rcases mixed_gap_has_intermediate_piece W hm hP hQ hlt with
    ⟨R, hR, hPR, hRQ⟩
  exact (hno R hR) ⟨hPR, hRQ⟩

theorem mixed_orderedGeometryPieces_adjacent_start
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d)
    {P Q : GeometryPiece}
    (hab : AdjacentInList
      (orderedGeometryPieces n m (mixedSelectedStarts W.marks)) P Q) :
    AdjacentInList (orderedPieceStarts n m (mixedSelectedStarts W.marks))
      P.start Q.start := by
  have hmap := mixed_orderedGeometryPieces_start_map W
  have hmapped := AdjacentInList.map GeometryPiece.start hab
  simpa [hmap] using hmapped

theorem mixed_orderedGeometryPieces_adjacent_start_le
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d)
    {P Q : GeometryPiece}
    (hab : AdjacentInList
      (orderedGeometryPieces n m (mixedSelectedStarts W.marks)) P Q) :
    P.start ≤ Q.start := by
  rcases mixed_orderedGeometryPieces_adjacent_start W hab with
    ⟨xs, ys, hlist⟩
  have hp := orderedPieceStarts_pairwise n m (mixedSelectedStarts W.marks)
  rw [hlist] at hp
  have htail : List.Pairwise (· ≤ ·) (P.start :: Q.start :: ys) :=
    (List.pairwise_append.mp hp).2.1
  exact (List.pairwise_cons.mp htail).1 Q.start (by simp)

theorem mixed_orderedGeometryPieces_adjacent_stop_eq_start
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {P Q : GeometryPiece}
    (hab : AdjacentInList
      (orderedGeometryPieces n m (mixedSelectedStarts W.marks)) P Q) :
    P.stop = Q.start := by
  have hP : P ∈ geometryPieces n m (mixedSelectedStarts W.marks) := by
    rcases hab with ⟨xs, ys, h⟩
    apply orderedGeometryPieces_mem
    rw [h]
    simp
  have hQ : Q ∈ geometryPieces n m (mixedSelectedStarts W.marks) := by
    rcases hab with ⟨xs, ys, h⟩
    apply orderedGeometryPieces_mem
    rw [h]
    simp
  have hne : P ≠ Q := by
    intro heq
    subst Q
    rcases hab with ⟨xs, ys, hlist⟩
    have hnodup := mixed_orderedGeometryPieces_nodup W
    rw [hlist] at hnodup
    have hpair := (List.nodup_append.mp hnodup).2.1
    exact (List.nodup_cons.mp hpair).1 (by simp)
  have horder := mixed_orderedGeometryPieces_adjacent_start_le W hab
  have hstarts := mixed_orderedGeometryPieces_adjacent_start W hab
  rcases hstarts with ⟨xs, ys, hlist⟩
  have hno : ∀ R ∈ geometryPieces n m (mixedSelectedStarts W.marks),
      ¬ (P.start < R.start ∧ R.start < Q.start) := by
    intro R hR hbetween
    have hk : R.start ∈ pieceStarts n m (mixedSelectedStarts W.marks) :=
      Finset.mem_image.mpr ⟨R, hR, rfl⟩
    exact orderedPieceStarts_adjacent_no_intermediate
      ⟨xs, ys, hlist⟩ R.start hk hbetween
  exact mixed_adjacent_piece_stop_eq_start W hm hP hQ hne horder hno

theorem mixed_zero_mem_orderedPieceStarts
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hn : 0 < n) :
    0 ∈ orderedPieceStarts n m (mixedSelectedStarts W.marks) := by
  let p : Fin n := ⟨0, hn⟩
  rcases geometryPieces_cover (mixedSelectedStarts W.marks) p with
    ⟨P, hP, hcov⟩
  apply mem_orderedPieceStarts_iff.mpr
  exact ⟨P, hP, Nat.eq_zero_of_le_zero hcov.1⟩

theorem mixed_orderedPieceStarts_head_zero
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hn : 0 < n) :
    ∃ tail, orderedPieceStarts n m (mixedSelectedStarts W.marks) = 0 :: tail := by
  classical
  have hzero := mixed_zero_mem_orderedPieceStarts W hn
  have hpair := orderedPieceStarts_pairwise n m (mixedSelectedStarts W.marks)
  have hne : orderedPieceStarts n m (mixedSelectedStarts W.marks) ≠ [] := by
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
      have hale : a ≤ 0 := (List.pairwise_cons.mp hpair).1 0 h
      omega
  exact ⟨tail, by simpa [hazero] using hlist⟩

theorem mixed_orderedGeometryPieces_head_start_zero
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hn : 0 < n) :
    ∃ P tail,
      orderedGeometryPieces n m (mixedSelectedStarts W.marks) = P :: tail ∧
      P.start = 0 := by
  classical
  rcases mixed_orderedPieceStarts_head_zero W hn with ⟨tail, hstarts⟩
  have hmap := mixed_orderedGeometryPieces_start_map W
  have hne : orderedGeometryPieces n m (mixedSelectedStarts W.marks) ≠ [] := by
    intro he
    rw [he] at hmap
    have hnil : orderedPieceStarts n m (mixedSelectedStarts W.marks) = [] := by
      simpa using hmap.symm
    rw [hnil] at hstarts
    simp at hstarts
  rcases List.exists_cons_of_ne_nil hne with ⟨P, rest, hlist⟩
  have hmap' : P.start :: rest.map GeometryPiece.start = 0 :: tail := by
    rw [hlist] at hmap
    rw [hstarts] at hmap
    simpa using hmap
  exact ⟨P, rest, hlist, (List.cons.inj hmap').1⟩

theorem mixed_contiguous_orderedGeometryPieces_chain
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {before segment after : List GeometryPiece}
    (hlist : orderedGeometryPieces n m (mixedSelectedStarts W.marks) =
      before ++ segment ++ after) :
    List.IsChain orderedGeometryPieceContact segment := by
  induction segment generalizing before with
  | nil => exact List.IsChain.nil
  | cons R rest ih =>
      cases rest with
      | nil => exact List.IsChain.singleton R
      | cons S rest =>
          have hAdj : AdjacentInList
              (orderedGeometryPieces n m (mixedSelectedStarts W.marks)) R S := by
            exact ⟨before, rest ++ after, by
              simpa [List.append_assoc] using hlist⟩
          have hRel : orderedGeometryPieceContact R S :=
            mixed_orderedGeometryPieces_adjacent_stop_eq_start W hm hAdj
          have hTail : List.IsChain orderedGeometryPieceContact (S :: rest) := by
            apply ih (before := before ++ [R])
            simpa [List.append_assoc] using hlist
          exact List.IsChain.cons_cons hRel hTail

theorem mixed_orderedGeometryPieces_prefix_length_eq_start
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) (hn : 0 < n)
    {pre : List GeometryPiece} {P : GeometryPiece} {tail : List GeometryPiece}
    (hlist : orderedGeometryPieces n m (mixedSelectedStarts W.marks) =
      pre ++ P :: tail) :
    (pre.map orderedGeometryPieceLength).sum = P.start := by
  cases pre with
  | nil =>
      rcases mixed_orderedGeometryPieces_head_start_zero W hn with
        ⟨H, rest, hHeadList, hHStart⟩
      have hEq : H :: rest = P :: tail := by
        calc
          H :: rest = orderedGeometryPieces n m
              (mixedSelectedStarts W.marks) := hHeadList.symm
          _ = [] ++ P :: tail := hlist
          _ = P :: tail := by simp
      have hPStart : P.start = 0 := by
        simpa [(List.cons.inj hEq).1] using hHStart
      simpa using hPStart.symm
  | cons R mid =>
      rcases mixed_orderedGeometryPieces_head_start_zero W hn with
        ⟨H, rest, hHeadList, hHStart⟩
      have hEq : H :: rest = R :: (mid ++ P :: tail) := by
        calc
          H :: rest = orderedGeometryPieces n m
              (mixedSelectedStarts W.marks) := hHeadList.symm
          _ = R :: (mid ++ P :: tail) := by
            simpa [List.append_assoc] using hlist
      have hRStart : R.start = 0 := by
        simpa [(List.cons.inj hEq).1] using hHStart
      have hChain :
          List.IsChain orderedGeometryPieceContact (R :: mid ++ [P]) := by
        apply mixed_contiguous_orderedGeometryPieces_chain W hm
          (before := []) (after := tail)
        simpa [List.append_assoc] using hlist
      have hvalid : ∀ Q ∈ R :: mid ++ [P], Q.start ≤ Q.stop := by
        intro Q hQ
        have hQG : Q ∈
            orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
          rw [hlist]
          apply List.mem_append.mpr
          rcases List.mem_append.mp hQ with hQrm | hQP
          · exact Or.inl hQrm
          · have hQP' : Q = P := by simpa using hQP
            exact Or.inr (by simp [hQP'])
        exact Nat.le_of_lt
          (mixed_geometryPiece_valid W hm Q
            (orderedGeometryPieces_mem hQG)).1
      have hTel := orderedGeometryPieces_chain_length_to_start
        (R := R) (P := P) (mid := mid) hChain hvalid
          (by simpa using hRStart)
      simpa [orderedGeometryPieceLength] using hTel

noncomputable def attachedMixedPiecePackedWord
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (Q : {x // x ∈ orderedGeometryPieces n m
      (mixedSelectedStarts W.marks)}) : PackedWord d :=
  mixedPiecePackedWord W hm Q.1 Q.2

theorem attachedMixedPiecePackedWords_length_sum
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (A : List {x // x ∈ orderedGeometryPieces n m
      (mixedSelectedStarts W.marks)}) :
    (List.map Sigma.fst (A.map (attachedMixedPiecePackedWord W hm))).sum =
      (A.map (fun Q => Q.1.stop - Q.1.start)).sum := by
  induction A with
  | nil => rfl
  | cons Q A ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show (attachedMixedPiecePackedWord W hm Q).1 =
          Q.1.stop - Q.1.start by
        exact mixedPiecePackedWord_length W hm Q.1 Q.2, ih]

theorem mixedPieceWordFold_attached_prefix_letter
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {A tailA : List {x // x ∈ orderedGeometryPieces n m
      (mixedSelectedStarts W.marks)}}
    {Q : {x // x ∈ orderedGeometryPieces n m
      (mixedSelectedStarts W.marks)}}
    (hA : (orderedGeometryPieces n m (mixedSelectedStarts W.marks)).attach =
      A ++ Q :: tailA)
    (i : Fin (Q.1.stop - Q.1.start))
    (j : Fin (orderedMixedPieceWordFold W hm).1)
    (hj : j.val =
      (A.map (fun R => R.1.stop - R.1.start)).sum + i.val) :
    (orderedMixedPieceWordFold W hm).2 j =
      W.word ⟨Q.1.start + i.val, by
        have hv := mixed_geometryPiece_valid W hm Q.1
          (orderedGeometryPieces_mem Q.2)
        omega⟩ := by
  let preW : List (PackedWord d) :=
    A.map (attachedMixedPiecePackedWord W hm)
  let qW : PackedWord d := attachedMixedPiecePackedWord W hm Q
  let tailW : List (PackedWord d) :=
    tailA.map (attachedMixedPiecePackedWord W hm)
  have hwords : orderedMixedPiecePackedWords W hm = preW ++ qW :: tailW := by
    unfold orderedMixedPiecePackedWords
    rw [hA, List.map_append]
    rfl
  have hpreLen :
      (preW.map Sigma.fst).sum =
        (A.map (fun R => R.1.stop - R.1.start)).sum :=
    attachedMixedPiecePackedWords_length_sum W hm A
  have hfold := packedFold_prefix_eval preW qW tailW i
  have hbound :
      (preW.map Sigma.fst).sum + i.val <
        (packedFold (preW ++ qW :: tailW)).1 := by
    rw [packedFold_length]
    have hmap : (preW ++ (qW :: tailW)).map Sigma.fst =
        preW.map Sigma.fst ++ (qW :: tailW).map Sigma.fst :=
      List.map_append
    rw [hmap, List.sum_append]
    change (preW.map Sigma.fst).sum + i.val <
      (preW.map Sigma.fst).sum + (qW.1 + (tailW.map Sigma.fst).sum)
    have hiq : i.val < qW.1 := by
      change i.val < Q.1.stop - Q.1.start
      exact i.isLt
    omega
  have htransport := packedFold_pointwise_of_eq_auto hwords
    j.val j.isLt
  have htransport' :
      (orderedMixedPieceWordFold W hm).2 j =
        (packedFold (preW ++ qW :: tailW)).2
          ⟨(preW.map Sigma.fst).sum + i.val, hbound⟩ := by
    have hjVal : j.val = (preW.map Sigma.fst).sum + i.val := by
      rw [hpreLen]
      exact hj
    calc
      (orderedMixedPieceWordFold W hm).2 j =
          (packedFold (preW ++ qW :: tailW)).2
            ⟨j.val, by
              rw [← hwords]
              exact j.isLt⟩ := by
                exact htransport
      _ = (packedFold (preW ++ qW :: tailW)).2
            ⟨(preW.map Sigma.fst).sum + i.val, hbound⟩ := by
              apply congrArg (packedFold (preW ++ qW :: tailW)).2
              exact fin_eq_of_val_eq hjVal
  rw [htransport']
  have hqletter := mixedPiecePackedWord_letter W hm Q.1 Q.2 i
  simpa [qW, attachedMixedPiecePackedWord] using hfold.trans hqletter

theorem mixedPieceWordFold_geometry_prefix_letter
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    {pre : List GeometryPiece} {P : GeometryPiece} {tail : List GeometryPiece}
    (hlist : orderedGeometryPieces n m (mixedSelectedStarts W.marks) =
      pre ++ P :: tail)
    (i : Fin (P.stop - P.start))
    (j : Fin (orderedMixedPieceWordFold W hm).1)
    (hj : j.val =
      (pre.map (fun R => R.stop - R.start)).sum + i.val) :
    (orderedMixedPieceWordFold W hm).2 j =
      W.word ⟨P.start + i.val, by
        have hP := orderedGeometryPieces_mem
          (show P ∈ orderedGeometryPieces n m
              (mixedSelectedStarts W.marks) by rw [hlist]; simp)
        have hv := mixed_geometryPiece_valid W hm P hP
        omega⟩ := by
  let G := orderedGeometryPieces n m (mixedSelectedStarts W.marks)
  have hattach : G.attach.map Subtype.val = pre ++ P :: tail := by
    exact (List.attach_map_subtype_val G).trans hlist
  obtain ⟨A, Q, Atail, hA, hpre, hQ⟩ :=
    subtype_value_prefix_decompose hattach
  have hoff :
      (A.map (fun R => R.1.stop - R.1.start)).sum =
        (pre.map (fun R => R.stop - R.start)).sum := by
    rw [← hpre, List.map_map]
    rfl
  let iQ : Fin (Q.1.stop - Q.1.start) :=
    ⟨i.val, by rw [hQ]; exact i.isLt⟩
  have hprefix := mixedPieceWordFold_attached_prefix_letter W hm
    hA iQ j (by rw [hoff]; exact hj)
  cases hQ
  simpa [iQ] using hprefix

theorem mixed_orderedGeometryPieces_cover_unique
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) (p : Fin n) :
    ∃! P : GeometryPiece,
      P ∈ orderedGeometryPieces n m (mixedSelectedStarts W.marks) ∧
        P.Covers p.val := by
  rcases geometryPieces_cover (mixedSelectedStarts W.marks) p with
    ⟨P, hP, hp⟩
  have hPord := mixed_orderedGeometryPieces_complete W hm hP
  refine ⟨P, ⟨hPord, hp⟩, ?_⟩
  intro Q hQ
  exact (geometryPieces_unique_at hP
    (orderedGeometryPieces_mem hQ.1) hp hQ.2).symm

theorem orderedMixedPieceWordFold_host_letter
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) (hn : 0 < n)
    (p : Fin n) :
    (orderedMixedPieceWordFold W hm).2
      ⟨p.val, by rw [orderedMixedPieceWordFold_length_eq_host W hm]; exact p.isLt⟩ =
      W.word p := by
  rcases mixed_orderedGeometryPieces_cover_unique W hm p with
    ⟨P, hP, hunique⟩
  rcases List.mem_iff_append.mp hP.1 with ⟨pre, tail, hlist⟩
  have hprefix :=
    mixed_orderedGeometryPieces_prefix_length_eq_start W hm hn hlist
  rcases hP.2 with ⟨hstart, hstop⟩
  let i : Fin (P.stop - P.start) := ⟨p.val - P.start, by omega⟩
  let j : Fin (orderedMixedPieceWordFold W hm).1 :=
    ⟨p.val, by rw [orderedMixedPieceWordFold_length_eq_host W hm]; exact p.isLt⟩
  have hj : j.val = (pre.map orderedGeometryPieceLength).sum + i.val := by
    dsimp [j, i]
    rw [hprefix]
    omega
  have hletter := mixedPieceWordFold_geometry_prefix_letter W hm hlist i j hj
  have hidx : P.start + i.val = p.val := by dsimp [i]; omega
  have hword :
      W.word ⟨P.start + i.val, by
        have hv := mixed_geometryPiece_valid W hm P
          (orderedGeometryPieces_mem hP.1)
        omega⟩ = W.word p := by
    apply congrArg W.word
    exact Fin.ext hidx
  exact hletter.trans hword

theorem orderedMixedPieceWordFold_host_word
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (fun p : Fin n =>
      (orderedMixedPieceWordFold W hm).2
        ⟨p.val, by
          rw [orderedMixedPieceWordFold_length_eq_host W hm]
          exact p.isLt⟩) = W.word := by
  by_cases hn : 0 < n
  · funext p
    exact orderedMixedPieceWordFold_host_letter W hm hn p
  · have hn0 : n = 0 := by omega
    subst n
    funext p
    exact Fin.elim0 p

theorem orderedMixedLocalFactorFold_host_word
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (fun p : Fin n =>
      (orderedMixedLocalFactorFold W).2
        ⟨p.val, by
          rw [orderedMixedLocalFactorFold_length_eq_host W hm]
          exact p.isLt⟩) = W.word := by
  have heq := orderedMixedLocalFactorFold_eq_pieceFold W hm
  funext p
  have htransport := packedWord_pointwise_of_eq heq p.val
    (by rw [orderedMixedLocalFactorFold_length_eq_host W hm]; exact p.isLt)
    (by rw [orderedMixedPieceWordFold_length_eq_host W hm]; exact p.isLt)
  exact htransport.trans
    (congrFun (orderedMixedPieceWordFold_host_word W hm) p)

end

section

/-! ### Recovering all pattern-and-start pairs -/

noncomputable def shiftMixedMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (a : ℕ) (M : Finset (MixedMark B)) : Finset (MixedMark B) := by
  classical
  exact M.image fun z => (z.1, a + z.2)

theorem shiftMixedMarks_localMixedComponentMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) {C : Finset ℕ}
    (hC : C ∈ selectedComponents m (mixedSelectedStarts M)) :
    shiftMixedMarks (C.min' (selectedComponent_nonempty hC))
        (localMixedComponentMarks M C (selectedComponent_nonempty hC)) =
      mixedMarksOverStarts M C := by
  classical
  let hne := selectedComponent_nonempty hC
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, hyz⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    have hxC : x.2 ∈ C :=
      (mem_mixedMarksOverStarts_iff M C x).mp hx |>.2
    have hmin : C.min' hne ≤ x.2 := C.min'_le x.2 hxC
    have hzx : z = x := by
      apply Prod.ext
      · calc
          z.1 = y.1 := (congrArg Prod.fst hyz).symm
          _ = x.1 := (congrArg Prod.fst hxy).symm
      · calc
          z.2 = C.min' hne + y.2 := (congrArg Prod.snd hyz).symm
          _ = C.min' hne + (x.2 - C.min' hne) := by
            rw [← congrArg Prod.snd hxy]
          _ = x.2 := by omega
    exact hzx ▸ hx
  · intro hz
    have hzC : z.2 ∈ C :=
      (mem_mixedMarksOverStarts_iff M C z).mp hz |>.2
    have hmin : C.min' hne ≤ z.2 := C.min'_le z.2 hzC
    let y : MixedMark B := (z.1, z.2 - C.min' hne)
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨z, hz, rfl⟩
    · apply Prod.ext
      · rfl
      · dsimp [y]
        omega

noncomputable def MixedMarkedFactor.globalMarks
    {m n d : ℕ} {B : Finset (Pattern m)}
    {W : MixedMarkedWord B n d} : MixedMarkedFactor W → Finset (MixedMark B)
  | .singleton _ _ => ∅
  | .component C => mixedMarksOverStarts W.marks C.val

theorem mixedMarkedFactor_globalize_localMarks
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (F : MixedMarkedFactor W) :
    shiftMixedMarks F.geometry.start
        (mixedLocalFactorOfMarkedFactor W F).marks = F.globalMarks := by
  cases F with
  | singleton p hp =>
      simp [MixedMarkedFactor.globalMarks, shiftMixedMarks]
  | component C =>
      exact shiftMixedMarks_localMixedComponentMarks W.marks C.property

theorem mixedMarkedFactor_eq_of_geometry_eq
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) {F G : MixedMarkedFactor W}
    (h : F.geometry = G.geometry) : F = G := by
  cases F with
  | singleton p hp =>
      cases G with
      | singleton q hq =>
          have hstart := congrArg GeometryPiece.start h
          have hpq : p = q := by
            apply Fin.ext
            simpa [MixedMarkedFactor.geometry, singletonGeometryPiece] using hstart
          subst q
          rfl
      | component C =>
          have hiso := congrArg GeometryPiece.isSingleton h
          simp [MixedMarkedFactor.geometry, singletonGeometryPiece,
            componentGeometryPiece] at hiso
  | component C =>
      cases G with
      | singleton q hq =>
          have hiso := congrArg GeometryPiece.isSingleton h
          simp [MixedMarkedFactor.geometry, singletonGeometryPiece,
            componentGeometryPiece] at hiso
      | component D =>
          have hselected := congrArg GeometryPiece.selectedStarts h
          have hCD : C.val = D.val := by
            simpa [MixedMarkedFactor.geometry, componentGeometryPiece] using hselected
          have hsub : C = D := Subtype.ext hCD
          subst D
          rfl

theorem orderedMixedMarkedFactors_nodup
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) :
    (orderedMixedMarkedFactors W).Nodup := by
  have hgeom :
      ((orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry).Nodup := by
    rw [orderedMixedMarkedFactors_geometry_map]
    exact mixed_orderedGeometryPieces_nodup W
  exact List.Nodup.of_map MixedMarkedFactor.geometry hgeom

theorem orderedMixedMarkedFactors_globalMarks_union
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    (orderedMixedMarkedFactors W).toFinset.biUnion
        MixedMarkedFactor.globalMarks = W.marks := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨F, hF, hzF⟩
    cases F with
    | singleton p hp =>
        simp [MixedMarkedFactor.globalMarks] at hzF
    | component C =>
        exact (mem_mixedMarksOverStarts_iff W.marks C.val z).mp hzF |>.1
  · intro hz
    have hzStart : z.2 ∈ mixedSelectedStarts W.marks :=
      Finset.mem_image.mpr ⟨z, hz, rfl⟩
    rcases selectedComponents_cover (m := m) hzStart with ⟨C, hC, hzC⟩
    let G : MixedMarkedFactor W := .component ⟨C, hC⟩
    have hGgeom : G.geometry ∈
        orderedGeometryPieces n m (mixedSelectedStarts W.marks) := by
      apply mixed_orderedGeometryPieces_complete W hm
      exact (mem_geometryPieces_iff _).mpr
        (Or.inr ⟨⟨C, hC⟩, rfl⟩)
    have hGmap : G.geometry ∈
        (orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry := by
      rw [orderedMixedMarkedFactors_geometry_map]
      exact hGgeom
    rcases List.mem_map.mp hGmap with ⟨F, hF, hFG⟩
    have hEq : F = G := mixedMarkedFactor_eq_of_geometry_eq W hFG
    subst F
    apply Finset.mem_biUnion.mpr
    refine ⟨G, List.mem_toFinset.mpr hF, ?_⟩
    exact (mem_mixedMarksOverStarts_iff W.marks C z).mpr ⟨hz, hzC⟩

theorem mixedMarkedFactor_globalMarks_disjoint
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) {F G : MixedMarkedFactor W}
    (hne : F ≠ G) : Disjoint F.globalMarks G.globalMarks := by
  cases F with
  | singleton p hp =>
      simp [MixedMarkedFactor.globalMarks]
  | component C =>
      cases G with
      | singleton q hq =>
          simp [MixedMarkedFactor.globalMarks]
      | component D =>
          have hCD : C.val ≠ D.val := by
            intro hval
            apply hne
            have hsub : C = D := Subtype.ext hval
            subst D
            rfl
          exact mixedMarksOverStarts_disjoint_of_components_ne W.marks
            C.property D.property hCD

theorem mixedLocalFactorOfMarkedFactor_markCounts_eq_global
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (F : MixedMarkedFactor W)
    (τ : PatternMember B) :
    mixedMarkCounts (mixedLocalFactorOfMarkedFactor W F).marks τ =
      mixedMarkCounts F.globalMarks τ := by
  cases F with
  | singleton p hp =>
      simp [MixedMarkedFactor.globalMarks, mixedMarkCounts]
  | component C =>
      exact mixedLocalFactorOfMarkedFactor_component_markCounts W C τ

theorem orderedMixedMarkedFactors_markCounts_sum
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (τ : PatternMember B) :
    ((orderedMixedMarkedFactors W).map fun F =>
      mixedMarkCounts (mixedLocalFactorOfMarkedFactor W F).marks τ).sum =
      mixedMarkCounts W.marks τ := by
  classical
  let factors := orderedMixedMarkedFactors W
  let fiber : MixedMarkedFactor W → Finset (MixedMark B) := fun F =>
    F.globalMarks.filter fun z => z.1 = τ
  have hdisjoint :
      (↑factors.toFinset : Set (MixedMarkedFactor W)).PairwiseDisjoint fiber := by
    intro F hF G hG hne
    change Disjoint (fiber F) (fiber G)
    rw [Finset.disjoint_left]
    intro z hzF hzG
    have hzF' : z ∈ F.globalMarks := (Finset.mem_filter.mp hzF).1
    have hzG' : z ∈ G.globalMarks := (Finset.mem_filter.mp hzG).1
    exact (Finset.disjoint_left.mp
      (mixedMarkedFactor_globalMarks_disjoint W hne)) hzF' hzG'
  have hunion : factors.toFinset.biUnion fiber =
      W.marks.filter fun z => z.1 = τ := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨F, hF, hzF⟩
      have hdata := Finset.mem_filter.mp hzF
      apply Finset.mem_filter.mpr
      exact ⟨(orderedMixedMarkedFactors_globalMarks_union W hm).symm ▸
        Finset.mem_biUnion.mpr ⟨F, hF, hdata.1⟩, hdata.2⟩
    · intro hz
      have hdata := Finset.mem_filter.mp hz
      have hzUnion : z ∈ factors.toFinset.biUnion
          MixedMarkedFactor.globalMarks :=
        (orderedMixedMarkedFactors_globalMarks_union W hm).symm ▸ hdata.1
      rcases Finset.mem_biUnion.mp hzUnion with ⟨F, hF, hzF⟩
      exact Finset.mem_biUnion.mpr
        ⟨F, hF, Finset.mem_filter.mpr ⟨hzF, hdata.2⟩⟩
  calc
    ((orderedMixedMarkedFactors W).map fun F =>
        mixedMarkCounts (mixedLocalFactorOfMarkedFactor W F).marks τ).sum =
      (factors.map fun F => mixedMarkCounts F.globalMarks τ).sum := by
        congr 1
        apply List.map_congr_left
        intro F hF
        exact mixedLocalFactorOfMarkedFactor_markCounts_eq_global W F τ
    _ = factors.toFinset.sum (fun F => mixedMarkCounts F.globalMarks τ) := by
      exact (List.sum_toFinset _ (orderedMixedMarkedFactors_nodup W)).symm
    _ = factors.toFinset.sum (fun F => (fiber F).card) := by rfl
    _ = (factors.toFinset.biUnion fiber).card :=
      (Finset.card_biUnion hdisjoint).symm
    _ = (W.marks.filter fun z => z.1 = τ).card :=
      congrArg Finset.card hunion
    _ = mixedMarkCounts W.marks τ := rfl

theorem orderedMixedLocalFactors_markCounts_sum
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m)
    (τ : PatternMember B) :
    ((orderedMixedLocalFactors W).map fun F =>
      mixedMarkCounts F.marks τ).sum = mixedMarkCounts W.marks τ := by
  unfold orderedMixedLocalFactors
  rw [List.map_map]
  exact orderedMixedMarkedFactors_markCounts_sum W hm τ

end

section

/-! ### The image of the factor map -/

noncomputable def mixedLocalFactorSequenceMarksFrom
    {m d : ℕ} {B : Finset (Pattern m)} :
    ℕ → List (MixedLocalFactor B d) → Finset (MixedMark B)
  | _, [] => ∅
  | a, F :: Fs =>
      shiftMixedMarks a F.marks ∪
        mixedLocalFactorSequenceMarksFrom (a + F.length) Fs

noncomputable def mixedLocalFactorSequenceMarks
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) : Finset (MixedMark B) :=
  mixedLocalFactorSequenceMarksFrom 0 Fs

theorem mem_mixedLocalFactorSequenceMarksFrom_map_iff
    {α : Type} {m d : ℕ} {B : Finset (Pattern m)}
    (toLocal : α → MixedLocalFactor B d) (a : ℕ) (L : List α)
    (z : MixedMark B) :
    z ∈ mixedLocalFactorSequenceMarksFrom a (L.map toLocal) ↔
      ∃ pre x tail, L = pre ++ x :: tail ∧
        z ∈ shiftMixedMarks
          (a + (pre.map fun y => (toLocal y).length).sum)
          (toLocal x).marks := by
  induction L generalizing a with
  | nil => simp [mixedLocalFactorSequenceMarksFrom]
  | cons x L ih =>
      constructor
      · intro hz
        simp only [List.map_cons, mixedLocalFactorSequenceMarksFrom,
          Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact ⟨[], x, L, by simp, by simpa using hz⟩
        · rcases (ih (a + (toLocal x).length)).mp hz with
            ⟨pre, y, tail, hlist, hy⟩
          refine ⟨x :: pre, y, tail, ?_, ?_⟩
          · simp [hlist]
          · simpa [Nat.add_assoc] using hy
      · rintro ⟨pre, y, tail, hlist, hy⟩
        cases pre with
        | nil =>
            simp only [List.nil_append] at hlist
            have hxy : x = y := (List.cons.inj hlist).1
            subst y
            apply Finset.mem_union.mpr
            exact Or.inl (by simpa using hy)
        | cons u pre =>
            simp only [List.cons_append] at hlist
            have hxu : x = u := (List.cons.inj hlist).1
            have htail : L = pre ++ y :: tail := (List.cons.inj hlist).2
            subst u
            apply Finset.mem_union.mpr
            apply Or.inr
            apply (ih (a + (toLocal x).length)).mpr
            refine ⟨pre, y, tail, htail, ?_⟩
            simpa [Nat.add_assoc] using hy

theorem orderedMixedMarkedFactors_prefix_length_eq_start
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) (hn : 0 < n)
    {pre : List (MixedMarkedFactor W)} {F : MixedMarkedFactor W}
    {tail : List (MixedMarkedFactor W)}
    (hlist : orderedMixedMarkedFactors W = pre ++ F :: tail) :
    (pre.map fun G => (mixedLocalFactorOfMarkedFactor W G).length).sum =
      F.geometry.start := by
  have hgeometry :
      orderedGeometryPieces n m (mixedSelectedStarts W.marks) =
        pre.map MixedMarkedFactor.geometry ++
          F.geometry :: tail.map MixedMarkedFactor.geometry := by
    rw [← orderedMixedMarkedFactors_geometry_map W, hlist]
    simp
  have hprefix := mixed_orderedGeometryPieces_prefix_length_eq_start
    W hm hn hgeometry
  calc
    (pre.map fun G => (mixedLocalFactorOfMarkedFactor W G).length).sum =
        (pre.map fun G => orderedGeometryPieceLength G.geometry).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro G hG
          have hlen := congrArg Sigma.fst
            (mixedLocalFactorOfMarkedFactor_packedWord W hm G)
          rw [mixedPiecePackedWord_length] at hlen
          simpa [MixedLocalFactor.packedWord,
            orderedGeometryPieceLength] using hlen
    _ = F.geometry.start := by
      simpa [List.map_map, Function.comp_def] using hprefix

theorem orderedMixedLocalFactorSequenceMarks_eq_marks
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (hm : 0 < m) :
    mixedLocalFactorSequenceMarks (orderedMixedLocalFactors W) = W.marks := by
  classical
  ext z
  unfold mixedLocalFactorSequenceMarks orderedMixedLocalFactors
  rw [mem_mixedLocalFactorSequenceMarksFrom_map_iff]
  constructor
  · rintro ⟨pre, F, tail, hlist, hz⟩
    have hvalid := mixed_geometryPiece_valid W hm F.geometry
      (orderedGeometryPieces_mem
        (mixedMarkedFactor_geometry_mem_ordered W hm F))
    have hn : 0 < n := by omega
    have hprefix := orderedMixedMarkedFactors_prefix_length_eq_start
      W hm hn hlist
    have hzGlobal : z ∈ F.globalMarks := by
      rw [← mixedMarkedFactor_globalize_localMarks W F]
      simpa [hprefix] using hz
    have hF : F ∈ (orderedMixedMarkedFactors W).toFinset := by
      apply List.mem_toFinset.mpr
      rw [hlist]
      simp
    have hzUnion : z ∈ (orderedMixedMarkedFactors W).toFinset.biUnion
        MixedMarkedFactor.globalMarks :=
      Finset.mem_biUnion.mpr ⟨F, hF, hzGlobal⟩
    simpa [orderedMixedMarkedFactors_globalMarks_union W hm] using hzUnion
  · intro hz
    have hzUnion : z ∈ (orderedMixedMarkedFactors W).toFinset.biUnion
        MixedMarkedFactor.globalMarks := by
      simpa [orderedMixedMarkedFactors_globalMarks_union W hm] using hz
    rcases Finset.mem_biUnion.mp hzUnion with ⟨F, hF, hzGlobal⟩
    have hFList : F ∈ orderedMixedMarkedFactors W :=
      List.mem_toFinset.mp hF
    rcases List.mem_iff_append.mp hFList with ⟨pre, tail, hlist⟩
    have hvalid := mixed_geometryPiece_valid W hm F.geometry
      (orderedGeometryPieces_mem
        (mixedMarkedFactor_geometry_mem_ordered W hm F))
    have hn : 0 < n := by omega
    have hprefix := orderedMixedMarkedFactors_prefix_length_eq_start
      W hm hn hlist
    refine ⟨pre, F, tail, hlist, ?_⟩
    have hzShift : z ∈ shiftMixedMarks F.geometry.start
        (mixedLocalFactorOfMarkedFactor W F).marks := by
      rw [mixedMarkedFactor_globalize_localMarks W F]
      exact hzGlobal
    simpa [hprefix] using hzShift

theorem orderedMixedLocalFactors_injective
    {m n d : ℕ} {B : Finset (Pattern m)}
    (hm : 0 < m) {W V : MixedMarkedWord B n d}
    (h : orderedMixedLocalFactors W = orderedMixedLocalFactors V) : W = V := by
  have hfold : orderedMixedLocalFactorFold W =
      orderedMixedLocalFactorFold V := by
    unfold orderedMixedLocalFactorFold
    rw [h]
  have hword : W.word = V.word := by
    funext p
    calc
      W.word p = (orderedMixedLocalFactorFold W).2
          ⟨p.val, by
            rw [orderedMixedLocalFactorFold_length_eq_host W hm]
            exact p.isLt⟩ :=
        (congrFun (orderedMixedLocalFactorFold_host_word W hm) p).symm
      _ = (orderedMixedLocalFactorFold V).2
          ⟨p.val, by
            rw [orderedMixedLocalFactorFold_length_eq_host V hm]
            exact p.isLt⟩ :=
        packedWord_pointwise_of_eq hfold p.val
          (by rw [orderedMixedLocalFactorFold_length_eq_host W hm]; exact p.isLt)
          (by rw [orderedMixedLocalFactorFold_length_eq_host V hm]; exact p.isLt)
      _ = V.word p :=
        congrFun (orderedMixedLocalFactorFold_host_word V hm) p
  have hmarks : W.marks = V.marks := by
    calc
      W.marks = mixedLocalFactorSequenceMarks
          (orderedMixedLocalFactors W) :=
        (orderedMixedLocalFactorSequenceMarks_eq_marks W hm).symm
      _ = mixedLocalFactorSequenceMarks (orderedMixedLocalFactors V) := by
        rw [h]
      _ = V.marks := orderedMixedLocalFactorSequenceMarks_eq_marks V hm
  cases W with
  | mk w marks hw =>
      cases V with
      | mk v marks' hv =>
          dsimp at hword hmarks
          subst v
          subst marks'
          rfl

noncomputable def mixedMarkedWordOfCoefficientSelection
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : MixedMarkedSelectionPair B n d)
    (hq : q ∈ mixedMarkedCoefficientSelections B n d k r) :
    MixedMarkedWord B n d :=
  ⟨q.1, q.2,
    (mem_mixedMarkedCoefficientSelections_iff B k r q).mp hq |>.2.1⟩

noncomputable def mixedFactorListImage
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedMarkedCoefficientSelections B n d k r).attach.image fun q =>
    orderedMixedLocalFactors
      (mixedMarkedWordOfCoefficientSelection B k r q.1 q.2)

theorem card_mixedFactorListImage
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (mixedFactorListImage (n := n) (d := d) B k r).card =
      jointMarkedCoefficient B n d k r := by
  classical
  let carrier := mixedMarkedCoefficientSelections B n d k r
  let encode : {q // q ∈ carrier} → List (MixedLocalFactor B d) := fun q =>
    orderedMixedLocalFactors
      (mixedMarkedWordOfCoefficientSelection B k r q.1 q.2)
  have hinj : Function.Injective encode := by
    intro q s hqs
    have hWV := orderedMixedLocalFactors_injective hm hqs
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg MixedMarkedWord.word hWV
    · exact congrArg MixedMarkedWord.marks hWV
  calc
    (mixedFactorListImage (n := n) (d := d) B k r).card =
        carrier.attach.card := by
      exact Finset.card_image_of_injective _ hinj
    _ = carrier.card := Finset.card_attach
    _ = jointMarkedCoefficient B n d k r :=
      card_mixedMarkedCoefficientSelections B k r

end

section

/-! ### Concatenating arbitrary factor sequences -/

@[simp] theorem shiftMixedMarks_zero
    {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : shiftMixedMarks 0 M = M := by
  classical
  ext z
  simp [shiftMixedMarks]

theorem shiftMixedMarks_union
    {m : ℕ} {B : Finset (Pattern m)}
    (a : ℕ) (M N : Finset (MixedMark B)) :
    shiftMixedMarks a (M ∪ N) =
      shiftMixedMarks a M ∪ shiftMixedMarks a N := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_union.mpr (Or.inl hy), rfl⟩
    · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_union.mpr (Or.inr hy), rfl⟩

theorem shiftMixedMarks_add
    {m : ℕ} {B : Finset (Pattern m)}
    (a b : ℕ) (M : Finset (MixedMark B)) :
    shiftMixedMarks a (shiftMixedMarks b M) =
      shiftMixedMarks (a + b) M := by
  classical
  unfold shiftMixedMarks
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z hz
  apply Prod.ext
  · rfl
  · simp [Nat.add_assoc]

noncomputable def mixedLocalFactorSequenceMarksRec
    {m d : ℕ} {B : Finset (Pattern m)} :
    List (MixedLocalFactor B d) → Finset (MixedMark B)
  | [] => ∅
  | F :: Fs =>
      F.marks ∪ shiftMixedMarks F.length
        (mixedLocalFactorSequenceMarksRec Fs)

theorem mixedLocalFactorSequenceMarksFrom_eq_shift_rec
    {m d : ℕ} {B : Finset (Pattern m)}
    (a : ℕ) (Fs : List (MixedLocalFactor B d)) :
    mixedLocalFactorSequenceMarksFrom a Fs =
      shiftMixedMarks a (mixedLocalFactorSequenceMarksRec Fs) := by
  induction Fs generalizing a with
  | nil => simp [mixedLocalFactorSequenceMarksFrom,
      mixedLocalFactorSequenceMarksRec, shiftMixedMarks]
  | cons F Fs ih =>
      simp only [mixedLocalFactorSequenceMarksFrom,
        mixedLocalFactorSequenceMarksRec]
      rw [ih, shiftMixedMarks_union, shiftMixedMarks_add]

theorem mixedLocalFactorSequenceMarks_eq_rec
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedLocalFactorSequenceMarks Fs =
      mixedLocalFactorSequenceMarksRec Fs := by
  unfold mixedLocalFactorSequenceMarks
  rw [mixedLocalFactorSequenceMarksFrom_eq_shift_rec,
    shiftMixedMarks_zero]

noncomputable def mixedLocalFactorSequenceFold
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) : PackedWord d :=
  packedFold (Fs.map MixedLocalFactor.packedWord)

theorem mixedLocalFactorSequenceMarksRec_occurs
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    ∀ z ∈ mixedLocalFactorSequenceMarksRec Fs,
      OccurrenceAt z.1.1 (mixedLocalFactorSequenceFold Fs).2 z.2 := by
  induction Fs with
  | nil => simp [mixedLocalFactorSequenceMarksRec]
  | cons F Fs ih =>
      intro z hz
      simp only [mixedLocalFactorSequenceMarksRec,
        Finset.mem_union] at hz

      rcases hz with hz | hz
      · exact occurrenceAt_appendWord_left z.1.1 F.word
          (mixedLocalFactorSequenceFold Fs).2 z.2
          (F.selected_occurs z hz)
      · rcases Finset.mem_image.mp hz with ⟨y, hy, hyz⟩
        have hyOcc := ih y hy
        have hright := occurrenceAt_appendWord_right y.1.1 F.word
          (mixedLocalFactorSequenceFold Fs).2 y.2 hyOcc
        have hpairFirst := congrArg Prod.fst hyz
        have hpairSecond := congrArg Prod.snd hyz
        have hpattern : y.1 = z.1 := hpairFirst
        have hstart : F.length + y.2 = z.2 := hpairSecond
        simpa [hpattern, hstart] using! hright

theorem mixedLocalFactorSequenceMarks_occurs
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    ∀ z ∈ mixedLocalFactorSequenceMarks Fs,
      OccurrenceAt z.1.1 (mixedLocalFactorSequenceFold Fs).2 z.2 := by
  rw [mixedLocalFactorSequenceMarks_eq_rec]
  exact mixedLocalFactorSequenceMarksRec_occurs Fs

theorem mixedLocalFactorSequenceMarks_subset_occurrenceMarks
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedLocalFactorSequenceMarks Fs ⊆
      mixedOccurrenceMarks B (mixedLocalFactorSequenceFold Fs).2 := by
  intro z hz
  exact (mem_mixedOccurrenceMarks_iff B
    (mixedLocalFactorSequenceFold Fs).2 z).mpr
      (mixedLocalFactorSequenceMarks_occurs Fs z hz)

noncomputable def mixedMarkedWordOfLocalFactorSequence
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    MixedMarkedWord B (mixedLocalFactorSequenceFold Fs).1 d :=
  ⟨(mixedLocalFactorSequenceFold Fs).2,
    mixedLocalFactorSequenceMarks Fs,
    mixedLocalFactorSequenceMarks_subset_occurrenceMarks Fs⟩

end

section

/-! ### Selected starts under concatenation -/

def MixedLocalFactor.selected
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) : Finset ℕ :=
  mixedSelectedStarts F.marks

@[simp] theorem MixedLocalFactor.singleton_selected
    {m d : ℕ} {B : Finset (Pattern m)} (a : Fin d) :
    (MixedLocalFactor.singleton a : MixedLocalFactor B d).selected = ∅ := by
  simp [MixedLocalFactor.selected, MixedLocalFactor.marks,
    mixedSelectedStarts]

@[simp] theorem MixedLocalFactor.cluster_selected
    {m d N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B))
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (w : Word N d) (hocc : ∀ z ∈ M, OccurrenceAt z.1.1 w z.2) :
    (MixedLocalFactor.cluster N M hS w hocc).selected =
      mixedSelectedStarts M := rfl

theorem MixedLocalFactor.length_pos
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (F : MixedLocalFactor B d) : 0 < F.length := by
  cases F with
  | singleton a => simp [MixedLocalFactor.length]
  | cluster N M hS w hocc =>
      simp only [MixedLocalFactor.length]
      exact lt_of_lt_of_le hm hS.1

theorem MixedLocalFactor.selected_bound
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) {i : ℕ} (hi : i ∈ F.selected) :
    i + m ≤ F.length := by
  cases F with
  | singleton a =>
      simp [MixedLocalFactor.selected, MixedLocalFactor.marks,
        mixedSelectedStarts] at hi
  | cluster N M hS w hocc =>
      exact hS.2.2.2.1 i hi

theorem mixedSelectedStarts_union
    {m : ℕ} {B : Finset (Pattern m)}
    (M N : Finset (MixedMark B)) :
    mixedSelectedStarts (M ∪ N) =
      mixedSelectedStarts M ∪ mixedSelectedStarts N := by
  classical
  unfold mixedSelectedStarts
  rw [Finset.image_union]

theorem mixedSelectedStarts_shiftMixedMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (a : ℕ) (M : Finset (MixedMark B)) :
    mixedSelectedStarts (shiftMixedMarks a M) =
      shiftStarts a (mixedSelectedStarts M) := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨z, hz, hzi⟩
    rcases Finset.mem_image.mp hz with ⟨y, hy, hyz⟩
    apply Finset.mem_image.mpr
    refine ⟨y.2, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    have hsnd := congrArg Prod.snd hyz
    exact hsnd.trans hzi
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
    rcases Finset.mem_image.mp hj with ⟨y, hy, hyj⟩
    apply Finset.mem_image.mpr
    refine ⟨(y.1, a + y.2), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · have hsnd : y.2 = j := hyj
      simpa [hsnd] using hji

def mixedLocalFactorSequenceSelected
    {m d : ℕ} {B : Finset (Pattern m)} :
    List (MixedLocalFactor B d) → Finset ℕ
  | [] => ∅
  | F :: Fs =>
      F.selected ∪ shiftStarts F.length
        (mixedLocalFactorSequenceSelected Fs)

theorem mixedSelectedStarts_mixedLocalFactorSequenceMarksRec
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedSelectedStarts (mixedLocalFactorSequenceMarksRec Fs) =
      mixedLocalFactorSequenceSelected Fs := by
  induction Fs with
  | nil => simp [mixedLocalFactorSequenceMarksRec,
      mixedLocalFactorSequenceSelected, mixedSelectedStarts]
  | cons F Fs ih =>
      simp only [mixedLocalFactorSequenceMarksRec,
        mixedLocalFactorSequenceSelected]
      rw [mixedSelectedStarts_union,
        mixedSelectedStarts_shiftMixedMarks, ih]
      rfl

theorem mixedSelectedStarts_mixedLocalFactorSequenceMarks
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedSelectedStarts (mixedLocalFactorSequenceMarks Fs) =
      mixedLocalFactorSequenceSelected Fs := by
  rw [mixedLocalFactorSequenceMarks_eq_rec]
  exact mixedSelectedStarts_mixedLocalFactorSequenceMarksRec Fs

@[simp] theorem mixedMarkedWordOfLocalFactorSequence_selectedStarts
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedSelectedStarts (mixedMarkedWordOfLocalFactorSequence Fs).marks =
      mixedLocalFactorSequenceSelected Fs := by
  exact mixedSelectedStarts_mixedLocalFactorSequenceMarks Fs

end

section

/-! ### Identifying the factor of each mark -/

def mixedLocalFactorOffsetNat
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : ℕ) : ℕ :=
  ((Fs.take k).map MixedLocalFactor.length).sum

theorem mixedLocalFactorOffsetNat_zero
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedLocalFactorOffsetNat Fs 0 = 0 := rfl

theorem mixedLocalFactorOffsetNat_succ_cons
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) (Fs : List (MixedLocalFactor B d))
    (k : ℕ) :
    mixedLocalFactorOffsetNat (F :: Fs) (k + 1) =
      F.length + mixedLocalFactorOffsetNat Fs k := by
  simp [mixedLocalFactorOffsetNat, List.take_succ_cons]

theorem mixedLocalFactorOffsetNat_next
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : ℕ) (hk : k < Fs.length) :
    mixedLocalFactorOffsetNat Fs (k + 1) =
      mixedLocalFactorOffsetNat Fs k + Fs[k].length := by
  induction Fs generalizing k with
  | nil => simp at hk
  | cons F Fs ih =>
      cases k with
      | zero => simp [mixedLocalFactorOffsetNat]
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
          simp only [mixedLocalFactorOffsetNat_succ_cons,
            List.getElem_cons_succ]
          rw [ih k hk]
          omega

theorem mixedLocalFactorOffsetNat_monotone
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {k l : ℕ} (hkl : k ≤ l) :
    mixedLocalFactorOffsetNat Fs k ≤ mixedLocalFactorOffsetNat Fs l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_refl _
  | succ l hkl ih =>
      by_cases hl : l < Fs.length
      · rw [mixedLocalFactorOffsetNat_next Fs l hl]
        omega
      · have htake : Fs.take (l + 1) = Fs.take l := by
          rw [List.take_of_length_le (by omega)]
          rw [List.take_of_length_le (Nat.le_of_not_gt hl)]
        simpa [mixedLocalFactorOffsetNat, htake] using ih

theorem mixedLocalFactorOffsetNat_factor_end_le_later
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {k l : ℕ}
    (hk : k < Fs.length) (hkl : k < l) :
    mixedLocalFactorOffsetNat Fs k + Fs[k].length ≤
      mixedLocalFactorOffsetNat Fs l := by
  rw [← mixedLocalFactorOffsetNat_next Fs k hk]
  exact mixedLocalFactorOffsetNat_monotone Fs (by omega)

theorem mixedIndexed_distinct_factor_marks_separated
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {k l : ℕ}
    (hk : k < Fs.length) (hl : l < Fs.length) (hkl : k < l)
    {i j : ℕ} (hi : i ∈ Fs[k].selected) (_hj : j ∈ Fs[l].selected) :
    mixedLocalFactorOffsetNat Fs k + i + m ≤
      mixedLocalFactorOffsetNat Fs l + j := by
  have hibound := Fs[k].selected_bound hi
  have hend := mixedLocalFactorOffsetNat_factor_end_le_later Fs hk hkl
  omega

theorem mixedIndexed_distinct_factor_windows_disjoint
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {k l : ℕ}
    (hk : k < Fs.length) (hl : l < Fs.length) (hkl : k < l)
    {i j : ℕ} (hi : i ∈ Fs[k].selected) (hj : j ∈ Fs[l].selected) :
    ¬ WindowsOverlap m
      (mixedLocalFactorOffsetNat Fs k + i)
      (mixedLocalFactorOffsetNat Fs l + j) := by
  have hsep := mixedIndexed_distinct_factor_marks_separated Fs
    hk hl hkl hi hj
  have horder : mixedLocalFactorOffsetNat Fs k + i ≤
      mixedLocalFactorOffsetNat Fs l + j := by omega
  rw [windowsOverlap_iff_gap horder]
  omega

theorem mem_mixedLocalFactorSequenceSelected_indexed_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (x : ℕ) :
    x ∈ mixedLocalFactorSequenceSelected Fs ↔
      ∃ (k : ℕ) (hk : k < Fs.length) (i : ℕ),
        i ∈ Fs[k].selected ∧
          x = mixedLocalFactorOffsetNat Fs k + i := by
  induction Fs generalizing x with
  | nil => simp [mixedLocalFactorSequenceSelected]
  | cons F Fs ih =>
      constructor
      · intro hx
        simp only [mixedLocalFactorSequenceSelected,
          Finset.mem_union] at hx
        rcases hx with hx | hx
        · refine ⟨0, by simp, x, ?_, ?_⟩
          · simpa using hx
          · simp [mixedLocalFactorOffsetNat]
        · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
          rcases (ih y).mp hy with ⟨k, hk, i, hi, hyi⟩
          refine ⟨k + 1, by simp; omega, i, ?_, ?_⟩
          · simpa using hi
          · rw [mixedLocalFactorOffsetNat_succ_cons]
            omega
      · rintro ⟨k, hk, i, hi, hxi⟩
        cases k with
        | zero =>
            apply Finset.mem_union.mpr
            left
            have hxi0 : x = i := by
              simpa [mixedLocalFactorOffsetNat] using hxi
            simpa [hxi0] using hi
        | succ k =>
            have hk' : k < Fs.length := by simpa using hk
            have hi' : i ∈ Fs[k].selected := by simpa using hi
            have hy : mixedLocalFactorOffsetNat Fs k + i ∈
                mixedLocalFactorSequenceSelected Fs :=
              (ih _).mpr ⟨k, hk', i, hi', rfl⟩
            apply Finset.mem_union.mpr
            right
            apply Finset.mem_image.mpr
            refine ⟨mixedLocalFactorOffsetNat Fs k + i, hy, ?_⟩
            rw [mixedLocalFactorOffsetNat_succ_cons] at hxi
            omega

/-- Exact indexed membership of the full pattern-labelled global mark set. -/
theorem mem_mixedLocalFactorSequenceMarks_indexed_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (z : MixedMark B) :
    z ∈ mixedLocalFactorSequenceMarks Fs ↔
      ∃ (k : ℕ) (hk : k < Fs.length) (y : MixedMark B),
        y ∈ Fs[k].marks ∧
          z = (y.1, mixedLocalFactorOffsetNat Fs k + y.2) := by
  rw [mixedLocalFactorSequenceMarks_eq_rec]
  induction Fs generalizing z with
  | nil => simp [mixedLocalFactorSequenceMarksRec]
  | cons F Fs ih =>
      constructor
      · intro hz
        simp only [mixedLocalFactorSequenceMarksRec,
          Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact ⟨0, by simp, z, by simpa using hz, by
            simp [mixedLocalFactorOffsetNat]⟩
        · rcases Finset.mem_image.mp hz with ⟨u, hu, huz⟩
          rcases (ih u).mp hu with ⟨k, hk, y, hy, huy⟩
          refine ⟨k + 1, by simp; omega, y, by simpa using hy, ?_⟩
          apply Prod.ext
          · have hfirst := congrArg Prod.fst huz
            simpa [huy] using hfirst.symm
          · have hsecond := congrArg Prod.snd huz
            rw [mixedLocalFactorOffsetNat_succ_cons]
            simpa [huy, Nat.add_assoc] using hsecond.symm
      · rintro ⟨k, hk, y, hy, hzy⟩
        simp only [mixedLocalFactorSequenceMarksRec,
          Finset.mem_union]
        cases k with
        | zero =>
            left
            have hzy' : z = y := by
              simpa [mixedLocalFactorOffsetNat] using hzy
            simpa [hzy'] using hy
        | succ k =>
            right
            have hk' : k < Fs.length := by simpa using hk
            have hy' : y ∈ Fs[k].marks := by simpa using hy
            let u : MixedMark B :=
              (y.1, mixedLocalFactorOffsetNat Fs k + y.2)
            apply Finset.mem_image.mpr
            refine ⟨u, (ih u).mpr ⟨k, hk', y, hy', rfl⟩, ?_⟩
            apply Prod.ext
            · simpa [u] using congrArg Prod.fst hzy.symm
            · rw [mixedLocalFactorOffsetNat_succ_cons] at hzy
              simpa [u, Nat.add_assoc] using congrArg Prod.snd hzy.symm

end

section

/-! ### Paths stay within one factor -/

def MixedLocalFactorOwner
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k x : ℕ) : Prop :=
  ∃ (hk : k < Fs.length) (i : ℕ),
    i ∈ Fs[k].selected ∧
      x = mixedLocalFactorOffsetNat Fs k + i

theorem mem_mixedLocalFactorSequenceSelected_iff_owner
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (x : ℕ) :
    x ∈ mixedLocalFactorSequenceSelected Fs ↔
      ∃ k, MixedLocalFactorOwner Fs k x := by
  rw [mem_mixedLocalFactorSequenceSelected_indexed_iff]
  constructor
  · rintro ⟨k, hk, i, hi, hxi⟩
    exact ⟨k, hk, i, hi, hxi⟩
  · rintro ⟨k, hk, i, hi, hxi⟩
    exact ⟨k, hk, i, hi, hxi⟩

theorem mixedWindowsOverlap_symm
    {m i j : ℕ} (h : WindowsOverlap m i j) :
    WindowsOverlap m j i := by
  rcases h with ⟨p, hip, hjp⟩
  exact ⟨p, hjp, hip⟩

theorem mixedSelectedLink_owner_same_factor
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {x y k l : ℕ}
    (hk : MixedLocalFactorOwner Fs k x)
    (hl : MixedLocalFactorOwner Fs l y)
    (hlink : SelectedOverlapLink m
      (mixedLocalFactorSequenceSelected Fs) x y) : k = l := by
  rcases hk with ⟨hk, i, hi, rfl⟩
  rcases hl with ⟨hl, j, hj, rfl⟩
  rcases hlink with ⟨_, _, hover⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hlk
  · exact mixedIndexed_distinct_factor_windows_disjoint Fs
      hk hl hkl hi hj hover
  · exact mixedIndexed_distinct_factor_windows_disjoint Fs
      hl hk hlk hj hi (mixedWindowsOverlap_symm hover)

theorem mixedSelectedStartConnected_owner_stable
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) {x y k : ℕ}
    (hx : MixedLocalFactorOwner Fs k x)
    (hxy : SelectedStartConnected m
      (mixedLocalFactorSequenceSelected Fs) x y) :
    MixedLocalFactorOwner Fs k y := by
  induction hxy with
  | refl => exact hx
  | @tail b c hpath hlink ih =>
      have hy : c ∈ mixedLocalFactorSequenceSelected Fs := hlink.2.1
      rcases (mem_mixedLocalFactorSequenceSelected_iff_owner Fs c).mp hy with
        ⟨l, hl⟩
      have hkl := mixedSelectedLink_owner_same_factor Fs ih hl hlink
      simpa [hkl] using hl

theorem mixedLocalFactorOwner_unique
    {m d : ℕ} {B : Finset (Pattern m)}
    (hm : 0 < m) (Fs : List (MixedLocalFactor B d)) {k l x : ℕ}
    (hk : MixedLocalFactorOwner Fs k x)
    (hl : MixedLocalFactorOwner Fs l x) : k = l := by
  have hx : x ∈ mixedLocalFactorSequenceSelected Fs :=
    (mem_mixedLocalFactorSequenceSelected_iff_owner Fs x).mpr ⟨k, hk⟩
  exact mixedSelectedLink_owner_same_factor Fs hk hl
    ⟨hx, hx, x, ⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩

def mixedIndexedFactorStarts
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) : Finset ℕ :=
  shiftStarts (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val].selected

theorem mem_mixedIndexedFactorStarts_iff_owner
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) (x : ℕ) :
    x ∈ mixedIndexedFactorStarts Fs k ↔
      MixedLocalFactorOwner Fs k.val x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    exact ⟨k.isLt, i, hi, hix.symm⟩
  · rintro ⟨hk, i, hi, hxi⟩
    exact Finset.mem_image.mpr ⟨i, hi, hxi.symm⟩

theorem mixedIndexedFactorStarts_subset
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    mixedIndexedFactorStarts Fs k ⊆
      mixedLocalFactorSequenceSelected Fs := by
  intro x hx
  exact (mem_mixedLocalFactorSequenceSelected_iff_owner Fs x).mpr
    ⟨k.val, (mem_mixedIndexedFactorStarts_iff_owner Fs k x).mp hx⟩

theorem mixedSelectedStartConnected_mono
    {m x y : ℕ} {S T : Finset ℕ} (hST : S ⊆ T)
    (hxy : SelectedStartConnected m S x y) :
    SelectedStartConnected m T x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hlink ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hST hlink.1, hST hlink.2.1, hlink.2.2⟩

theorem mixedLocalFactor_selected_pairwise_connected
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) {i j : ℕ}
    (hi : i ∈ F.selected) (hj : j ∈ F.selected) :
    SelectedStartConnected m F.selected i j := by
  cases F with
  | singleton a =>
      simp [MixedLocalFactor.selected, MixedLocalFactor.marks,
        mixedSelectedStarts] at hi
  | cluster N M hS w hocc =>
      exact Relation.ReflTransGen.trans
        (selectedStartConnected_symm
          (clusterStarts_connected_from_first hS i hi))
        (clusterStarts_connected_from_first hS j hj)

theorem mixedIndexedFactorStarts_pairwise_connected
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    {x y : ℕ} (hx : x ∈ mixedIndexedFactorStarts Fs k)
    (hy : y ∈ mixedIndexedFactorStarts Fs k) :
    SelectedStartConnected m (mixedIndexedFactorStarts Fs k) x y := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  exact selectedStartConnected_shift
    (mixedLocalFactorOffsetNat Fs k.val)
    (mixedLocalFactor_selected_pairwise_connected Fs[k.val] hi hj)

theorem mixedStartComponent_eq_indexedFactorStarts
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) {x : ℕ}
    (hx : x ∈ mixedIndexedFactorStarts Fs k) :
    startComponent m (mixedLocalFactorSequenceSelected Fs) x =
      mixedIndexedFactorStarts Fs k := by
  ext y
  constructor
  · intro hy
    exact (mem_mixedIndexedFactorStarts_iff_owner Fs k y).mpr
      (mixedSelectedStartConnected_owner_stable Fs
        ((mem_mixedIndexedFactorStarts_iff_owner Fs k x).mp hx)
        (mem_startComponent_iff.mp hy).2)
  · intro hy
    exact mem_startComponent_iff.mpr
      ⟨mixedIndexedFactorStarts_subset Fs k hy,
        mixedSelectedStartConnected_mono
          (mixedIndexedFactorStarts_subset Fs k)
          (mixedIndexedFactorStarts_pairwise_connected Fs k hx hy)⟩

theorem selectedComponents_mixedLocalSequence_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (C : Finset ℕ) :
    C ∈ selectedComponents m (mixedLocalFactorSequenceSelected Fs) ↔
      ∃ k : Fin Fs.length, (mixedIndexedFactorStarts Fs k).Nonempty ∧
        C = mixedIndexedFactorStarts Fs k := by
  constructor
  · intro hC
    rcases mem_selectedComponents_iff.mp hC with ⟨x, hx, rfl⟩
    rcases (mem_mixedLocalFactorSequenceSelected_iff_owner Fs x).mp hx with
      ⟨k, hk, i, hi, hxi⟩
    let pos : Fin Fs.length := ⟨k, hk⟩
    have hxpos : x ∈ mixedIndexedFactorStarts Fs pos :=
      (mem_mixedIndexedFactorStarts_iff_owner Fs pos x).mpr
        ⟨hk, i, hi, hxi⟩
    exact ⟨pos, ⟨x, hxpos⟩,
      mixedStartComponent_eq_indexedFactorStarts Fs pos hxpos⟩
  · rintro ⟨k, ⟨x, hx⟩, rfl⟩
    exact mem_selectedComponents_iff.mpr
      ⟨x, mixedIndexedFactorStarts_subset Fs k hx,
        (mixedStartComponent_eq_indexedFactorStarts Fs k hx).symm⟩

theorem mixedIndexedFactorStarts_disjoint
    {m d : ℕ} {B : Finset (Pattern m)}
    (hm : 0 < m) (Fs : List (MixedLocalFactor B d))
    {k l : Fin Fs.length}
    (hkl : k ≠ l) :
    Disjoint (mixedIndexedFactorStarts Fs k)
      (mixedIndexedFactorStarts Fs l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hkl (Fin.ext (mixedLocalFactorOwner_unique hm Fs
    ((mem_mixedIndexedFactorStarts_iff_owner Fs k x).mp hx)
    ((mem_mixedIndexedFactorStarts_iff_owner Fs l x).mp hy)))

theorem shiftMixedMarks_injective
    {m : ℕ} {B : Finset (Pattern m)} (a : ℕ) :
    Function.Injective (shiftMixedMarks (B := B) a) := by
  intro M N hMN
  unfold shiftMixedMarks at hMN
  exact Finset.image_injective (fun (x y : MixedMark B) hxy => by
        injection hxy with hfirst hsecond
        exact Prod.ext hfirst (Nat.add_left_cancel hsecond)) hMN

/-- Restricting the reconstructed full mark finset to one canonical indexed
component returns exactly that factor's pattern-labelled marks, shifted by its
physical cumulative offset. -/
theorem mixedMarksOverStarts_sequence_indexed_eq_shift
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    mixedMarksOverStarts (mixedLocalFactorSequenceMarks Fs)
        (mixedIndexedFactorStarts Fs k) =
      shiftMixedMarks (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val].marks := by
  classical
  ext z
  constructor
  · intro hz
    have hzData := (mem_mixedMarksOverStarts_iff
      (mixedLocalFactorSequenceMarks Fs)
      (mixedIndexedFactorStarts Fs k) z).mp hz
    rcases (mem_mixedLocalFactorSequenceMarks_indexed_iff Fs z).mp
        hzData.1 with ⟨l, hl, y, hy, hzy⟩
    have hySelected : y.2 ∈ Fs[l].selected :=
      Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hzOwnerL : MixedLocalFactorOwner Fs l z.2 := by
      refine ⟨hl, y.2, hySelected, ?_⟩
      exact congrArg Prod.snd hzy
    have hzOwnerK : MixedLocalFactorOwner Fs k.val z.2 :=
      (mem_mixedIndexedFactorStarts_iff_owner Fs k z.2).mp hzData.2
    have hlk := mixedLocalFactorOwner_unique hm Fs hzOwnerL hzOwnerK
    subst l
    exact Finset.mem_image.mpr ⟨y, hy, hzy.symm⟩
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, hyz⟩
    apply (mem_mixedMarksOverStarts_iff
      (mixedLocalFactorSequenceMarks Fs)
      (mixedIndexedFactorStarts Fs k) z).mpr
    constructor
    · apply (mem_mixedLocalFactorSequenceMarks_indexed_iff Fs z).mpr
      exact ⟨k.val, k.isLt, y, hy, hyz.symm⟩
    · apply Finset.mem_image.mpr
      refine ⟨y.2, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
      exact congrArg Prod.snd hyz

end

section

/-! ### Intervals of concatenated factors -/

def mixedLocalFactorGeometryAt
    {m d : ℕ} {B : Finset (Pattern m)}
    (offset : ℕ) (F : MixedLocalFactor B d) : GeometryPiece :=
  match F with
  | .singleton _ => ⟨offset, offset + 1, ∅, true⟩
  | .cluster N marks _ _ _ =>
      ⟨offset, offset + N,
        shiftStarts offset (mixedSelectedStarts marks), false⟩

@[simp] theorem mixedLocalFactorGeometryAt_start
    {m d : ℕ} {B : Finset (Pattern m)}
    (offset : ℕ) (F : MixedLocalFactor B d) :
    (mixedLocalFactorGeometryAt offset F).start = offset := by
  cases F <;> rfl

@[simp] theorem mixedLocalFactorGeometryAt_stop
    {m d : ℕ} {B : Finset (Pattern m)}
    (offset : ℕ) (F : MixedLocalFactor B d) :
    (mixedLocalFactorGeometryAt offset F).stop = offset + F.length := by
  cases F <;> rfl

@[simp] theorem mixedLocalFactorGeometryAt_length
    {m d : ℕ} {B : Finset (Pattern m)}
    (offset : ℕ) (F : MixedLocalFactor B d) :
    (mixedLocalFactorGeometryAt offset F).stop -
        (mixedLocalFactorGeometryAt offset F).start = F.length := by
  simp

@[simp] theorem mixedLocalFactorGeometryAt_selectedStarts
    {m d : ℕ} {B : Finset (Pattern m)}
    (offset : ℕ) (F : MixedLocalFactor B d) :
    (mixedLocalFactorGeometryAt offset F).selectedStarts =
      shiftStarts offset F.selected := by
  cases F <;> rfl

theorem mixedLocalFactorPackedWord_lengths
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    (Fs.map MixedLocalFactor.packedWord).map Sigma.fst =
      Fs.map MixedLocalFactor.length := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
      change F.length ::
          (Fs.map MixedLocalFactor.packedWord).map Sigma.fst =
        F.length :: Fs.map MixedLocalFactor.length
      exact congrArg (List.cons F.length) ih

theorem mixedLocalFactorSequenceFold_length
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    (mixedLocalFactorSequenceFold Fs).1 =
      (Fs.map MixedLocalFactor.length).sum := by
  unfold mixedLocalFactorSequenceFold
  rw [packedFold_length]
  exact congrArg List.sum (mixedLocalFactorPackedWord_lengths Fs)

theorem mixedIndexedFactorStarts_min_eq_offset
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (hzero : 0 ∈ Fs[k.val].selected) :
    (mixedIndexedFactorStarts Fs k).min'
      (shiftStarts_nonempty ⟨0, hzero⟩) =
        mixedLocalFactorOffsetNat Fs k.val := by
  exact shiftStarts_min_eq_offset hzero

/-- A mixed cluster factor is exactly one canonical selected component at its
true half-open physical interval. -/
theorem mixedIndexed_cluster_factor_geometry_exact
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (hselected : Fs[k.val].selected.Nonempty) :
    ∃ C : {C : Finset ℕ //
        C ∈ selectedComponents m (mixedLocalFactorSequenceSelected Fs)},
      C.val = mixedIndexedFactorStarts Fs k ∧
      componentGeometryPiece m C =
        mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] := by
  cases hfactor : Fs[k.val] with
  | singleton letter =>
      simp [MixedLocalFactor.selected, MixedLocalFactor.marks,
        mixedSelectedStarts, hfactor] at hselected
  | cluster N marks hstarts word hocc =>
      have hzero : 0 ∈ Fs[k.val].selected := by
        simpa [MixedLocalFactor.selected, hfactor] using! hstarts.2.1
      have hnonempty : (mixedIndexedFactorStarts Fs k).Nonempty :=
        shiftStarts_nonempty ⟨0, hzero⟩
      have hcomponent : mixedIndexedFactorStarts Fs k ∈
          selectedComponents m (mixedLocalFactorSequenceSelected Fs) :=
        (selectedComponents_mixedLocalSequence_iff Fs
          (mixedIndexedFactorStarts Fs k)).mpr ⟨k, hnonempty, rfl⟩
      let C : {C : Finset ℕ //
          C ∈ selectedComponents m (mixedLocalFactorSequenceSelected Fs)} :=
        ⟨mixedIndexedFactorStarts Fs k, hcomponent⟩
      refine ⟨C, rfl, ?_⟩
      have hmin : C.val.min' (selectedComponent_nonempty C.property) =
          mixedLocalFactorOffsetNat Fs k.val :=
        mixedIndexedFactorStarts_min_eq_offset Fs k hzero
      have hmax : C.val.max' (selectedComponent_nonempty C.property) =
          mixedLocalFactorOffsetNat Fs k.val + (N - m) := by
        apply (Finset.max'_eq_iff
          (s := C.val)
          (H := selectedComponent_nonempty C.property)
          (mixedLocalFactorOffsetNat Fs k.val + (N - m))).2
        constructor
        · exact Finset.mem_image.mpr
            ⟨N - m, by
              simpa [MixedLocalFactor.selected, hfactor] using!
                hstarts.2.2.1, rfl⟩
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
          have hibound := hstarts.2.2.2.1 i
            (by simpa [MixedLocalFactor.selected, hfactor] using! hi)
          omega
      have hstop : C.val.max' (selectedComponent_nonempty C.property) + m =
          mixedLocalFactorOffsetNat Fs k.val + N := by
        rw [hmax]
        have hmn : m ≤ N := hstarts.1
        omega
      have hCstarts : C.val = shiftStarts
          (mixedLocalFactorOffsetNat Fs k.val)
          (mixedSelectedStarts marks) := by
        simp [C, mixedIndexedFactorStarts, hfactor,
          MixedLocalFactor.selected, MixedLocalFactor.marks]
      simp only [componentGeometryPiece, mixedLocalFactorGeometryAt]
      rw [hmin, hstop, hCstarts]

theorem mixedLocalFactorOffsetNat_at_length
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    mixedLocalFactorOffsetNat Fs Fs.length =
      (Fs.map MixedLocalFactor.length).sum := by
  simp [mixedLocalFactorOffsetNat]

theorem mixedIndexed_factor_end_le_fold_length
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    mixedLocalFactorOffsetNat Fs k.val + Fs[k.val].length ≤
      (mixedLocalFactorSequenceFold Fs).1 := by
  rw [← mixedLocalFactorOffsetNat_next Fs k.val k.isLt]
  rw [mixedLocalFactorSequenceFold_length,
    ← mixedLocalFactorOffsetNat_at_length Fs]
  exact mixedLocalFactorOffsetNat_monotone Fs (by omega)

/-- The folded mixed host reads the original indexed dependent factor word at
the true cumulative physical offset. -/
theorem mixedLocalFactorSequenceFold_indexed_eval
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (q : Fin Fs[k.val].length) :
    (mixedLocalFactorSequenceFold Fs).2
        ⟨mixedLocalFactorOffsetNat Fs k.val + q.val, by
          have hend := mixedIndexed_factor_end_le_fold_length Fs k
          omega⟩ = Fs[k.val].word q := by
  have hdecomp : Fs = Fs.take k.val ++
      Fs[k.val] :: Fs.drop (k.val + 1) := by
    calc
      Fs = Fs.take k.val ++ Fs.drop k.val :=
        (List.take_append_drop k.val Fs).symm
      _ = Fs.take k.val ++ Fs[k.val] :: Fs.drop (k.val + 1) := by
        rw [List.cons_getElem_drop_succ (h := k.isLt)]
  have hmap : Fs.map MixedLocalFactor.packedWord =
      (Fs.take k.val).map MixedLocalFactor.packedWord ++
        Fs[k.val].packedWord ::
          (Fs.drop (k.val + 1)).map MixedLocalFactor.packedWord := by
    simpa only [List.map_append, List.map_cons] using
      congrArg (List.map MixedLocalFactor.packedWord) hdecomp
  let rhs : List (PackedWord d) :=
    (Fs.take k.val).map MixedLocalFactor.packedWord ++
      Fs[k.val].packedWord ::
        (Fs.drop (k.val + 1)).map MixedLocalFactor.packedWord
  have hu : mixedLocalFactorOffsetNat Fs k.val + q.val <
      (packedFold (Fs.map MixedLocalFactor.packedWord)).1 := by
    change mixedLocalFactorOffsetNat Fs k.val + q.val <
      (mixedLocalFactorSequenceFold Fs).1
    have hend := mixedIndexed_factor_end_le_fold_length Fs k
    omega
  have hv : mixedLocalFactorOffsetNat Fs k.val + q.val <
      (packedFold rhs).1 := by
    have hlen := congrArg
      (fun L : List (PackedWord d) => (packedFold L).1) hmap
    exact lt_of_lt_of_le hu hlen.le
  have htransport := packedFold_pointwise_of_eq hmap
    (mixedLocalFactorOffsetNat Fs k.val + q.val) hu hv
  have hprefix := packedFold_prefix_eval
    ((Fs.take k.val).map MixedLocalFactor.packedWord)
    Fs[k.val].packedWord
    ((Fs.drop (k.val + 1)).map MixedLocalFactor.packedWord) q
  have hpre :
      (List.map Sigma.fst
        ((Fs.take k.val).map MixedLocalFactor.packedWord)).sum =
        mixedLocalFactorOffsetNat Fs k.val := by
    exact congrArg List.sum
      (mixedLocalFactorPackedWord_lengths (Fs.take k.val))
  have hprefBound :
      (List.map Sigma.fst
        ((Fs.take k.val).map MixedLocalFactor.packedWord)).sum + q.val <
        (packedFold rhs).1 := by
    rw [hpre]
    exact hv
  let qi : Fin (packedFold rhs).1 :=
    ⟨(List.map Sigma.fst
      ((Fs.take k.val).map MixedLocalFactor.packedWord)).sum + q.val,
      hprefBound⟩
  have hprefixTyped : (packedFold rhs).2 qi = Fs[k.val].word q := by
    simpa only [rhs, qi, MixedLocalFactor.packedWord] using hprefix
  have hidx :
      (⟨mixedLocalFactorOffsetNat Fs k.val + q.val, hv⟩ :
        Fin (packedFold rhs).1) = qi := by
    apply Fin.ext
    dsimp [qi]
    rw [hpre]
  exact htransport.trans (hidx ▸ hprefixTyped)

theorem mixedIndexed_localFactorGeometry_slice_word
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (q : Fin Fs[k.val].length) :
    geometryPieceSlice (mixedLocalFactorSequenceFold Fs).2
        (mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val])
        (by
          rw [mixedLocalFactorGeometryAt_start,
            mixedLocalFactorGeometryAt_stop]
          exact Nat.lt_add_of_pos_right (Fs[k.val].length_pos hm))
        (by
          rw [mixedLocalFactorGeometryAt_stop]
          exact mixedIndexed_factor_end_le_fold_length Fs k)
        ⟨q.val, by
          rw [mixedLocalFactorGeometryAt_length]
          exact q.isLt⟩ = Fs[k.val].word q := by
  rw [geometryPieceSlice_letter]
  simpa using mixedLocalFactorSequenceFold_indexed_eval Fs k q

theorem mixedIndexed_singleton_position_uncovered
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (letter : Fin d) (hfactor : Fs[k.val] = .singleton letter)
    (p : Fin (mixedLocalFactorSequenceFold Fs).1)
    (hp : p.val = mixedLocalFactorOffsetNat Fs k.val) :
    p ∈ uncoveredPositions (mixedLocalFactorSequenceFold Fs).1 m
      (mixedLocalFactorSequenceSelected Fs) := by
  apply mem_uncoveredPositions_iff.mpr
  rintro ⟨x, hx, hxp, hpx⟩
  rcases (mem_mixedLocalFactorSequenceSelected_indexed_iff Fs x).mp hx with
    ⟨l, hl, j, hj, hxj⟩
  rcases lt_trichotomy l k.val with hlk | hlk | hlk
  · have hjbound := Fs[l].selected_bound hj
    have hend := mixedLocalFactorOffsetNat_factor_end_le_later Fs hl hlk
    rw [hp, hxj] at hpx
    omega
  · subst l
    simp [hfactor, MixedLocalFactor.selected, MixedLocalFactor.marks,
      mixedSelectedStarts] at hj
  · have hend := mixedLocalFactorOffsetNat_factor_end_le_later Fs k.isLt hlk
    have hlen : Fs[k.val].length = 1 := by
      simp [hfactor, MixedLocalFactor.length]
    rw [hp, hxj] at hxp
    omega

theorem mixedIndexed_singleton_factor_geometry_exact
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (letter : Fin d) (hfactor : Fs[k.val] = .singleton letter) :
    ∃ p : Fin (mixedLocalFactorSequenceFold Fs).1,
      p.val = mixedLocalFactorOffsetNat Fs k.val ∧
      p ∈ uncoveredPositions (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs) ∧
      singletonGeometryPiece p =
        mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] := by
  have hend := mixedIndexed_factor_end_le_fold_length Fs k
  have hlen : Fs[k.val].length = 1 := by
    simp [hfactor, MixedLocalFactor.length]
  have hpos := Fs[k.val].length_pos hm
  let p : Fin (mixedLocalFactorSequenceFold Fs).1 :=
    ⟨mixedLocalFactorOffsetNat Fs k.val, by omega⟩
  refine ⟨p, rfl, mixedIndexed_singleton_position_uncovered Fs k
    letter hfactor p rfl, ?_⟩
  simp [p, singletonGeometryPiece, mixedLocalFactorGeometryAt, hfactor]

theorem mixedIndexed_localFactorGeometry_mem_geometryPieces
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    mixedLocalFactorGeometryAt (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] ∈
      geometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs) := by
  cases hfactor : Fs[k.val] with
  | singleton letter =>
      rcases mixedIndexed_singleton_factor_geometry_exact hm Fs k letter
          hfactor with ⟨p, hpval, hpuncovered, hpgeom⟩
      have hpgeom' : singletonGeometryPiece p =
          mixedLocalFactorGeometryAt (mixedLocalFactorOffsetNat Fs k.val)
            (.singleton letter : MixedLocalFactor B d) := by
        simpa [hfactor] using hpgeom
      rw [← hpgeom']
      exact (mem_geometryPieces_iff _).mpr
        (Or.inl ⟨p, hpuncovered, rfl⟩)
  | cluster N marks hstarts word hocc =>
      have hselected : Fs[k.val].selected.Nonempty :=
        ⟨0, by simpa [MixedLocalFactor.selected, hfactor] using! hstarts.2.1⟩
      rcases mixedIndexed_cluster_factor_geometry_exact Fs k hselected with
        ⟨C, hCstarts, hCgeom⟩
      have hCgeom' : componentGeometryPiece m C =
          mixedLocalFactorGeometryAt (mixedLocalFactorOffsetNat Fs k.val)
            (.cluster N marks hstarts word hocc : MixedLocalFactor B d) := by
        simpa [hfactor] using hCgeom
      rw [← hCgeom']
      exact (mem_geometryPieces_iff _).mpr (Or.inr ⟨C, rfl⟩)

theorem mixedIndexed_localFactorGeometry_mem_orderedGeometryPieces
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    mixedLocalFactorGeometryAt (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] ∈
      orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs) := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  have hmem := mixedIndexed_localFactorGeometry_mem_geometryPieces hm Fs k
  have hmem' : mixedLocalFactorGeometryAt
      (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] ∈
      geometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedSelectedStarts W.marks) := by
    simpa [W] using hmem
  have hselected : mixedSelectedStarts W.marks =
      mixedLocalFactorSequenceSelected Fs :=
    mixedMarkedWordOfLocalFactorSequence_selectedStarts Fs
  simpa [hselected] using mixed_orderedGeometryPieces_complete W hm hmem'

end

section

/-! ### Physical ordering and exhaustion -/

/-- Every physical host coordinate belongs to one indexed mixed-factor
interval. -/
theorem exists_mixedIndexed_factor_interval
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (p : ℕ)
    (hp : p < (mixedLocalFactorSequenceFold Fs).1) :
    ∃ k : Fin Fs.length,
      mixedLocalFactorOffsetNat Fs k.val ≤ p ∧
      p < mixedLocalFactorOffsetNat Fs k.val + Fs[k.val].length := by
  induction Fs generalizing p with
  | nil =>
      simp [mixedLocalFactorSequenceFold, packedFold, emptyPackedWord] at hp
  | cons F Fs ih =>
      by_cases hhead : p < F.length
      · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
        · simp [mixedLocalFactorOffsetNat]
        · simpa [mixedLocalFactorOffsetNat] using hhead
      · have htail : p - F.length <
            (mixedLocalFactorSequenceFold Fs).1 := by
          rw [mixedLocalFactorSequenceFold_length] at hp ⊢
          simp only [List.map_cons, List.sum_cons] at hp
          omega
        rcases ih (p - F.length) htail with ⟨k, hklo, hkhi⟩
        let k' : Fin (F :: Fs).length := ⟨k.val + 1, by simp⟩
        refine ⟨k', ?_, ?_⟩
        · simp only [k', mixedLocalFactorOffsetNat_succ_cons]
          omega
        · simp only [k', mixedLocalFactorOffsetNat_succ_cons]
          change p < F.length + mixedLocalFactorOffsetNat Fs k.val +
            Fs[k.val].length
          omega

/-- Every physical point of a mixed cluster-factor interval is covered by one
of that factor's actual shifted selected windows in the global word. -/
theorem mixedIndexed_cluster_interval_selectedCover
    {m d N : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (marks : Finset (MixedMark B))
    (hstarts : ClusterStarts m N (mixedSelectedStarts marks))
    (word : Word N d)
    (hocc : ∀ z ∈ marks, OccurrenceAt z.1.1 word z.2)
    (hfactor : Fs[k.val] = .cluster N marks hstarts word hocc)
    {p : ℕ}
    (hplo : mixedLocalFactorOffsetNat Fs k.val ≤ p)
    (hphi : p < mixedLocalFactorOffsetNat Fs k.val + N) :
    SelectedCover m (mixedLocalFactorSequenceSelected Fs) p := by
  let q := p - mixedLocalFactorOffsetNat Fs k.val
  have hqN : q < N := by
    dsimp [q]
    omega
  rcases clusterStarts_covers_positions hstarts q hqN with
    ⟨i, hi, hiq, hqi⟩
  refine ⟨mixedLocalFactorOffsetNat Fs k.val + i, ?_, ?_, ?_⟩
  · apply mixedIndexedFactorStarts_subset Fs k
    exact Finset.mem_image.mpr
      ⟨i, by simpa [MixedLocalFactor.selected, hfactor] using! hi, rfl⟩
  · dsimp [q] at hiq
    omega
  · dsimp [q] at hqi
    omega

/-- Every canonical singleton/component geometry of the constructed mixed
marked word comes from one indexed source-factor geometry. -/
theorem mem_geometryPieces_iff_indexed_mixedLocalFactorGeometry
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (P : GeometryPiece) :
    P ∈ geometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs) ↔
      ∃ k : Fin Fs.length,
        P = mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] := by
  constructor
  · intro hP
    rcases (mem_geometryPieces_iff P).mp hP with
      ⟨p, hpuncovered, rfl⟩ | ⟨C, rfl⟩
    · rcases exists_mixedIndexed_factor_interval Fs p.val p.isLt with
        ⟨k, hklo, hkhi⟩
      cases hfactor : Fs[k.val] with
      | singleton letter =>
          have hlen : Fs[k.val].length = 1 := by
            simp [hfactor, MixedLocalFactor.length]
          have hpval : p.val = mixedLocalFactorOffsetNat Fs k.val := by
            omega
          refine ⟨k, ?_⟩
          simp [singletonGeometryPiece, mixedLocalFactorGeometryAt, hfactor,
            hpval]
      | cluster N marks hstarts word hocc =>
          have hcover : SelectedCover m
              (mixedLocalFactorSequenceSelected Fs) p.val :=
            mixedIndexed_cluster_interval_selectedCover Fs k marks hstarts
              word hocc hfactor hklo (by simpa [hfactor] using! hkhi)
          exact (mem_uncoveredPositions_iff.mp hpuncovered hcover).elim
    · rcases (selectedComponents_mixedLocalSequence_iff Fs C.val).mp
          C.property with ⟨k, hnonempty, hCeq⟩
      have hselected : Fs[k.val].selected.Nonempty := by
        rcases hnonempty with ⟨x, hx⟩
        rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
        exact ⟨i, hi⟩
      rcases mixedIndexed_cluster_factor_geometry_exact Fs k hselected with
        ⟨D, hDeq, hDgeom⟩
      have hCD : C = D := by
        apply Subtype.ext
        exact hCeq.trans hDeq.symm
      subst D
      exact ⟨k, hDgeom⟩
  · rintro ⟨k, rfl⟩
    exact mixedIndexed_localFactorGeometry_mem_geometryPieces hm Fs k

def indexedMixedLocalFactorGeometries
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) : List GeometryPiece :=
  List.ofFn fun k : Fin Fs.length =>
    mixedLocalFactorGeometryAt (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val]

theorem mem_indexedMixedLocalFactorGeometries_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) (P : GeometryPiece) :
    P ∈ indexedMixedLocalFactorGeometries Fs ↔
      ∃ k : Fin Fs.length,
        P = mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] := by
  simp [indexedMixedLocalFactorGeometries, List.mem_ofFn', eq_comm]

/-- Repeated equal mixed factors remain distinct because their physical starts
are determined by their list indices and every literal factor has positive
length. -/
theorem indexedMixedLocalFactorGeometry_injective
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) :
    Function.Injective (fun k : Fin Fs.length =>
      mixedLocalFactorGeometryAt
        (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val]) := by
  intro k l hgeom
  apply Fin.ext
  have hstart : mixedLocalFactorOffsetNat Fs k.val =
      mixedLocalFactorOffsetNat Fs l.val := by
    simpa only [mixedLocalFactorGeometryAt_start] using
      congrArg GeometryPiece.start hgeom
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hlk
  · have hend := mixedLocalFactorOffsetNat_factor_end_le_later Fs
      k.isLt hkl
    have hpos := Fs[k.val].length_pos hm
    omega
  · have hend := mixedLocalFactorOffsetNat_factor_end_le_later Fs
      l.isLt hlk
    have hpos := Fs[l.val].length_pos hm
    omega

theorem indexedMixedLocalFactorGeometries_nodup
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) :
    (indexedMixedLocalFactorGeometries Fs).Nodup := by
  exact List.nodup_ofFn_ofInjective
    (indexedMixedLocalFactorGeometry_injective hm Fs)

/-- Indexed mixed-factor geometries are already in physical left-to-right
order, independently of their pattern labels and values. -/
theorem indexedMixedLocalFactorGeometries_pairwise_start
    {m d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B d)) :
    (indexedMixedLocalFactorGeometries Fs).Pairwise
      (fun P Q => P.start ≤ Q.start) := by
  rw [indexedMixedLocalFactorGeometries, List.pairwise_ofFn]
  intro k l hkl
  simp only [mixedLocalFactorGeometryAt_start]
  exact mixedLocalFactorOffsetNat_monotone Fs (Nat.le_of_lt hkl)

theorem indexedMixedLocalFactorGeometries_perm_orderedGeometryPieces
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) :
    List.Perm (indexedMixedLocalFactorGeometries Fs)
      (orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs)) := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  have hleft := indexedMixedLocalFactorGeometries_nodup hm Fs
  have hright :
      (orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs)).Nodup := by
    simpa [W] using mixed_orderedGeometryPieces_nodup W
  apply (List.perm_ext_iff_of_nodup hleft hright).2
  intro P
  calc
    P ∈ indexedMixedLocalFactorGeometries Fs ↔
        ∃ k : Fin Fs.length,
          P = mixedLocalFactorGeometryAt
            (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] :=
      mem_indexedMixedLocalFactorGeometries_iff Fs P
    _ ↔ P ∈ geometryPieces (mixedLocalFactorSequenceFold Fs).1 m
          (mixedLocalFactorSequenceSelected Fs) :=
      (mem_geometryPieces_iff_indexed_mixedLocalFactorGeometry hm Fs P).symm
    _ ↔ P ∈ orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
          (mixedLocalFactorSequenceSelected Fs) := by
      simpa [W] using (mixed_orderedGeometryPieces_iff W hm P).symm

/-- Exact list equality: canonical mixed extraction reads the literal indexed
source factors in their original cumulative-offset order. -/
theorem indexedMixedLocalFactorGeometries_eq_orderedGeometryPieces
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) :
    indexedMixedLocalFactorGeometries Fs =
      orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs) := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  have hselected : mixedSelectedStarts W.marks =
      mixedLocalFactorSequenceSelected Fs := by
    simp [W]
  have hleft := indexedMixedLocalFactorGeometries_pairwise_start Fs
  have hright :
      (orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs)).Pairwise
          (fun P Q => P.start ≤ Q.start) := by
    have hstarts := orderedPieceStarts_pairwise
      (mixedLocalFactorSequenceFold Fs).1 m
        (mixedLocalFactorSequenceSelected Fs)
    have hmap := mixed_orderedGeometryPieces_start_map W
    rw [hselected] at hmap
    change (orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
      (mixedLocalFactorSequenceSelected Fs)).map GeometryPiece.start =
        orderedPieceStarts (mixedLocalFactorSequenceFold Fs).1 m
          (mixedLocalFactorSequenceSelected Fs) at hmap
    rw [← hmap] at hstarts
    simpa only [List.pairwise_map] using hstarts
  have hperm :=
    indexedMixedLocalFactorGeometries_perm_orderedGeometryPieces hm Fs
  apply List.Perm.eq_of_pairwise
    (le := fun P Q : GeometryPiece => P.start ≤ Q.start)
  · intro P Q hP hQ hPQ hQP
    apply mixed_geometryPieces_start_injective W hm
    · have hPgeom : P ∈ geometryPieces
          (mixedLocalFactorSequenceFold Fs).1 m
          (mixedLocalFactorSequenceSelected Fs) :=
        (mem_geometryPieces_iff_indexed_mixedLocalFactorGeometry hm Fs P).2
          ((mem_indexedMixedLocalFactorGeometries_iff Fs P).1 hP)
      simpa [hselected] using hPgeom
    · have hQgeom : Q ∈ geometryPieces
          (mixedLocalFactorSequenceFold Fs).1 m
          (mixedLocalFactorSequenceSelected Fs) :=
        orderedGeometryPieces_mem hQ
      simpa [hselected] using hQgeom
    · omega
  · exact hleft
  · exact hright
  · exact hperm

end

section

/-! ### The two factor maps are inverse -/

/-- Literal mixed factors are determined by their exact dependent packed word
and their complete `PatternMember B × ℕ` mark finset. -/
theorem MixedLocalFactor.eq_of_packedWord_eq_marks_eq
    {m d : ℕ} {B : Finset (Pattern m)}
    (F G : MixedLocalFactor B d)
    (hp : F.packedWord = G.packedWord)
    (hmarks : F.marks = G.marks) : F = G := by
  cases F with
  | singleton a =>
      cases G with
      | singleton b =>
          have hfun : (fun _ : Fin 1 => a) = (fun _ : Fin 1 => b) := by
            exact heq_iff_eq.mp (Sigma.ext_iff.mp hp).2
          have hab : a = b := congrFun hfun ⟨0, by omega⟩
          cases hab
          rfl
      | cluster N marks hstarts word hocc =>
          simp only [MixedLocalFactor.marks] at hmarks
          have hempty : marks = (∅ : Finset (MixedMark B)) := hmarks.symm
          have hz : 0 ∈ mixedSelectedStarts
              (∅ : Finset (MixedMark B)) := by
            simpa [hempty] using hstarts.2.1
          simp [mixedSelectedStarts] at hz
  | cluster N marks hstarts word hocc =>
      cases G with
      | singleton b =>
          simp only [MixedLocalFactor.marks] at hmarks
          have hz : 0 ∈ mixedSelectedStarts
              (∅ : Finset (MixedMark B)) := by
            simpa [hmarks] using hstarts.2.1
          simp [mixedSelectedStarts] at hz
      | cluster N' marks' hstarts' word' hocc' =>
          simp only [MixedLocalFactor.packedWord, MixedLocalFactor.length,
            MixedLocalFactor.word] at hp
          simp only [MixedLocalFactor.marks] at hmarks
          subst marks'
          cases hp
          rfl

/-- Global marks of a chosen canonical factor are exactly the host marks over
the physical selected starts of its geometry. -/
theorem mixedMarkedFactor_globalMarks_eq_geometry_marksOverStarts
    {m n d : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n d) (G : MixedMarkedFactor W) :
    G.globalMarks =
      mixedMarksOverStarts W.marks G.geometry.selectedStarts := by
  cases G with
  | singleton p hp =>
      simp [MixedMarkedFactor.globalMarks, MixedMarkedFactor.geometry,
        singletonGeometryPiece, mixedMarksOverStarts]
  | component C =>
      rfl

/-- The packed word read from an indexed canonical mixed geometry is exactly
the source factor's dependent literal word. -/
theorem mixedIndexed_mixedPiecePackedWord_eq
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length) :
    let W := mixedMarkedWordOfLocalFactorSequence Fs
    mixedPiecePackedWord W hm
        (mixedLocalFactorGeometryAt
          (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val])
        (by simpa [W] using
          mixedIndexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k) =
      Fs[k.val].packedWord := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  let P := mixedLocalFactorGeometryAt
    (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val]
  let hP : P ∈ orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
      (mixedSelectedStarts W.marks) := by
    simpa [W] using
      mixedIndexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k
  have hlen : (mixedPiecePackedWord W hm P hP).1 =
      Fs[k.val].packedWord.1 := by
    calc
      (mixedPiecePackedWord W hm P hP).1 = P.stop - P.start :=
        mixedPiecePackedWord_length W hm P hP
      _ = Fs[k.val].length := by simp [P]
      _ = Fs[k.val].packedWord.1 := rfl
  have hword : ∀ q : Fin (mixedPiecePackedWord W hm P hP).1,
      (mixedPiecePackedWord W hm P hP).2 q =
        Fs[k.val].packedWord.2
          ⟨q.val, by simpa [hlen] using q.isLt⟩ := by
    intro q
    have hletter := mixedPiecePackedWord_letter W hm P hP q
    let qF : Fin Fs[k.val].length :=
      ⟨q.val, by
        have hqPacked : q.val < Fs[k.val].packedWord.1 := by
          exact hlen ▸ q.isLt
        simpa [MixedLocalFactor.packedWord] using hqPacked⟩
    have hindexed := mixedIndexed_localFactorGeometry_slice_word hm Fs k qF
    rw [geometryPieceSlice_letter] at hindexed
    exact hletter.trans (by
      simpa [W, P, qF, MixedLocalFactor.packedWord] using! hindexed)
  exact packedWord_ext _ _ hlen hword

/-- A chosen mixed marked factor with the indexed source geometry decodes to
the original indexed literal factor, including every pattern-labelled mark. -/
theorem mixedLocalFactorOfMarkedFactor_eq_indexed
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) (k : Fin Fs.length)
    (G : MixedMarkedFactor (mixedMarkedWordOfLocalFactorSequence Fs))
    (hgeom : G.geometry = mixedLocalFactorGeometryAt
      (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val]) :
    mixedLocalFactorOfMarkedFactor
        (mixedMarkedWordOfLocalFactorSequence Fs) G = Fs[k.val] := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  have hGmem := mixedMarkedFactor_geometry_mem_ordered W hm G
  have hPmem : mixedLocalFactorGeometryAt
      (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val] ∈
      orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
        (mixedSelectedStarts W.marks) := by
    simpa [W] using
      mixedIndexed_localFactorGeometry_mem_orderedGeometryPieces hm Fs k
  have hpacked : (mixedLocalFactorOfMarkedFactor W G).packedWord =
      Fs[k.val].packedWord := by
    calc
      (mixedLocalFactorOfMarkedFactor W G).packedWord =
          mixedPiecePackedWord W hm G.geometry hGmem :=
        mixedLocalFactorOfMarkedFactor_packedWord W hm G
      _ = mixedPiecePackedWord W hm
          (mixedLocalFactorGeometryAt
            (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val]) hPmem :=
        mixedPiecePackedWord_congr W hm hGmem hPmem hgeom
      _ = Fs[k.val].packedWord :=
        mixedIndexed_mixedPiecePackedWord_eq hm Fs k
  have hshift : shiftMixedMarks (mixedLocalFactorOffsetNat Fs k.val)
        (mixedLocalFactorOfMarkedFactor W G).marks =
      shiftMixedMarks (mixedLocalFactorOffsetNat Fs k.val) Fs[k.val].marks := by
    calc
      shiftMixedMarks (mixedLocalFactorOffsetNat Fs k.val)
          (mixedLocalFactorOfMarkedFactor W G).marks =
        shiftMixedMarks G.geometry.start
          (mixedLocalFactorOfMarkedFactor W G).marks := by
            rw [hgeom, mixedLocalFactorGeometryAt_start]
      _ = G.globalMarks := mixedMarkedFactor_globalize_localMarks W G
      _ = mixedMarksOverStarts W.marks G.geometry.selectedStarts :=
        mixedMarkedFactor_globalMarks_eq_geometry_marksOverStarts W G
      _ = mixedMarksOverStarts W.marks
          (mixedIndexedFactorStarts Fs k) := by
            rw [hgeom, mixedLocalFactorGeometryAt_selectedStarts]
            rfl
      _ = shiftMixedMarks (mixedLocalFactorOffsetNat Fs k.val)
          Fs[k.val].marks := by
            simpa [W] using!
              mixedMarksOverStarts_sequence_indexed_eq_shift hm Fs k
  have hmarks : (mixedLocalFactorOfMarkedFactor W G).marks =
      Fs[k.val].marks :=
    shiftMixedMarks_injective (mixedLocalFactorOffsetNat Fs k.val) hshift
  exact MixedLocalFactor.eq_of_packedWord_eq_marks_eq _ _ hpacked hmarks

/-- True arbitrary-sequence inverse: construction followed by canonical mixed
factor extraction returns the original factor list exactly. -/
theorem orderedMixedLocalFactors_mixedMarkedWordOfLocalFactorSequence
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (Fs : List (MixedLocalFactor B d)) :
    orderedMixedLocalFactors (mixedMarkedWordOfLocalFactorSequence Fs) = Fs := by
  let W := mixedMarkedWordOfLocalFactorSequence Fs
  have hgeom := orderedMixedMarkedFactors_geometry_map W
  have hselected : mixedSelectedStarts W.marks =
      mixedLocalFactorSequenceSelected Fs := by
    simp [W]
  rw [hselected] at hgeom
  change (orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry =
    orderedGeometryPieces (mixedLocalFactorSequenceFold Fs).1 m
      (mixedLocalFactorSequenceSelected Fs) at hgeom
  have hordered :=
    indexedMixedLocalFactorGeometries_eq_orderedGeometryPieces hm Fs
  have hgeomIndexed :
      (orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry =
        indexedMixedLocalFactorGeometries Fs := hgeom.trans hordered.symm
  have hlenMarked : (orderedMixedMarkedFactors W).length = Fs.length := by
    have hlen := congrArg List.length hgeomIndexed
    simpa [indexedMixedLocalFactorGeometries] using hlen
  apply List.ext_getElem
  · simpa [orderedMixedLocalFactors, W] using hlenMarked
  · intro k hleft hright
    let i : Fin Fs.length := ⟨k, hright⟩
    have hkMarked : k < (orderedMixedMarkedFactors W).length := by
      rw [hlenMarked]
      exact hright
    have hkMap : k <
        ((orderedMixedMarkedFactors W).map MixedMarkedFactor.geometry).length := by
      simpa using hkMarked
    have hkIndexed : k < (indexedMixedLocalFactorGeometries Fs).length := by
      simpa [indexedMixedLocalFactorGeometries] using hright
    have hpointOpt := congrArg (fun L : List GeometryPiece => L[k]?)
      hgeomIndexed

    rw [List.getElem?_eq_getElem hkMap,
      List.getElem?_eq_getElem hkIndexed] at hpointOpt
    have hpoint := Option.some.inj hpointOpt
    have hgeomk :
        ((orderedMixedMarkedFactors W)[k]'hkMarked).geometry =
          mixedLocalFactorGeometryAt
            (mixedLocalFactorOffsetNat Fs k) Fs[k] := by
      simpa [indexedMixedLocalFactorGeometries, i] using hpoint
    simpa [orderedMixedLocalFactors, W] using
      mixedLocalFactorOfMarkedFactor_eq_indexed hm Fs i
        ((orderedMixedMarkedFactors W)[k]'hkMarked) hgeomk

end

section

/-! ## The first-factor recurrence -/

theorem mem_mixedFactorListImage_iff
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (Fs : List (MixedLocalFactor B d)) :
    Fs ∈ mixedFactorListImage (n := n) (d := d) B k r ↔
      ∃ q : {q // q ∈ mixedMarkedCoefficientSelections B n d k r},
        orderedMixedLocalFactors
          (mixedMarkedWordOfCoefficientSelection B k r q.1 q.2) = Fs := by
  classical
  simp [mixedFactorListImage]

/-- Every list in the fixed mixed coefficient image has the exact host
length. -/
theorem mixedFactorListImage_length
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    {Fs : List (MixedLocalFactor B d)}
    (hFs : Fs ∈ mixedFactorListImage (n := n) (d := d) B k r) :
    (mixedLocalFactorSequenceFold Fs).1 = n := by
  rcases (mem_mixedFactorListImage_iff B k r Fs).mp hFs with ⟨q, rfl⟩
  let W := mixedMarkedWordOfCoefficientSelection B k r q.1 q.2
  change (orderedMixedLocalFactorFold W).1 = n
  exact orderedMixedLocalFactorFold_length_eq_host W hm

/-- Exact intrinsic characterization of the complete mixed factor-list side.
The three coordinates are the literal folded length, every host-content
coordinate, and the complete pattern-indexed mark-count vector. -/
theorem mem_mixedFactorListImage_iff_spec
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (Fs : List (MixedLocalFactor B d)) :
    Fs ∈ mixedFactorListImage (n := n) (d := d) B k r ↔
      (mixedLocalFactorSequenceFold Fs).1 = n ∧
      (∀ j, content (mixedLocalFactorSequenceFold Fs).2 j = k j) ∧
      mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) = r := by
  constructor
  · intro hFs
    rcases (mem_mixedFactorListImage_iff B k r Fs).mp hFs with ⟨q, hq⟩
    let W := mixedMarkedWordOfCoefficientSelection B k r q.1 q.2
    have hdata :=
      (mem_mixedMarkedCoefficientSelections_iff B k r q.1).mp q.2
    have hN : (mixedLocalFactorSequenceFold Fs).1 = n :=
      mixedFactorListImage_length B hm k r hFs
    have hcontent : ∀ j,
        content (mixedLocalFactorSequenceFold Fs).2 j = k j := by
      intro j
      rw [← hq]
      change content (orderedMixedLocalFactorFold W).2 j = k j
      exact (content_eq_of_packed_word_transport
        (orderedMixedLocalFactorFold W) W.word
        (orderedMixedLocalFactorFold_length_eq_host W hm)
        (orderedMixedLocalFactorFold_host_word W hm) j).trans (hdata.1 j)
    have hcounts : mixedMarkCounts
        (mixedLocalFactorSequenceMarks Fs) = r := by
      rw [← hq]
      change mixedMarkCounts
        (mixedLocalFactorSequenceMarks (orderedMixedLocalFactors W)) = r
      rw [orderedMixedLocalFactorSequenceMarks_eq_marks W hm]
      exact hdata.2.2
    exact ⟨hN, hcontent, hcounts⟩
  · rintro ⟨hN, hcontent, hcounts⟩
    subst n
    let qpair : MixedMarkedSelectionPair B
        (mixedLocalFactorSequenceFold Fs).1 d :=
      ((mixedLocalFactorSequenceFold Fs).2,
        mixedLocalFactorSequenceMarks Fs)
    have hqpair : qpair ∈ mixedMarkedCoefficientSelections B
        (mixedLocalFactorSequenceFold Fs).1 d k r := by
      apply (mem_mixedMarkedCoefficientSelections_iff B k r qpair).mpr
      exact ⟨hcontent,
        mixedLocalFactorSequenceMarks_subset_occurrenceMarks Fs, hcounts⟩
    let q : {q // q ∈ mixedMarkedCoefficientSelections B
        (mixedLocalFactorSequenceFold Fs).1 d k r} := ⟨qpair, hqpair⟩
    apply (mem_mixedFactorListImage_iff B k r Fs).mpr
    refine ⟨q, ?_⟩
    have hW : mixedMarkedWordOfCoefficientSelection B k r q.1 q.2 =
        mixedMarkedWordOfLocalFactorSequence Fs := by
      rfl
    rw [hW]
    exact orderedMixedLocalFactors_mixedMarkedWordOfLocalFactorSequence hm Fs

theorem mixedMarkCounts_shiftMixedMarks
    {m : ℕ} {B : Finset (Pattern m)}
    (a : ℕ) (M : Finset (MixedMark B)) (τ : PatternMember B) :
    mixedMarkCounts (shiftMixedMarks a M) τ = mixedMarkCounts M τ := by
  classical
  unfold mixedMarkCounts shiftMixedMarks
  have hfilter :
      (M.image fun z => (z.1, a + z.2)).filter (fun z => z.1 = τ) =
        (M.filter fun z => z.1 = τ).image (fun z => (z.1, a + z.2)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hτ⟩
      exact ⟨y, ⟨hy, hτ⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hτ⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hτ⟩
  rw [hfilter]
  apply (Finset.card_image_iff).mpr
  intro x hx y hy hxy
  injection hxy with hfirst hsecond
  exact Prod.ext hfirst (Nat.add_left_cancel hsecond)

theorem mixedLocalFactor_marks_disjoint_shift
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (F : MixedLocalFactor B d) (Fs : List (MixedLocalFactor B d)) :
    Disjoint F.marks
      (shiftMixedMarks F.length (mixedLocalFactorSequenceMarks Fs)) := by
  apply Finset.disjoint_left.mpr
  intro z hzF hzTail
  have hzBound := (F.selected_occurs z hzF).1
  rcases Finset.mem_image.mp hzTail with ⟨y, hy, hyz⟩
  have hstart := congrArg Prod.snd hyz
  omega

theorem mixedMarkCounts_union_of_disjoint
    {m : ℕ} {B : Finset (Pattern m)}
    {M N : Finset (MixedMark B)} (hMN : Disjoint M N)
    (τ : PatternMember B) :
    mixedMarkCounts (M ∪ N) τ =
      mixedMarkCounts M τ + mixedMarkCounts N τ := by
  classical
  unfold mixedMarkCounts
  rw [Finset.filter_union]
  rw [Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hMN

theorem mixedMarkCounts_sequence_cons
    {m d : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (F : MixedLocalFactor B d) (Fs : List (MixedLocalFactor B d))
    (τ : PatternMember B) :
    mixedMarkCounts (mixedLocalFactorSequenceMarks (F :: Fs)) τ =
      mixedMarkCounts F.marks τ +
        mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ := by
  rw [mixedLocalFactorSequenceMarks_eq_rec,
    mixedLocalFactorSequenceMarksRec]
  rw [← mixedLocalFactorSequenceMarks_eq_rec Fs]
  rw [mixedMarkCounts_union_of_disjoint
    (mixedLocalFactor_marks_disjoint_shift hm F Fs)]
  rw [mixedMarkCounts_shiftMixedMarks]

/-- The empty factor sequence belongs exactly to the constant mixed
coefficient. -/
theorem nil_mem_mixedFactorListImage_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    ([] : List (MixedLocalFactor B d)) ∈
        mixedFactorListImage (n := n) (d := d) B k r ↔
      n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) := by
  rw [mem_mixedFactorListImage_iff_spec B hm k r]
  simp only [mixedLocalFactorSequenceFold, List.map_nil, packedFold,
    emptyPackedWord, mixedLocalFactorSequenceMarks,
    mixedLocalFactorSequenceMarksFrom, content]
  constructor
  · rintro ⟨hn, hk, hr⟩
    exact ⟨hn.symm, fun j => (hk j).symm, fun τ => congrFun hr τ |>.symm⟩
  · rintro ⟨hn, hk, hr⟩
    exact ⟨hn.symm, fun j => (hk j).symm, funext fun τ => (hr τ).symm⟩

/-- A nonempty coefficient list exposes the manuscript's literal first mixed
factor and its tail with exact additive length, content and full multidegree. -/
theorem mem_mixedFactorListImage_cons_iff
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (F : MixedLocalFactor B d) (Fs : List (MixedLocalFactor B d)) :
    F :: Fs ∈ mixedFactorListImage (n := n) (d := d) B k r ↔
      F.length + (mixedLocalFactorSequenceFold Fs).1 = n ∧
      (∀ j, content F.word j +
        content (mixedLocalFactorSequenceFold Fs).2 j = k j) ∧
      (∀ τ, mixedMarkCounts F.marks τ +
        mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ = r τ) := by
  rw [mem_mixedFactorListImage_iff_spec B hm k r]
  have hadd (j : Fin d) :
      content (mixedLocalFactorSequenceFold (F :: Fs)).2 j =
        content F.word j + content (mixedLocalFactorSequenceFold Fs).2 j :=
    content_appendWord F.word (mixedLocalFactorSequenceFold Fs).2 j

  have hcounts : mixedMarkCounts
      (mixedLocalFactorSequenceMarks (F :: Fs)) =
        fun τ => mixedMarkCounts F.marks τ +
          mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ := by
    funext τ
    exact mixedMarkCounts_sequence_cons hm F Fs τ
  rw [hcounts]
  simp only [hadd]
  constructor
  · rintro ⟨hN, hcontent, hmarks⟩
    exact ⟨hN, hcontent, fun τ => congrFun hmarks τ⟩
  · rintro ⟨hN, hcontent, hmarks⟩
    exact ⟨hN, hcontent, funext hmarks⟩

/-! ### The empty, singleton and cluster cases -/

/-- The empty-sequence part of one fixed mixed coefficient. -/
noncomputable def emptyMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedFactorListImage (n := n) (d := d) B k r).filter
    fun Fs => Fs = []

/-- Lists whose literal first mixed factor is a singleton letter. -/
def MixedSingletonHead {m d : ℕ} {B : Finset (Pattern m)} :
    List (MixedLocalFactor B d) → Prop
  | .singleton _ :: _ => True
  | _ => False

/-- Lists whose literal first mixed factor is a genuine mixed cluster. -/
def MixedClusterHead {m d : ℕ} {B : Finset (Pattern m)} :
    List (MixedLocalFactor B d) → Prop
  | .cluster _ _ _ _ _ :: _ => True
  | _ => False

noncomputable def singletonHeadMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedFactorListImage (n := n) (d := d) B k r).filter
    MixedSingletonHead

noncomputable def clusterHeadMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedFactorListImage (n := n) (d := d) B k r).filter
    MixedClusterHead

/-- Empty, singleton-headed and mixed-cluster-headed lists are the exact
three cases of the literal mixed local-factor sequence. -/
theorem mixedFactorListImage_three_way
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (Fs : List (MixedLocalFactor B d)) :
    Fs ∈ mixedFactorListImage (n := n) (d := d) B k r ↔
      Fs ∈ emptyMixedFactorLists (n := n) (d := d) B k r ∨
      Fs ∈ singletonHeadMixedFactorLists (n := n) (d := d) B k r ∨
      Fs ∈ clusterHeadMixedFactorLists (n := n) (d := d) B k r := by
  classical
  cases Fs with
  | nil => simp [emptyMixedFactorLists, singletonHeadMixedFactorLists,
      clusterHeadMixedFactorLists, MixedSingletonHead, MixedClusterHead]
  | cons F Fs =>
      cases F <;>
        simp [emptyMixedFactorLists, singletonHeadMixedFactorLists,
          clusterHeadMixedFactorLists, MixedSingletonHead, MixedClusterHead]

theorem emptyMixed_singletonHead_disjoint
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Disjoint (emptyMixedFactorLists (n := n) (d := d) B k r)
      (singletonHeadMixedFactorLists (n := n) (d := d) B k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hE hS
  have hnil := (Finset.mem_filter.mp hE).2
  subst Fs
  simp [singletonHeadMixedFactorLists, MixedSingletonHead] at hS

theorem emptyMixed_clusterHead_disjoint
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Disjoint (emptyMixedFactorLists (n := n) (d := d) B k r)
      (clusterHeadMixedFactorLists (n := n) (d := d) B k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hE hC
  have hnil := (Finset.mem_filter.mp hE).2
  subst Fs
  simp [clusterHeadMixedFactorLists, MixedClusterHead] at hC

theorem mixedSingletonHead_clusterHead_disjoint
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Disjoint (singletonHeadMixedFactorLists (n := n) (d := d) B k r)
      (clusterHeadMixedFactorLists (n := n) (d := d) B k r) := by
  classical
  rw [Finset.disjoint_left]
  intro Fs hS hC
  cases Fs with
  | nil => simp [singletonHeadMixedFactorLists, MixedSingletonHead] at hS
  | cons F Fs =>
      cases F <;>
        simp [singletonHeadMixedFactorLists, clusterHeadMixedFactorLists,
          MixedSingletonHead, MixedClusterHead] at hS hC

/-- The empty-list contribution is exactly the full mixed formal-series
constant term, including every coordinate of the pattern multidegree. -/
theorem card_emptyMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (emptyMixedFactorLists (n := n) (d := d) B k r).card =
      if n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) then 1 else 0 := by
  classical
  by_cases h0 : n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0)
  · have hnil : ([] : List (MixedLocalFactor B d)) ∈
        mixedFactorListImage (n := n) (d := d) B k r :=
      (nil_mem_mixedFactorListImage_iff B hm k r).mpr h0
    have hset : emptyMixedFactorLists (n := n) (d := d) B k r = {[]} := by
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
  · have hnil : ([] : List (MixedLocalFactor B d)) ∉
        mixedFactorListImage (n := n) (d := d) B k r := by
      intro hmem
      exact h0 ((nil_mem_mixedFactorListImage_iff B hm k r).mp hmem)
    have hset : emptyMixedFactorLists (n := n) (d := d) B k r = ∅ := by
      ext Fs
      constructor
      · intro hFs
        have hEq := (Finset.mem_filter.mp hFs).2
        subst Fs
        exact (hnil (Finset.mem_filter.mp hFs).1).elim
      · simp
    rw [hset]
    rw [ite_eq_right h0]
    simp

/-- Exact degreewise three-way skeleton for the mixed first-factor
recurrence.  The cluster-headed cardinal is still literal here; its
coefficient convolution is the next layer. -/
theorem jointMarkedCoefficient_three_way_recurrence
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) then 1 else 0) +
      (singletonHeadMixedFactorLists (n := n) (d := d) B k r).card +
      (clusterHeadMixedFactorLists (n := n) (d := d) B k r).card := by
  classical
  let E := emptyMixedFactorLists (n := n) (d := d) B k r
  let S := singletonHeadMixedFactorLists (n := n) (d := d) B k r
  let C := clusterHeadMixedFactorLists (n := n) (d := d) B k r
  have hES : Disjoint E S := emptyMixed_singletonHead_disjoint B k r
  have hEC : Disjoint E C := emptyMixed_clusterHead_disjoint B k r
  have hSC : Disjoint S C := mixedSingletonHead_clusterHead_disjoint B k r
  have hESC : Disjoint (E ∪ S) C := by
    rw [Finset.disjoint_left]
    intro Fs hESmem hCmem
    rcases Finset.mem_union.mp hESmem with hEmem | hSmem
    · exact (Finset.disjoint_left.mp hEC) hEmem hCmem
    · exact (Finset.disjoint_left.mp hSC) hSmem hCmem
  have hcover : (E ∪ S) ∪ C =
      mixedFactorListImage (n := n) (d := d) B k r := by
    ext Fs
    simp only [Finset.mem_union]
    simpa [E, S, C, or_assoc] using
      (mixedFactorListImage_three_way B k r Fs).symm
  calc
    jointMarkedCoefficient B n d k r =
        (mixedFactorListImage (n := n) (d := d) B k r).card :=
      (card_mixedFactorListImage B hm k r).symm
    _ = ((E ∪ S) ∪ C).card := congrArg Finset.card hcover.symm
    _ = (E ∪ S).card + C.card := Finset.card_union_of_disjoint hESC
    _ = (E.card + S.card) + C.card := by
      rw [Finset.card_union_of_disjoint hES]
    _ = (if n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0)
          then 1 else 0) + S.card + C.card := by
      rw [card_emptyMixedFactorLists B hm k r]

/-! ### The singleton contribution -/

theorem content_mixedSingletonFactor
    {m d : ℕ} {B : Finset (Pattern m)} (a j : Fin d) :
    content (MixedLocalFactor.singleton (B := B) a).word j =
      singletonContent a j := by
  classical
  change content (fun _ : Fin 1 => a) j = singletonContent a j
  by_cases hja : j = a
  · subst j
    simp [singletonContent, content]
  · have haj : a ≠ j := fun h => hja h.symm
    simp [singletonContent, content, hja, haj]

/-- A mixed singleton-headed list of total length n+1 is exactly a literal
letter followed by a tail with that one content coordinate removed and the
entire pattern-indexed mark vector unchanged. -/
theorem mixedSingleton_cons_mem_iff_tail
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (a : Fin d) (Fs : List (MixedLocalFactor B d)) :
    MixedLocalFactor.singleton a :: Fs ∈
        mixedFactorListImage (n := n + 1) (d := d) B k r ↔
      0 < k a ∧ Fs ∈ mixedFactorListImage (n := n) (d := d) B
        (removeSingletonContent k a) r := by
  rw [mem_mixedFactorListImage_cons_iff B hm k r]
  rw [mem_mixedFactorListImage_iff_spec B hm
    (removeSingletonContent k a) r]
  simp only [MixedLocalFactor.length, MixedLocalFactor.marks,
    mixedMarkCounts, Finset.filter_empty, Finset.card_empty, zero_add]
  constructor
  · rintro ⟨hN, hcontent, hmarks⟩
    have hNtail : (mixedLocalFactorSequenceFold Fs).1 = n := by omega
    have hcontent' : ∀ j,
        singletonContent a j +
          content (mixedLocalFactorSequenceFold Fs).2 j = k j := by
      intro j
      rw [← content_mixedSingletonFactor (B := B) a j]
      exact hcontent j
    have hsplit := (singletonContent_add_iff a
      (fun j => content (mixedLocalFactorSequenceFold Fs).2 j) k).mp hcontent'
    exact ⟨hsplit.1, hNtail, hsplit.2, funext hmarks⟩
  · rintro ⟨hka, hN, hcontent, hmarks⟩
    have hcontent' : ∀ j,
        singletonContent a j +
          content (mixedLocalFactorSequenceFold Fs).2 j = k j :=
      (singletonContent_add_iff a
        (fun j => content (mixedLocalFactorSequenceFold Fs).2 j) k).mpr
          ⟨hka, hcontent⟩
    refine ⟨by omega, ?_, fun τ => congrFun hmarks τ⟩
    intro j
    calc
      content (MixedLocalFactor.singleton (B := B) a).word j +
          content (mixedLocalFactorSequenceFold Fs).2 j =
          singletonContent a j +
            content (mixedLocalFactorSequenceFold Fs).2 j := by
              rw [content_mixedSingletonFactor (B := B) a j]
      _ = k j := hcontent' j

/-- Indexed singleton-tail carrier; the dependent index is the actual first
host letter. -/
noncomputable def mixedSingletonTailPairs
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (Σ _a : Fin d, List (MixedLocalFactor B d)) := by
  classical
  exact Finset.univ.sigma fun a =>
    if 0 < k a then
      mixedFactorListImage (n := n) (d := d) B
        (removeSingletonContent k a) r
    else ∅

def mixedSingletonPairToList
    {m d : ℕ} {B : Finset (Pattern m)} :
    (Σ _a : Fin d, List (MixedLocalFactor B d)) →
      List (MixedLocalFactor B d)
  | ⟨a, Fs⟩ => MixedLocalFactor.singleton a :: Fs

theorem mixedSingletonPairToList_injective
    {m d : ℕ} {B : Finset (Pattern m)} :
    Function.Injective
      (mixedSingletonPairToList (B := B) (d := d)) := by
  rintro ⟨a, Fs⟩ ⟨b, Gs⟩ h
  simp only [mixedSingletonPairToList] at h
  injection h with hab hFs
  injection hab with hab'
  subst b
  subst Gs
  rfl

noncomputable def mixedSingletonExpansionLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedSingletonTailPairs (n := n) B k r).image
    (mixedSingletonPairToList (B := B))

theorem mixedSingletonExpansionLists_eq_singletonHead
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedSingletonExpansionLists (n := n) B k r =
      singletonHeadMixedFactorLists (n := n + 1) (d := d) B k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨q, hq, rfl⟩
    rcases q with ⟨a, Fs⟩
    have hq' := (Finset.mem_sigma.mp hq).2
    by_cases hka : 0 < k a
    · have htail : Fs ∈ mixedFactorListImage (n := n) (d := d) B
          (removeSingletonContent k a) r := by
        simpa [hka] using hq'
      exact Finset.mem_filter.mpr ⟨
        (mixedSingleton_cons_mem_iff_tail B hm k r a Fs).mpr ⟨hka, htail⟩,
        by simp [mixedSingletonPairToList, MixedSingletonHead]⟩
    · simp [hka] at hq'
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [MixedSingletonHead] at hhead
    | cons F Fs =>
        cases F with
        | singleton a =>
            rcases (mixedSingleton_cons_mem_iff_tail B hm k r a Fs).mp hcoeff with
              ⟨hka, htail⟩
            apply Finset.mem_image.mpr
            refine ⟨⟨a, Fs⟩, ?_, rfl⟩
            apply Finset.mem_sigma.mpr
            exact ⟨Finset.mem_univ a, by simpa [hka] using htail⟩
        | cluster N marks hstarts word hocc =>
            simp [MixedSingletonHead] at hhead

/-- Exact mixed e1 times F contribution.  The first literal singleton removes
one host letter and no pattern-labelled mark. -/
theorem card_singletonHeadMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (singletonHeadMixedFactorLists (n := n + 1) (d := d) B k r).card =
      ∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0 := by
  classical
  rw [← mixedSingletonExpansionLists_eq_singletonHead B hm k r]
  unfold mixedSingletonExpansionLists
  rw [Finset.card_image_of_injective _ mixedSingletonPairToList_injective]
  unfold mixedSingletonTailPairs
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hka : 0 < k a
  · simp [hka, card_mixedFactorListImage B hm]
  · simp [hka]

/-! ### Removing a cluster and recording the residual content -/

/-- Remove the literal content of one mixed local factor coordinatewise. -/
def removeMixedFactorContent
    {m d : ℕ} {B : Finset (Pattern m)}
    (k : Fin d → ℕ) (F : MixedLocalFactor B d) : Fin d → ℕ :=
  fun j => k j - content F.word j

/-- Remove the complete pattern-labelled multidegree of one mixed factor. -/
def removeMixedFactorMarkCounts
    {m d : ℕ} {B : Finset (Pattern m)}
    (r : PatternMember B → ℕ) (F : MixedLocalFactor B d) :
    PatternMember B → ℕ :=
  fun τ => r τ - mixedMarkCounts F.marks τ

theorem mixedFactorContent_add_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d) (c k : Fin d → ℕ) :
    (∀ j, content F.word j + c j = k j) ↔
      (∀ j, content F.word j ≤ k j) ∧
      ∀ j, c j = removeMixedFactorContent k F j := by
  constructor
  · intro h
    constructor
    · intro j
      have hj := h j
      omega
    · intro j
      have hj := h j
      simp only [removeMixedFactorContent]
      omega
  · rintro ⟨hle, hc⟩
    intro j
    have hle' := hle j
    have hc' := hc j
    simp only [removeMixedFactorContent] at hc'
    omega

theorem mixedFactorMarkCounts_add_iff
    {m d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B d)
    (s r : PatternMember B → ℕ) :
    (∀ τ, mixedMarkCounts F.marks τ + s τ = r τ) ↔
      (∀ τ, mixedMarkCounts F.marks τ ≤ r τ) ∧
      ∀ τ, s τ = removeMixedFactorMarkCounts r F τ := by
  constructor
  · intro h
    constructor
    · intro τ
      have hτ := h τ
      omega
    · intro τ
      have hτ := h τ
      simp only [removeMixedFactorMarkCounts]
      omega
  · rintro ⟨hle, hs⟩
    intro τ
    have hle' := hle τ
    have hs' := hs τ
    simp only [removeMixedFactorMarkCounts] at hs'
    omega

/-- Exact residual membership after exposing any literal first mixed factor.
All coordinatewise truncated subtractions carry their actual inequality
guards. -/
theorem cons_mem_mixedFactorListImage_iff_residual
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (F : MixedLocalFactor B d) (Fs : List (MixedLocalFactor B d)) :
    F :: Fs ∈ mixedFactorListImage (n := n) (d := d) B k r ↔
      F.length ≤ n ∧
      (∀ j, content F.word j ≤ k j) ∧
      (∀ τ, mixedMarkCounts F.marks τ ≤ r τ) ∧
      Fs ∈ mixedFactorListImage (n := n - F.length) (d := d) B
        (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F) := by
  rw [mem_mixedFactorListImage_cons_iff B hm k r]
  rw [mem_mixedFactorListImage_iff_spec B hm
    (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F)]
  constructor
  · rintro ⟨hN, hcontent, hmarks⟩
    have hcontent' := (mixedFactorContent_add_iff F
      (fun j => content (mixedLocalFactorSequenceFold Fs).2 j) k).mp hcontent
    have hmarks' := (mixedFactorMarkCounts_add_iff F
      (fun τ => mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ) r).mp
        hmarks
    refine ⟨by omega, hcontent'.1, hmarks'.1, ?_⟩
    exact ⟨by omega, hcontent'.2, funext hmarks'.2⟩
  · rintro ⟨hFN, hFk, hFr, hN, hcontent, hmarks⟩
    have hcontent' : ∀ j,
        content F.word j +
          content (mixedLocalFactorSequenceFold Fs).2 j = k j :=
      (mixedFactorContent_add_iff F
        (fun j => content (mixedLocalFactorSequenceFold Fs).2 j) k).mpr
          ⟨hFk, hcontent⟩
    have hmarks' : ∀ τ,
        mixedMarkCounts F.marks τ +
          mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ = r τ :=
      (mixedFactorMarkCounts_add_iff F
        (fun τ => mixedMarkCounts (mixedLocalFactorSequenceMarks Fs) τ) r).mpr
          ⟨hFr, fun τ => congrFun hmarks τ⟩
    exact ⟨by omega, hcontent', hmarks'⟩

def IsMixedClusterFactor
    {m d : ℕ} {B : Finset (Pattern m)} :
    MixedLocalFactor B d → Prop
  | .singleton _ => False
  | .cluster _ _ _ _ _ => True

/-- Actual literal mixed cluster factors occurring as heads in the target
coefficient. -/
noncomputable def clusterFactorsInMixedCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (MixedLocalFactor B d) := by
  classical
  exact (clusterHeadMixedFactorLists (n := n) (d := d) B k r).biUnion fun G =>
    match G with
    | [] => ∅
    | F :: _ => {F}

theorem mem_clusterFactorsInMixedCoefficient_iff
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (F : MixedLocalFactor B d) :
    F ∈ clusterFactorsInMixedCoefficient (n := n) (d := d) B k r ↔
      ∃ Fs, F :: Fs ∈ clusterHeadMixedFactorLists
        (n := n) (d := d) B k r := by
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

theorem mixedClusterFactor_of_mem
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    {F : MixedLocalFactor B d}
    (hF : F ∈ clusterFactorsInMixedCoefficient
      (n := n) (d := d) B k r) :
    IsMixedClusterFactor F := by
  classical
  rcases (mem_clusterFactorsInMixedCoefficient_iff B k r F).mp hF with
    ⟨Fs, hFs⟩
  have hhead := (Finset.mem_filter.mp hFs).2
  cases F with
  | singleton a => simp [MixedClusterHead] at hhead
  | cluster N marks hstarts word hocc => trivial

noncomputable def mixedClusterTailPairs
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (Σ _F : MixedLocalFactor B d, List (MixedLocalFactor B d)) := by
  classical
  exact (clusterFactorsInMixedCoefficient (n := n) (d := d) B k r).sigma
    fun F => mixedFactorListImage (n := n - F.length) (d := d) B
      (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F)

def mixedClusterPairToList
    {m d : ℕ} {B : Finset (Pattern m)} :
    (Σ _F : MixedLocalFactor B d, List (MixedLocalFactor B d)) →
      List (MixedLocalFactor B d)
  | ⟨F, Fs⟩ => F :: Fs

theorem mixedClusterPairToList_injective
    {m d : ℕ} {B : Finset (Pattern m)} :
    Function.Injective (mixedClusterPairToList (B := B) (d := d)) := by
  rintro ⟨F, Fs⟩ ⟨G, Gs⟩ h
  simp only [mixedClusterPairToList] at h
  injection h with hFG htails
  subst G
  subst Gs
  rfl

noncomputable def mixedClusterExpansionLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (mixedClusterTailPairs (n := n) B k r).image
    (mixedClusterPairToList (B := B))

theorem mixedClusterExpansionLists_eq_clusterHead
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterExpansionLists (n := n) B k r =
      clusterHeadMixedFactorLists (n := n) (d := d) B k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨q, hq, rfl⟩
    rcases q with ⟨F, Fs⟩
    rcases Finset.mem_sigma.mp hq with ⟨hF, htail⟩
    rcases (mem_clusterFactorsInMixedCoefficient_iff B k r F).mp hF with
      ⟨Gs, hFGs⟩
    have hcoeffGs := (Finset.mem_filter.mp hFGs).1
    rcases (cons_mem_mixedFactorListImage_iff_residual B hm k r F Gs).mp
        hcoeffGs with ⟨hFN, hFk, hFr, _⟩
    have hcoeff :=
      (cons_mem_mixedFactorListImage_iff_residual B hm k r F Fs).mpr
        ⟨hFN, hFk, hFr, htail⟩
    refine Finset.mem_filter.mpr ⟨hcoeff, ?_⟩
    have hcluster := mixedClusterFactor_of_mem B k r hF
    cases F with
    | singleton a => exact False.elim hcluster
    | cluster N marks hstarts word hocc =>
        simp [mixedClusterPairToList, MixedClusterHead]
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [MixedClusterHead] at hhead
    | cons F Fs =>
        have hF : F ∈ clusterFactorsInMixedCoefficient
            (n := n) (d := d) B k r :=
          (mem_clusterFactorsInMixedCoefficient_iff B k r F).mpr ⟨Fs, hG⟩
        have htail :=
          (cons_mem_mixedFactorListImage_iff_residual B hm k r F Fs).mp
            hcoeff
        apply Finset.mem_image.mpr
        refine ⟨⟨F, Fs⟩, ?_, rfl⟩
        exact Finset.mem_sigma.mpr ⟨hF, htail.2.2.2⟩

/-- Every genuine cluster head consumes positive physical length, so its
residual tail coefficient lies at a strictly smaller host length. -/
theorem mixedClusterFactor_residual_length_lt
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    {F : MixedLocalFactor B d}
    (hF : F ∈ clusterFactorsInMixedCoefficient
      (n := n) (d := d) B k r) :
    n - F.length < n := by
  classical
  rcases (mem_clusterFactorsInMixedCoefficient_iff B k r F).mp hF with
    ⟨Fs, hFs⟩
  have hcoeff := (Finset.mem_filter.mp hFs).1
  have hle :=
    (cons_mem_mixedFactorListImage_iff_residual B hm k r F Fs).mp hcoeff |>.1
  have hpos := F.length_pos hm
  omega

/-- Exact literal cluster-headed convolution over actual mixed local factors.
Every factor retains its length, complete mark Finset, ClusterStarts proof,
dependent word and occurrence proofs. -/
theorem card_clusterHeadMixedFactorLists
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (clusterHeadMixedFactorLists (n := n) (d := d) B k r).card =
      ∑ F ∈ clusterFactorsInMixedCoefficient (n := n) (d := d) B k r,
        jointMarkedCoefficient B (n - F.length) d
          (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F) := by
  classical
  rw [← mixedClusterExpansionLists_eq_clusterHead B hm k r]
  unfold mixedClusterExpansionLists
  rw [Finset.card_image_of_injective _ mixedClusterPairToList_injective]
  unfold mixedClusterTailPairs
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro F hF
  exact card_mixedFactorListImage B hm
    (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F)

/-- Literal successor recurrence.  The second sum is already triangular in
host length; grouping its heads by exact length, content and full multidegree
into mixedClusterCoefficient is the next producer. -/
theorem jointMarkedCoefficient_succ_literal_recurrence
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B (n + 1) d k r =
      (∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0) +
      ∑ F ∈ clusterFactorsInMixedCoefficient
          (n := n + 1) (d := d) B k r,
        jointMarkedCoefficient B (n + 1 - F.length) d
          (removeMixedFactorContent k F) (removeMixedFactorMarkCounts r F) := by
  rw [jointMarkedCoefficient_three_way_recurrence B hm k r]
  rw [card_singletonHeadMixedFactorLists B hm k r]
  rw [card_clusterHeadMixedFactorLists B hm k r]
  simp

/-! ### Bounding the cluster choices -/

/-- All genuine mixed cluster heads whose exact length, literal content and
complete pattern multidegree fit inside one target coefficient. -/
noncomputable def boundedMixedClusterTriples
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (Σ N : ℕ, Σ _M : Finset (MixedMark B), Word N d) := by
  classical
  exact (Finset.range (n + 1)).sigma fun N =>
    (mixedAvailableMarks B N).powerset.sigma fun M =>
      (Finset.univ : Finset (Word N d)).filter fun w =>
        ClusterStarts m N (mixedSelectedStarts M) ∧
        (∀ τ, mixedMarkCounts M τ ≤ r τ) ∧
        (∀ z ∈ M, OccurrenceAt z.1.1 w z.2) ∧
        ∀ j, content w j ≤ k j

theorem mem_boundedMixedClusterTriples_iff
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : Σ N : ℕ, Σ _M : Finset (MixedMark B), Word N d) :
    q ∈ boundedMixedClusterTriples (n := n) B k r ↔
      q.1 ≤ n ∧ q.2.1 ⊆ mixedAvailableMarks B q.1 ∧
      ClusterStarts m q.1 (mixedSelectedStarts q.2.1) ∧
      (∀ τ, mixedMarkCounts q.2.1 τ ≤ r τ) ∧
      (∀ z ∈ q.2.1, OccurrenceAt z.1.1 q.2.2 z.2) ∧
      ∀ j, content q.2.2 j ≤ k j := by
  classical
  unfold boundedMixedClusterTriples
  rw [Finset.mem_sigma, Finset.mem_sigma]
  simp only [Finset.mem_range, Finset.mem_powerset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp

abbrev BoundedMixedClusterObject
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :=
  {q : Σ N : ℕ, Σ _M : Finset (MixedMark B), Word N d //
    q ∈ boundedMixedClusterTriples (n := n) B k r}

noncomputable def BoundedMixedClusterObject.toLocalFactor
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : BoundedMixedClusterObject (n := n) B k r) :
    MixedLocalFactor B d := by
  classical
  have hq := (mem_boundedMixedClusterTriples_iff B k r q.1).mp q.2
  exact MixedLocalFactor.cluster q.1.1 q.1.2.1 hq.2.2.1
    q.1.2.2 hq.2.2.2.2.1

theorem BoundedMixedClusterObject.toLocalFactor_spec
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : BoundedMixedClusterObject (n := n) B k r) :
    q.toLocalFactor.length ≤ n ∧
    (∀ j, content q.toLocalFactor.word j ≤ k j) ∧
    (∀ τ, mixedMarkCounts q.toLocalFactor.marks τ ≤ r τ) ∧
    IsMixedClusterFactor q.toLocalFactor := by
  classical
  have hq := (mem_boundedMixedClusterTriples_iff B k r q.1).mp q.2
  exact ⟨hq.1, hq.2.2.2.2.2, hq.2.2.2.1, trivial⟩

theorem BoundedMixedClusterObject.toLocalFactor_injective
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ} :
    Function.Injective
      (BoundedMixedClusterObject.toLocalFactor
        (n := n) (B := B) (k := k) (r := r)) := by
  rintro ⟨⟨N, M, w⟩, hq⟩ ⟨⟨N', M', w'⟩, hq'⟩ h
  simp only [BoundedMixedClusterObject.toLocalFactor] at h
  injection h with hN hM hw
  subst N'
  subst M'
  have hw' : w = w' := eq_of_heq hw
  subst w'
  rfl

/-- Independent mixed cluster heads paired with all exact residual tails. -/
noncomputable def independentMixedClusterTailPairs
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (Σ _q : BoundedMixedClusterObject (n := n) B k r,
      List (MixedLocalFactor B d)) := by
  classical
  exact (boundedMixedClusterTriples (n := n) B k r).attach.sigma fun q =>
    mixedFactorListImage
      (n := n - (BoundedMixedClusterObject.toLocalFactor q).length)
      (d := d) B
      (removeMixedFactorContent k (BoundedMixedClusterObject.toLocalFactor q))
      (removeMixedFactorMarkCounts r
        (BoundedMixedClusterObject.toLocalFactor q))

noncomputable def independentMixedClusterPairToList
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ} :
    (Σ _q : BoundedMixedClusterObject (n := n) B k r,
      List (MixedLocalFactor B d)) → List (MixedLocalFactor B d)
  | ⟨q, Fs⟩ => q.toLocalFactor :: Fs

theorem independentMixedClusterPairToList_injective
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ} :
    Function.Injective
      (independentMixedClusterPairToList
        (n := n) (B := B) (k := k) (r := r)) := by
  rintro ⟨q, Fs⟩ ⟨q', Fs'⟩ h
  simp only [independentMixedClusterPairToList] at h
  injection h with hq hFs
  have hqq' := BoundedMixedClusterObject.toLocalFactor_injective hq
  subst q'
  subst Fs'
  rfl

noncomputable def independentMixedClusterExpansionLists
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (List (MixedLocalFactor B d)) := by
  classical
  exact (independentMixedClusterTailPairs (n := n) B k r).image
    (independentMixedClusterPairToList (B := B))

theorem independentMixedClusterExpansionLists_eq_clusterHead
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    independentMixedClusterExpansionLists (n := n) B k r =
      clusterHeadMixedFactorLists (n := n) (d := d) B k r := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨pair, hpair, rfl⟩
    rcases pair with ⟨q, Fs⟩
    have htail := (Finset.mem_sigma.mp hpair).2
    have hspec := q.toLocalFactor_spec
    have hcoeff :=
      (cons_mem_mixedFactorListImage_iff_residual B hm k r
        q.toLocalFactor Fs).mpr ⟨hspec.1, hspec.2.1, hspec.2.2.1, htail⟩
    refine Finset.mem_filter.mpr ⟨hcoeff, ?_⟩
    rcases q with ⟨⟨N, M, w⟩, hq⟩
    simp [independentMixedClusterPairToList,
      BoundedMixedClusterObject.toLocalFactor, MixedClusterHead]
  · intro hG
    rcases Finset.mem_filter.mp hG with ⟨hcoeff, hhead⟩
    cases G with
    | nil => simp [MixedClusterHead] at hhead
    | cons F Fs =>
        cases F with
        | singleton a => simp [MixedClusterHead] at hhead
        | cluster N M hstarts w hocc =>
            rcases (cons_mem_mixedFactorListImage_iff_residual B hm k r
              (MixedLocalFactor.cluster N M hstarts w hocc) Fs).mp hcoeff with
              ⟨hN, hk, hr, htail⟩
            let raw : Σ N : ℕ, Σ _M : Finset (MixedMark B), Word N d :=
              ⟨N, M, w⟩
            have hMavailable : M ⊆ mixedAvailableMarks B N := by
              intro z hz
              apply (mem_mixedAvailableMarks_iff B N z).mpr
              apply mem_availableStarts_iff.mpr
              exact (hocc z hz).1
            have hraw : raw ∈ boundedMixedClusterTriples (n := n) B k r := by
              apply (mem_boundedMixedClusterTriples_iff B k r raw).mpr
              exact ⟨hN, hMavailable, hstarts, hr, hocc, hk⟩
            let q : BoundedMixedClusterObject (n := n) B k r := ⟨raw, hraw⟩
            apply Finset.mem_image.mpr
            refine ⟨⟨q, Fs⟩, ?_, rfl⟩
            apply Finset.mem_sigma.mpr
            exact ⟨by simp [q], htail⟩

/-- The cluster-headed part is a sum over an independent finite carrier, not
a set of heads extracted from the target coefficient. -/
theorem card_independentMixedClusterExpansionLists
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (clusterHeadMixedFactorLists (n := n) (d := d) B k r).card =
      ∑ q : BoundedMixedClusterObject (n := n) B k r,
        jointMarkedCoefficient B
          (n - (BoundedMixedClusterObject.toLocalFactor q).length) d
          (removeMixedFactorContent k
            (BoundedMixedClusterObject.toLocalFactor q))
          (removeMixedFactorMarkCounts r
            (BoundedMixedClusterObject.toLocalFactor q)) := by
  classical
  rw [← independentMixedClusterExpansionLists_eq_clusterHead B hm k r]
  unfold independentMixedClusterExpansionLists
  rw [Finset.card_image_of_injective _
    independentMixedClusterPairToList_injective]
  unfold independentMixedClusterTailPairs
  rw [Finset.card_sigma]
  simp_rw [card_mixedFactorListImage B hm]
  rfl

/-- Successor recurrence with the mixed cluster sum over its independent
finite carrier. -/
theorem jointMarkedCoefficient_succ_independent_cluster_recurrence
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B (n + 1) d k r =
      (∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0) +
      ∑ q : BoundedMixedClusterObject (n := n + 1) B k r,
        jointMarkedCoefficient B
          (n + 1 - (BoundedMixedClusterObject.toLocalFactor q).length) d
          (removeMixedFactorContent k
            (BoundedMixedClusterObject.toLocalFactor q))
          (removeMixedFactorMarkCounts r
            (BoundedMixedClusterObject.toLocalFactor q)) := by
  rw [jointMarkedCoefficient_three_way_recurrence B hm k r]
  rw [card_singletonHeadMixedFactorLists B hm k r]
  rw [card_independentMixedClusterExpansionLists B hm k r]
  simp

/-! ### Cluster coefficients from the initial factor -/

/-- Literal fixed-statistics mixed clusters: the complete labelled mark set
and the actual dependent host word are both retained. -/
noncomputable def mixedClusterCoefficientObjects
    {m : ℕ} (B : Finset (Pattern m)) (N d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (Σ _M : Finset (MixedMark B), Word N d) := by
  classical
  exact (mixedClusterMarkSets B N r).sigma fun M =>
    (strictMixedWindowLabelWords M N d).filter fun w =>
      ∀ j, content w j = k j

theorem mem_mixedClusterCoefficientObjects_iff
    {m : ℕ} (B : Finset (Pattern m)) (N d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : Σ _M : Finset (MixedMark B), Word N d) :
    q ∈ mixedClusterCoefficientObjects B N d k r ↔
      q.1 ∈ mixedClusterMarkSets B N r ∧
      IsStrictMixedWindowLabeling q.1 q.2 ∧
      ∀ j, content q.2 j = k j := by
  classical
  unfold mixedClusterCoefficientObjects strictMixedWindowLabelWords
  rw [Finset.mem_sigma]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

abbrev MixedClusterCoefficientObject
    {m : ℕ} (B : Finset (Pattern m)) (N d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :=
  {q : Σ _M : Finset (MixedMark B), Word N d //
    q ∈ mixedClusterCoefficientObjects B N d k r}

/-- The existing numeric mixed-cluster coefficient is exactly the cardinality
of the literal mark-set/word carrier. -/
theorem card_mixedClusterCoefficientObjects
    {m : ℕ} (B : Finset (Pattern m)) (N d : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (mixedClusterCoefficientObjects B N d k r).card =
      mixedClusterCoefficient B N d k r := by
  classical
  unfold mixedClusterCoefficientObjects mixedClusterCoefficient
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro M hM
  rfl

noncomputable def MixedClusterCoefficientObject.toLocalFactor
    {m N d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : MixedClusterCoefficientObject B N d k r) :
    MixedLocalFactor B d := by
  classical
  have hq := (mem_mixedClusterCoefficientObjects_iff B N d k r q.1).mp q.2
  have hM := (mem_mixedClusterMarkSets_iff B N r q.1.1).mp hq.1
  have hbound : ∀ z ∈ q.1.1, z.2 + m ≤ N := by
    intro z hz
    exact mixedAvailableMark_bound B N (hM.1 hz)
  exact MixedLocalFactor.cluster N q.1.1 hM.2.1 q.1.2
    (strict_mixed_labeling_selected_occurrences q.1.1 q.1.2 hbound hq.2.1)

theorem MixedClusterCoefficientObject.toLocalFactor_exact
    {m N d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : MixedClusterCoefficientObject B N d k r) :
    q.toLocalFactor.length = N ∧
    (∀ j, content q.toLocalFactor.word j = k j) ∧
    mixedMarkCounts q.toLocalFactor.marks = r ∧
    IsMixedClusterFactor q.toLocalFactor := by
  classical
  have hq := (mem_mixedClusterCoefficientObjects_iff B N d k r q.1).mp q.2
  have hM := (mem_mixedClusterMarkSets_iff B N r q.1.1).mp hq.1
  exact ⟨rfl, hq.2.2, hM.2.2.1, trivial⟩

theorem MixedClusterCoefficientObject.toLocalFactor_injective
    {m N d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ} :
    Function.Injective
      (MixedClusterCoefficientObject.toLocalFactor
        (B := B) (N := N) (d := d) (k := k) (r := r)) := by
  rintro ⟨⟨M, w⟩, hq⟩ ⟨⟨M', w'⟩, hq'⟩ h
  simp only [MixedClusterCoefficientObject.toLocalFactor] at h
  cases h
  rfl

end

section

/-! ### Grouping shorter clusters by length, content and multidegree -/

/-- A complete pattern-labelled multidegree bounded coordinatewise by the
target multidegree. -/
abbrev BoundedMixedMultidegree
    {m : ℕ} {B : Finset (Pattern m)}
    (r : PatternMember B → ℕ) :=
  ∀ τ, Fin (r τ + 1)

/-- Forget only the coordinatewise bound proof. -/
def BoundedMixedMultidegree.toMultidegree
    {m : ℕ} {B : Finset (Pattern m)}
    {r : PatternMember B → ℕ}
    (s : BoundedMixedMultidegree r) : PatternMember B → ℕ :=
  fun τ => (s τ).val

/-- The complete residual multidegree after removing one bounded head. -/
def BoundedMixedMultidegree.residual
    {m : ℕ} {B : Finset (Pattern m)}
    (r : PatternMember B → ℕ)
    (s : BoundedMixedMultidegree r) : PatternMember B → ℕ :=
  fun τ => r τ - s.toMultidegree τ

/-- Literal bounded mixed-cluster heads whose length is strictly below the
target host length. -/
abbrev LowerBoundedMixedClusterObject
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :=
  {q : BoundedMixedClusterObject (n := n) B k r //
    q.toLocalFactor.length < n}

/-- The actual length, content, and complete pattern-labelled multidegree of
one strict-lower mixed-cluster head. -/
abbrev LowerMixedClusterStatistics
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :=
  Fin n × BoundedContent k × BoundedMixedMultidegree r

/-- Read the exact statistics of a literal strict-lower bounded mixed head. -/
noncomputable def lowerBoundedMixedClusterStatistics
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : LowerBoundedMixedClusterObject (n := n) B k r) :
    LowerMixedClusterStatistics (n := n) B k r := by
  classical
  have hspec := q.1.toLocalFactor_spec
  exact
    (⟨q.1.toLocalFactor.length, q.2⟩,
      (fun j =>
        ⟨content q.1.toLocalFactor.word j,
          Nat.lt_succ_of_le (hspec.2.1 j)⟩),
      (fun τ =>
        ⟨mixedMarkCounts q.1.toLocalFactor.marks τ,
          Nat.lt_succ_of_le (hspec.2.2.1 τ)⟩))

/-- The literal lower carrier grouped into fibers of its actual statistics. -/
abbrev GroupedLowerMixedClusterObject
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :=
  Σ stats : LowerMixedClusterStatistics (n := n) B k r,
    {q : LowerBoundedMixedClusterObject (n := n) B k r //
      lowerBoundedMixedClusterStatistics q = stats}

/-- The strict-lower bounded carrier is exactly the sigma of the fibers of
its literal statistics map. -/
noncomputable def lowerBoundedMixedClusterObjectEquivGrouped
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    LowerBoundedMixedClusterObject (n := n) B k r ≃
      GroupedLowerMixedClusterObject (n := n) B k r :=
  (Equiv.sigmaFiberEquiv
    (lowerBoundedMixedClusterStatistics
      (B := B) (k := k) (r := r))).symm

/-- One fixed fiber of the exact lower mixed-head statistics map. -/
abbrev LowerMixedClusterStatisticsFiber
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (N : Fin n) (h : BoundedContent k)
    (s : BoundedMixedMultidegree r) :=
  {q : LowerBoundedMixedClusterObject (n := n) B k r //
    lowerBoundedMixedClusterStatistics q = (N, h, s)}

/-- Forget the ambient target bounds from one fixed statistics fiber.  The
result is literally the existing mixed-cluster coefficient carrier. -/
noncomputable def lowerMixedStatisticsFiberToCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (N : Fin n) (h : BoundedContent k)
    (s : BoundedMixedMultidegree r)
    (q : LowerMixedClusterStatisticsFiber B k r N h s) :
    MixedClusterCoefficientObject B N.val d h.toContent s.toMultidegree := by
  classical
  rcases q with ⟨⟨⟨⟨L, M, w⟩, hbound⟩, hlt⟩, hstats⟩
  have hNfin := congrArg Prod.fst hstats
  have htail := congrArg Prod.snd hstats
  have hh := congrArg Prod.fst htail
  have hsfin := congrArg Prod.snd htail
  dsimp [lowerBoundedMixedClusterStatistics,
    BoundedMixedClusterObject.toLocalFactor,
    MixedLocalFactor.length, MixedLocalFactor.word, MixedLocalFactor.marks]
      at hNfin hh hsfin
  have hN : L = N.val := congrArg Fin.val hNfin
  subst L
  have hcontent : ∀ j, content w j = h.toContent j := by
    intro j
    exact congrArg Fin.val (congrFun hh j)
  have hcounts : ∀ τ, mixedMarkCounts M τ = s.toMultidegree τ := by
    intro τ
    exact congrArg Fin.val (congrFun hsfin τ)
  have hb := (mem_boundedMixedClusterTriples_iff B k r
    ⟨N.val, M, w⟩).mp hbound
  have hlabel : IsStrictMixedWindowLabeling M w :=
    mixed_selected_occurrences_strict_labeling M w hb.2.2.2.2.1
  have hirr : ∀ p : Fin N.val, ¬ MixedWindowPosetLess M p p :=
    mixedWindowPosetLess_irrefl_of_labeling M w hlabel
  refine ⟨⟨M, w⟩, ?_⟩
  apply (mem_mixedClusterCoefficientObjects_iff B N.val d
    h.toContent s.toMultidegree ⟨M, w⟩).mpr
  refine ⟨?_, hlabel, hcontent⟩
  apply (mem_mixedClusterMarkSets_iff B N.val s.toMultidegree M).mpr
  exact ⟨hb.2.1, hb.2.2.1, funext hcounts, hirr⟩

/-- Reinsert an independent mixed coefficient object into the fixed
strict-lower fiber with the same actual statistics. -/
noncomputable def coefficientToLowerMixedStatisticsFiber
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (N : Fin n) (h : BoundedContent k)
    (s : BoundedMixedMultidegree r)
    (q : MixedClusterCoefficientObject B N.val d
      h.toContent s.toMultidegree) :
    LowerMixedClusterStatisticsFiber B k r N h s := by
  classical
  rcases q with ⟨⟨M, w⟩, hcoeff⟩
  have hc := (mem_mixedClusterCoefficientObjects_iff B N.val d
    h.toContent s.toMultidegree ⟨M, w⟩).mp hcoeff
  have hM := (mem_mixedClusterMarkSets_iff B N.val
    s.toMultidegree M).mp hc.1
  have hocc : ∀ z ∈ M, OccurrenceAt z.1.1 w z.2 := by
    apply strict_mixed_labeling_selected_occurrences M w
    · intro z hz
      exact mixedAvailableMark_bound B N.val (hM.1 hz)
    · exact hc.2.1
  have hraw :
      (⟨N.val, M, w⟩ : Σ L : ℕ,
        Σ _M : Finset (MixedMark B), Word L d) ∈
        boundedMixedClusterTriples (n := n) B k r := by
    apply (mem_boundedMixedClusterTriples_iff B k r
      ⟨N.val, M, w⟩).mpr
    refine ⟨Nat.le_of_lt N.isLt, hM.1, hM.2.1, ?_, hocc, ?_⟩
    · intro τ
      rw [hM.2.2.1]
      exact Nat.le_of_lt_succ (s τ).isLt
    · intro j
      rw [hc.2.2 j]
      exact Nat.le_of_lt_succ (h j).isLt
  let raw : Σ L : ℕ, Σ _M : Finset (MixedMark B), Word L d :=
    ⟨N.val, M, w⟩
  let bq : BoundedMixedClusterObject (n := n) B k r := ⟨raw, hraw⟩
  let lq : LowerBoundedMixedClusterObject (n := n) B k r :=
    ⟨bq, N.isLt⟩
  refine ⟨lq, ?_⟩
  apply Prod.ext
  · apply Fin.ext
    rfl
  · apply Prod.ext
    · funext j
      apply Fin.ext
      exact hc.2.2 j
    · funext τ
      apply Fin.ext
      exact congrFun hM.2.2.1 τ

/-- Every fixed actual-statistics fiber is the corresponding literal
`mixedClusterCoefficient` carrier. -/
noncomputable def lowerMixedStatisticsFiberEquivCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (N : Fin n) (h : BoundedContent k)
    (s : BoundedMixedMultidegree r) :
    LowerMixedClusterStatisticsFiber B k r N h s ≃
      MixedClusterCoefficientObject B N.val d
        h.toContent s.toMultidegree where
  toFun := lowerMixedStatisticsFiberToCoefficient B k r N h s
  invFun := coefficientToLowerMixedStatisticsFiber B k r N h s
  left_inv := by
    rintro ⟨⟨⟨⟨L, M, w⟩, hbound⟩, hlt⟩, hstats⟩
    have hNfin := congrArg Prod.fst hstats
    dsimp [lowerBoundedMixedClusterStatistics,
      BoundedMixedClusterObject.toLocalFactor,
      MixedLocalFactor.length] at hNfin
    have hN : L = N.val := congrArg Fin.val hNfin
    subst L
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    dsimp [coefficientToLowerMixedStatisticsFiber,
      lowerMixedStatisticsFiberToCoefficient]
  right_inv := by
    rintro ⟨⟨M, w⟩, hcoeff⟩
    apply Subtype.ext
    dsimp [coefficientToLowerMixedStatisticsFiber,
      lowerMixedStatisticsFiberToCoefficient]

/-- The cardinality of each exact-statistics fiber is the corresponding
literal mixed-cluster coefficient. -/
theorem card_lowerMixedStatisticsFiber_eq_mixedClusterCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (N : Fin n) (h : BoundedContent k)
    (s : BoundedMixedMultidegree r) :
    Fintype.card (LowerMixedClusterStatisticsFiber B k r N h s) =
      mixedClusterCoefficient B N.val d h.toContent s.toMultidegree := by
  classical
  calc
    Fintype.card (LowerMixedClusterStatisticsFiber B k r N h s) =
        Fintype.card (MixedClusterCoefficientObject B N.val d
          h.toContent s.toMultidegree) :=
      Fintype.card_congr
        (lowerMixedStatisticsFiberEquivCoefficient B k r N h s)
    _ = (mixedClusterCoefficientObjects B N.val d
          h.toContent s.toMultidegree).card :=
      Fintype.card_coe _
    _ = mixedClusterCoefficient B N.val d
          h.toContent s.toMultidegree :=
      card_mixedClusterCoefficientObjects B N.val d
        h.toContent s.toMultidegree

/-- The strict-lower-head part of the independent mixed cluster convolution. -/
noncomputable def lowerMixedClusterConvolutionCoefficient
    {m d : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  ∑ q : BoundedMixedClusterObject (n := n) B k r,
    if q.toLocalFactor.length < n then
      jointMarkedCoefficient B (n - q.toLocalFactor.length) d
        (removeMixedFactorContent k q.toLocalFactor)
        (removeMixedFactorMarkCounts r q.toLocalFactor)
    else 0

/-- Remove the strict-lower indicator without changing the literal carrier. -/
theorem lowerMixedClusterConvolutionCoefficient_eq_sum_lowerObjects
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    lowerMixedClusterConvolutionCoefficient B n k r =
      ∑ q : LowerBoundedMixedClusterObject (n := n) B k r,
        jointMarkedCoefficient B (n - q.1.toLocalFactor.length) d
          (removeMixedFactorContent k q.1.toLocalFactor)
          (removeMixedFactorMarkCounts r q.1.toLocalFactor) := by
  classical
  unfold lowerMixedClusterConvolutionCoefficient
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- Reindex the lower mixed convolution by the actual statistics map. -/
theorem lowerMixedClusterConvolutionCoefficient_eq_sum_grouped
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    lowerMixedClusterConvolutionCoefficient B n k r =
      ∑ g : GroupedLowerMixedClusterObject (n := n) B k r,
        jointMarkedCoefficient B (n - g.1.1.val) d
          (BoundedContent.residual k g.1.2.1)
          (BoundedMixedMultidegree.residual r g.1.2.2) := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_lowerObjects]
  classical
  apply Fintype.sum_equiv
    (lowerBoundedMixedClusterObjectEquivGrouped B k r)
  intro q
  rfl

/-- Exact grouped formula for the strict-lower mixed convolution.  The first
factor is the manuscript's literal mixed-cluster coefficient at the head's
actual complete statistics, and the second is the literal residual joint
marked coefficient. -/
theorem lowerMixedClusterConvolutionCoefficient_eq_sum_statistics
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    lowerMixedClusterConvolutionCoefficient B n k r =
      ∑ stats : LowerMixedClusterStatistics (n := n) B k r,
        mixedClusterCoefficient B stats.1.val d
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient B (n - stats.1.val) d
            (BoundedContent.residual k stats.2.1)
            (BoundedMixedMultidegree.residual r stats.2.2) := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_grouped]
  classical
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro stats
  rw [show
      (∑ _q : {q : LowerBoundedMixedClusterObject (n := n) B k r //
          lowerBoundedMixedClusterStatistics q = stats},
        jointMarkedCoefficient B (n - stats.1.val) d
          (BoundedContent.residual k stats.2.1)
          (BoundedMixedMultidegree.residual r stats.2.2)) =
        Fintype.card
            {q : LowerBoundedMixedClusterObject (n := n) B k r //
              lowerBoundedMixedClusterStatistics q = stats} *
          jointMarkedCoefficient B (n - stats.1.val) d
            (BoundedContent.residual k stats.2.1)
            (BoundedMixedMultidegree.residual r stats.2.2) by simp]
  rcases stats with ⟨N, h, s⟩
  rw [card_lowerMixedStatisticsFiber_eq_mixedClusterCoefficient
    B k r N h s]

end

section

/-! ### Recovering cluster coefficients by triangular inversion -/

/-- The finite product appearing in the empty-host joint coefficient. -/
theorem prod_choose_zero_eq_indicator
    {m : ℕ} (B : Finset (Pattern m))
    (r : PatternMember B → ℕ) :
    (∏ τ : PatternMember B, Nat.choose 0 (r τ)) =
      if ∀ τ, r τ = 0 then 1 else 0 := by
  classical
  by_cases hr : ∀ τ, r τ = 0
  · simp [hr]
  · rw [ite_eq_right hr]
    push Not at hr
    rcases hr with ⟨τ, hτ⟩
    have hz : Nat.choose 0 (r τ) = 0 := by
      cases hrt : r τ with
      | zero => exact (hτ hrt).elim
      | succ a => simp
    exact Finset.prod_eq_zero (Finset.mem_univ τ) hz

/-- The constant coefficient of the literal joint marked-word series. -/
theorem jointMarkedCoefficient_zero
    {m d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B 0 d k r =
      if (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) then 1 else 0 := by
  classical
  unfold jointMarkedCoefficient
  by_cases hk : ∀ j, k j = 0
  · have hk' : ∀ j, 0 = k j := fun j => (hk j).symm
    have hocc : ∀ τ : PatternMember B,
        occurrenceCount τ.1 (default : Word 0 d) = 0 := by
      intro τ
      rw [occurrenceCount, occurrenceStarts_eq_empty_of_short τ.1 default hm]
      simp
    simp only [wordsWithContent, content, Finset.card_filter,
      Finset.sum_filter]
    simp [hk, hocc]
    simpa using prod_choose_zero_eq_indicator B r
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

/-- The whole independent mixed-cluster-head convolution occurring in the
successor recurrence. -/
noncomputable def mixedClusterConvolutionCoefficient
    {m d : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  ∑ q : BoundedMixedClusterObject (n := n) B k r,
    jointMarkedCoefficient B (n - q.toLocalFactor.length) d
      (removeMixedFactorContent k q.toLocalFactor)
      (removeMixedFactorMarkCounts r q.toLocalFactor)

/-- The full-target-length part of the literal mixed cluster convolution. -/
noncomputable def fullLengthMixedClusterConvolutionCoefficient
    {m d : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  ∑ q : BoundedMixedClusterObject (n := n) B k r,
    if q.toLocalFactor.length = n then
      jointMarkedCoefficient B (n - q.toLocalFactor.length) d
        (removeMixedFactorContent k q.toLocalFactor)
        (removeMixedFactorMarkCounts r q.toLocalFactor)
    else 0

/-- The independent mixed cluster convolution splits into exact full-length
heads and strict-lower heads. -/
theorem mixedClusterConvolutionCoefficient_eq_full_add_lower
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterConvolutionCoefficient B n k r =
      fullLengthMixedClusterConvolutionCoefficient B n k r +
      lowerMixedClusterConvolutionCoefficient B n k r := by
  classical
  unfold mixedClusterConvolutionCoefficient
    fullLengthMixedClusterConvolutionCoefficient
    lowerMixedClusterConvolutionCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hle := q.toLocalFactor_spec.1
  by_cases heq : q.toLocalFactor.length = n
  · simp [heq]
  · have hlt : q.toLocalFactor.length < n := by omega
    simp [heq, hlt]

/-- Exact target statistics for one bounded literal mixed-cluster head. -/
def IsExactBoundedMixedClusterObject
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : BoundedMixedClusterObject (n := n) B k r) : Prop :=
  q.toLocalFactor.length = n ∧
    (∀ j, content q.toLocalFactor.word j = k j) ∧
    mixedMarkCounts q.toLocalFactor.marks = r

/-- The finite full-length exact-statistics slice of the bounded literal
mixed-cluster carrier. -/
noncomputable def exactBoundedMixedClusterObjects
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    Finset (BoundedMixedClusterObject (n := n) B k r) := by
  classical
  exact Finset.univ.filter IsExactBoundedMixedClusterObject

/-- Classical indicator of the exact full-statistics slice. -/
noncomputable def exactBoundedMixedClusterIndicator
    {m n d : ℕ} {B : Finset (Pattern m)}
    {k : Fin d → ℕ} {r : PatternMember B → ℕ}
    (q : BoundedMixedClusterObject (n := n) B k r) : ℕ := by
  classical
  exact if IsExactBoundedMixedClusterObject q then 1 else 0

theorem removeMixedFactorContent_eq_zero_iff_of_le
    {m d : ℕ} {B : Finset (Pattern m)}
    (k : Fin d → ℕ) (F : MixedLocalFactor B d)
    (hle : ∀ j, content F.word j ≤ k j) :
    (∀ j, removeMixedFactorContent k F j = 0) ↔
      ∀ j, content F.word j = k j := by
  constructor
  · intro hz j
    have hzero := hz j
    have hbound := hle j
    simp only [removeMixedFactorContent] at hzero
    omega
  · intro heq j
    simp [removeMixedFactorContent, heq j]

theorem removeMixedFactorMarkCounts_eq_zero_iff_of_le
    {m d : ℕ} {B : Finset (Pattern m)}
    (r : PatternMember B → ℕ) (F : MixedLocalFactor B d)
    (hle : ∀ τ, mixedMarkCounts F.marks τ ≤ r τ) :
    (∀ τ, removeMixedFactorMarkCounts r F τ = 0) ↔
      mixedMarkCounts F.marks = r := by
  constructor
  · intro hz
    funext τ
    have hzero := hz τ
    have hbound := hle τ
    simp only [removeMixedFactorMarkCounts] at hzero
    omega
  · intro heq τ
    simp [removeMixedFactorMarkCounts, congrFun heq τ]

/-- A full-length literal mixed-head summand is exactly the indicator of the
independent mixed-cluster coefficient carrier. -/
theorem fullLengthMixedClusterSummand_eq_indicator
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : BoundedMixedClusterObject (n := n) B k r) :
    (if q.toLocalFactor.length = n then
      jointMarkedCoefficient B (n - q.toLocalFactor.length) d
        (removeMixedFactorContent k q.toLocalFactor)
        (removeMixedFactorMarkCounts r q.toLocalFactor)
    else 0) =
      exactBoundedMixedClusterIndicator q := by
  classical
  unfold exactBoundedMixedClusterIndicator
  have hspec := q.toLocalFactor_spec
  by_cases hlen : q.toLocalFactor.length = n
  · rw [ite_eq_left hlen, hlen, Nat.sub_self]
    rw [jointMarkedCoefficient_zero B hm]
    have hcontent := removeMixedFactorContent_eq_zero_iff_of_le
      k q.toLocalFactor hspec.2.1
    have hmarks := removeMixedFactorMarkCounts_eq_zero_iff_of_le
      r q.toLocalFactor hspec.2.2.1
    simp only [IsExactBoundedMixedClusterObject, hlen, true_and]
    simp only [hcontent, hmarks]
  · have hnot : ¬ IsExactBoundedMixedClusterObject q := by
      intro h
      exact hlen h.1
    simp [hlen, hnot]

/-- Forget the outer target bounds from an exact bounded object. -/
noncomputable def exactBoundedMixedClusterObjectToCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : ↥(exactBoundedMixedClusterObjects (n := n) B k r)) :
    MixedClusterCoefficientObject B n d k r := by
  classical
  rcases q with ⟨⟨⟨N, M, w⟩, hbound⟩, hmem⟩
  have hexact : IsExactBoundedMixedClusterObject
      (⟨⟨N, M, w⟩, hbound⟩ :
        BoundedMixedClusterObject (n := n) B k r) :=
    (Finset.mem_filter.mp hmem).2
  simp only [IsExactBoundedMixedClusterObject,
    BoundedMixedClusterObject.toLocalFactor, MixedLocalFactor.length,
    MixedLocalFactor.word, MixedLocalFactor.marks] at hexact
  have hN : N = n := hexact.1
  subst N
  have hb := (mem_boundedMixedClusterTriples_iff B k r
    ⟨n, M, w⟩).mp hbound
  have hlabel : IsStrictMixedWindowLabeling M w :=
    mixed_selected_occurrences_strict_labeling M w hb.2.2.2.2.1
  have hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p :=
    mixedWindowPosetLess_irrefl_of_labeling M w hlabel
  refine ⟨⟨M, w⟩, ?_⟩
  apply (mem_mixedClusterCoefficientObjects_iff B n d k r ⟨M, w⟩).mpr
  refine ⟨?_, hlabel, hexact.2.1⟩
  apply (mem_mixedClusterMarkSets_iff B n r M).mpr
  exact ⟨hb.2.1, hb.2.2.1, hexact.2.2, hirr⟩

/-- Insert one exact independent mixed-cluster coefficient object into the
bounded head carrier at the same target statistics. -/
noncomputable def coefficientToExactBoundedMixedClusterObject
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ)
    (q : MixedClusterCoefficientObject B n d k r) :
    ↥(exactBoundedMixedClusterObjects (n := n) B k r) := by
  classical
  rcases q with ⟨⟨M, w⟩, hcoeff⟩
  have hc := (mem_mixedClusterCoefficientObjects_iff B n d k r
    ⟨M, w⟩).mp hcoeff
  have hM := (mem_mixedClusterMarkSets_iff B n r M).mp hc.1
  have hocc : ∀ z ∈ M, OccurrenceAt z.1.1 w z.2 := by
    apply strict_mixed_labeling_selected_occurrences M w
    · intro z hz
      exact mixedAvailableMark_bound B n (hM.1 hz)
    · exact hc.2.1
  have hraw :
      (⟨n, M, w⟩ : Σ N : ℕ,
        Σ _M : Finset (MixedMark B), Word N d) ∈
        boundedMixedClusterTriples (n := n) B k r := by
    apply (mem_boundedMixedClusterTriples_iff B k r
      ⟨n, M, w⟩).mpr
    refine ⟨le_rfl, hM.1, hM.2.1, ?_, hocc, ?_⟩
    · intro τ
      rw [hM.2.2.1]
    · intro j
      rw [hc.2.2 j]
  let raw : Σ N : ℕ, Σ _M : Finset (MixedMark B), Word N d :=
    ⟨n, M, w⟩
  let bq : BoundedMixedClusterObject (n := n) B k r := ⟨raw, hraw⟩
  refine ⟨bq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact ⟨rfl, hc.2.2, hM.2.2.1⟩

/-- Exact full-length bounded heads and independent mixed coefficient objects
are the same finite literal carrier. -/
noncomputable def exactBoundedMixedClusterObjectEquiv
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    ↥(exactBoundedMixedClusterObjects (n := n) B k r) ≃
      MixedClusterCoefficientObject B n d k r where
  toFun := exactBoundedMixedClusterObjectToCoefficient B k r
  invFun := coefficientToExactBoundedMixedClusterObject B k r
  left_inv := by
    classical
    rintro ⟨⟨⟨N, M, w⟩, hbound⟩, hexact⟩
    have hstats : IsExactBoundedMixedClusterObject
        (⟨⟨N, M, w⟩, hbound⟩ :
          BoundedMixedClusterObject (n := n) B k r) :=
      (Finset.mem_filter.mp hexact).2
    simp only [IsExactBoundedMixedClusterObject,
      BoundedMixedClusterObject.toLocalFactor, MixedLocalFactor.length,
      MixedLocalFactor.word, MixedLocalFactor.marks] at hstats
    rcases hstats with ⟨hN, -, -⟩
    subst N
    apply Subtype.ext
    apply Subtype.ext
    dsimp [coefficientToExactBoundedMixedClusterObject,
      exactBoundedMixedClusterObjectToCoefficient]
  right_inv := by
    rintro ⟨⟨M, w⟩, hcoeff⟩
    apply Subtype.ext
    dsimp [coefficientToExactBoundedMixedClusterObject,
      exactBoundedMixedClusterObjectToCoefficient]

/-- The exact bounded slice has the cardinality of the literal manuscript
mixed-cluster coefficient. -/
theorem card_exactBoundedMixedClusterObjects_eq_mixedClusterCoefficient
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    (exactBoundedMixedClusterObjects (n := n) B k r).card =
      mixedClusterCoefficient B n d k r := by
  classical
  calc
    (exactBoundedMixedClusterObjects (n := n) B k r).card =
        Fintype.card ↥(exactBoundedMixedClusterObjects (n := n) B k r) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (MixedClusterCoefficientObject B n d k r) :=
      Fintype.card_congr (exactBoundedMixedClusterObjectEquiv B k r)
    _ = (mixedClusterCoefficientObjects B n d k r).card :=
      Fintype.card_coe _
    _ = mixedClusterCoefficient B n d k r :=
      card_mixedClusterCoefficientObjects B n d k r

/-- The full-length part is exactly the actual mixed-cluster coefficient. -/
theorem fullLengthMixedClusterConvolutionCoefficient_eq_mixedClusterCoefficient
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    fullLengthMixedClusterConvolutionCoefficient B n k r =
      mixedClusterCoefficient B n d k r := by
  classical
  unfold fullLengthMixedClusterConvolutionCoefficient
  calc
    (∑ q : BoundedMixedClusterObject (n := n) B k r,
      if q.toLocalFactor.length = n then
        jointMarkedCoefficient B (n - q.toLocalFactor.length) d
          (removeMixedFactorContent k q.toLocalFactor)
          (removeMixedFactorMarkCounts r q.toLocalFactor)
      else 0) =
        ∑ q : BoundedMixedClusterObject (n := n) B k r,
          exactBoundedMixedClusterIndicator q := by
      apply Finset.sum_congr rfl
      intro q hq
      exact fullLengthMixedClusterSummand_eq_indicator B hm k r q
    _ = (exactBoundedMixedClusterObjects (n := n) B k r).card := by
      have hsum := Finset.sum_boole
        (R := ℕ)
        (fun q : BoundedMixedClusterObject (n := n) B k r =>
          IsExactBoundedMixedClusterObject q)
        (Finset.univ : Finset (BoundedMixedClusterObject
          (n := n) B k r))
      unfold exactBoundedMixedClusterIndicator
      change (∑ q : BoundedMixedClusterObject (n := n) B k r,
        if IsExactBoundedMixedClusterObject q then 1 else 0) =
          (Finset.univ.filter IsExactBoundedMixedClusterObject).card
      exact hsum
    _ = mixedClusterCoefficient B n d k r :=
      card_exactBoundedMixedClusterObjects_eq_mixedClusterCoefficient
        B k r

/-- The whole literal mixed cluster convolution is triangular in host length. -/
theorem mixedClusterConvolutionCoefficient_eq_mixedClusterCoefficient_add_lower
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterConvolutionCoefficient B n k r =
      mixedClusterCoefficient B n d k r +
      lowerMixedClusterConvolutionCoefficient B n k r := by
  rw [mixedClusterConvolutionCoefficient_eq_full_add_lower]
  rw [fullLengthMixedClusterConvolutionCoefficient_eq_mixedClusterCoefficient
    B hm]

/-- The existing successor recurrence with the cluster sum named as the
literal mixed cluster convolution. -/
theorem jointMarkedCoefficient_succ_mixedClusterConvolution_recurrence
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B (n + 1) d k r =
      (∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0) +
      mixedClusterConvolutionCoefficient B (n + 1) k r := by
  rw [jointMarkedCoefficient_succ_independent_cluster_recurrence
    B hm k r]
  rfl

/-- Exact multivariate triangular recurrence with the literal mixed-cluster
coefficient isolated from every strictly shorter head. -/
theorem jointMarkedCoefficient_mixedCluster_triangular_recurrence
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B (n + 1) d k r =
      (∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0) +
      mixedClusterCoefficient B (n + 1) d k r +
      lowerMixedClusterConvolutionCoefficient B (n + 1) k r := by
  rw [jointMarkedCoefficient_succ_mixedClusterConvolution_recurrence
    B hm]
  rw [mixedClusterConvolutionCoefficient_eq_mixedClusterCoefficient_add_lower
    B hm]
  omega

/-- Explicit coefficientwise uniqueness/subtraction formula for positive host
length.  Every term is a literal finite carrier already tied to the paper. -/
theorem mixedClusterCoefficient_succ_eq_jointMarked_sub_lower
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B (n + 1) d k r =
      jointMarkedCoefficient B (n + 1) d k r -
        (∑ a : Fin d,
          if 0 < k a then
            jointMarkedCoefficient B n d (removeSingletonContent k a) r
          else 0) -
        lowerMixedClusterConvolutionCoefficient B (n + 1) k r := by
  have h := jointMarkedCoefficient_mixedCluster_triangular_recurrence
    (n := n) B hm k r
  omega

end

section

/-! ## Merging incomparable positions in mixed clusters -/

/-- A deterministic key refining the literal mixed-window-poset order. -/
noncomputable def mixedWindowTopoKey
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (p : Fin n) : ℕ :=
  (mixedWindowLowerSet M p).card * n + p.val

theorem mixedWindowTopoKey_injective
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) :
    Function.Injective (mixedWindowTopoKey (n := n) M) := by
  intro p q h
  have hmod := congrArg (fun x => x % n) h
  simp [mixedWindowTopoKey, Nat.add_mod,
    Nat.mod_eq_of_lt p.isLt, Nat.mod_eq_of_lt q.isLt] at hmod
  exact Fin.ext hmod

theorem mixedWindowTopoKey_lt_of_mixedWindowPosetLess
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    {p q : Fin n} (hpq : MixedWindowPosetLess M p q) :
    mixedWindowTopoKey M p < mixedWindowTopoKey M q := by
  have hc := mixedWindowLowerSet_card_lt_of_less M hirr hpq
  unfold mixedWindowTopoKey
  calc
    (mixedWindowLowerSet M p).card * n + p.val <
        (mixedWindowLowerSet M p).card * n + n :=
      Nat.add_lt_add_left p.isLt _
    _ = ((mixedWindowLowerSet M p).card + 1) * n := by
      rw [Nat.add_mul]
      simp
    _ ≤ (mixedWindowLowerSet M q).card * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hc)
    _ ≤ (mixedWindowLowerSet M q).card * n + q.val :=
      Nat.le_add_right _ _

/-- Failure of chain comparability gives two distinct incomparable physical
positions of the actual mixed-window relation. -/
theorem exists_incomparable_of_not_mixedWindowPosetIsChain
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hnot : ¬ MixedWindowPosetIsChain (n := n) M) :
    ∃ a b : Fin n, a ≠ b ∧ ¬ MixedWindowPosetLess M a b ∧
      ¬ MixedWindowPosetLess M b a := by
  classical
  by_contra hnone
  apply hnot
  intro p q hpq
  by_cases hpq' : MixedWindowPosetLess M p q
  · exact Or.inl hpq'
  · by_cases hqp' : MixedWindowPosetLess M q p
    · exact Or.inr hqp'
    · exact (hnone ⟨p, q, hpq, hpq', hqp'⟩).elim

/-- The initial ideal used by the paper: all strict predecessors of either
chosen incomparable position. -/
noncomputable def mixedMergePredecessors
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (a b : Fin n) : Finset (Fin n) :=
  mixedWindowLowerSet M a ∪ mixedWindowLowerSet M b

theorem mem_mixedMergePredecessors_iff
    {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (a b p : Fin n) :
    p ∈ mixedMergePredecessors M a b ↔
      MixedWindowPosetLess M p a ∨ MixedWindowPosetLess M p b := by
  classical
  simp [mixedMergePredecessors, mem_mixedWindowLowerSet_iff]

theorem mixedMergePredecessors_isOrderIdeal
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B)) (a b : Fin n)
    {p q : Fin n} (hpq : MixedWindowPosetLess M p q)
    (hq : q ∈ mixedMergePredecessors M a b) :
    p ∈ mixedMergePredecessors M a b := by
  rw [mem_mixedMergePredecessors_iff] at hq ⊢
  rcases hq with hqa | hqb
  · exact Or.inl (Relation.TransGen.trans hpq hqa)
  · exact Or.inr (Relation.TransGen.trans hpq hqb)

theorem left_not_mem_mixedMergePredecessors
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hab : ¬ MixedWindowPosetLess M a b) :
    a ∉ mixedMergePredecessors M a b := by
  rw [mem_mixedMergePredecessors_iff]
  exact fun h => h.elim (hirr a) hab

theorem right_not_mem_mixedMergePredecessors
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hba : ¬ MixedWindowPosetLess M b a) :
    b ∉ mixedMergePredecessors M a b := by
  rw [mem_mixedMergePredecessors_iff]
  exact fun h => h.elim hba (hirr b)

end

section

/-! ### A strict labeling with one doubled letter -/

@[reducible] noncomputable def mixedWindowTopoLinearOrder {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : LinearOrder (Fin n) :=
  LinearOrder.lift' (mixedWindowTopoKey M) (mixedWindowTopoKey_injective M)

noncomputable def mixedMergeMiddle {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (a b : Fin n) : Finset (Fin n) :=
  mixedMergePredecessors M a b ∪ {a, b}

noncomputable def mixedMergeRemaining {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ \ mixedMergeMiddle M a b

theorem mixedMergePredecessors_disjoint_pair
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    Disjoint (mixedMergePredecessors M a b) ({a, b} : Finset (Fin n)) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hpab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpab
  rcases hpab with hpa | hpb
  · rw [hpa] at hp
    exact left_not_mem_mixedMergePredecessors M hirr a b hab hp
  · rw [hpb] at hp
    exact right_not_mem_mixedMergePredecessors M hirr a b hba hp

theorem mixedMergeMiddle_card
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    (mixedMergeMiddle M a b).card =
      (mixedMergePredecessors M a b).card + 2 := by
  classical
  unfold mixedMergeMiddle
  rw [Finset.card_union_of_disjoint
    (mixedMergePredecessors_disjoint_pair M hirr a b hab hba)]
  simp [hne]

theorem mixedMerge_card_decomposition
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    (mixedMergePredecessors M a b).card + 2 +
        (mixedMergeRemaining M a b).card = n := by
  classical
  have hmiddle := mixedMergeMiddle_card M hirr a b hne hab hba
  have hsub : mixedMergeMiddle M a b ⊆ (Finset.univ : Finset (Fin n)) :=
    fun p hp => Finset.mem_univ p
  have hrem : (mixedMergeRemaining M a b).card =
      n - (mixedMergeMiddle M a b).card := by
    unfold mixedMergeRemaining
    rw [Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr hsub]
  have hle : (mixedMergeMiddle M a b).card ≤ n := by
    simpa using Finset.card_le_card hsub
  rw [hrem, hmiddle]
  omega

theorem mem_mixedMergeRemaining_iff
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (a b p : Fin n) :
    p ∈ mixedMergeRemaining M a b ↔
      p ∉ mixedMergePredecessors M a b ∧ p ≠ a ∧ p ≠ b := by
  classical
  simp only [mixedMergeRemaining, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mixedMergeMiddle, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]

noncomputable def mixedWindowKeyRank {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) (p : Fin n) : ℕ :=
  (A.filter fun q => mixedWindowTopoKey M q < mixedWindowTopoKey M p).card

theorem mixedWindowKeyRank_lt_card {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) (p : Fin n) (hp : p ∈ A) :
    mixedWindowKeyRank M A p < A.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro q hq
    exact (Finset.mem_filter.mp hq).1
  · intro heq
    have hpin : p ∈ A.filter fun q =>
        mixedWindowTopoKey M q < mixedWindowTopoKey M p := by
      rw [heq]
      exact hp
    exact (lt_irrefl _ (Finset.mem_filter.mp hpin).2)

theorem mixedWindowKeyRank_lt_of_key_lt {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) (p q : Fin n)
    (hp : p ∈ A) (hkey : mixedWindowTopoKey M p < mixedWindowTopoKey M q) :
    mixedWindowKeyRank M A p < mixedWindowKeyRank M A q := by
  classical
  unfold mixedWindowKeyRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrA, hrp⟩
    exact Finset.mem_filter.mpr ⟨hrA, lt_trans hrp hkey⟩
  · intro heq
    have hpq : p ∈ A.filter fun r =>
        mixedWindowTopoKey M r < mixedWindowTopoKey M q :=
      Finset.mem_filter.mpr ⟨hp, hkey⟩
    have hpp : p ∈ A.filter fun r =>
        mixedWindowTopoKey M r < mixedWindowTopoKey M p := by
      rw [heq]
      exact hpq
    exact lt_irrefl _ (Finset.mem_filter.mp hpp).2

noncomputable def mixedWindowKeyRankFin {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) (p : A) : Fin A.card :=
  ⟨mixedWindowKeyRank M A p.1, mixedWindowKeyRank_lt_card M A p.1 p.2⟩

theorem mixedWindowKeyRankFin_injective {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) :
    Function.Injective (mixedWindowKeyRankFin M A) := by
  intro p q hpq
  apply Subtype.ext
  by_contra hpne
  have hkeyne : mixedWindowTopoKey M p.1 ≠ mixedWindowTopoKey M q.1 := by
    intro hkey
    exact hpne (mixedWindowTopoKey_injective M hkey)
  have hval := congrArg Fin.val hpq
  rcases lt_or_gt_of_ne hkeyne with hlt | hgt
  · have hrank := mixedWindowKeyRank_lt_of_key_lt M A p.1 q.1 p.2 hlt
    exact (ne_of_lt hrank) hval
  · have hrank := mixedWindowKeyRank_lt_of_key_lt M A q.1 p.1 q.2 hgt
    exact (ne_of_gt hrank) hval

theorem mixedWindowKeyRankFin_surjective {m n : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A : Finset (Fin n)) :
    Function.Surjective (mixedWindowKeyRankFin M A) := by
  exact (Fintype.bijective_iff_injective_and_card
    (mixedWindowKeyRankFin M A)).mpr
      ⟨mixedWindowKeyRankFin_injective M A, by simp⟩ |>.2

noncomputable def mixedMergePredecessorRank
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B)) (a b p : Fin n) : ℕ :=
  mixedWindowKeyRank M (mixedMergePredecessors M a b) p

noncomputable def mixedMergeRemainingRank
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B)) (a b p : Fin n) : ℕ :=
  mixedWindowKeyRank M (mixedMergeRemaining M a b) p

theorem mixedMergePredecessorRank_lt_card
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (a b p : Fin n) (hp : p ∈ mixedMergePredecessors M a b) :
    mixedMergePredecessorRank M a b p <
      (mixedMergePredecessors M a b).card :=
  mixedWindowKeyRank_lt_card M _ p hp

theorem mixedMergeRemainingRank_lt_card
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (a b p : Fin n) (hp : p ∈ mixedMergeRemaining M a b) :
    mixedMergeRemainingRank M a b p < (mixedMergeRemaining M a b).card :=
  mixedWindowKeyRank_lt_card M _ p hp

theorem mixedMergePredecessorRank_lt
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b p q : Fin n) (hp : p ∈ mixedMergePredecessors M a b)
    (_hq : q ∈ mixedMergePredecessors M a b)
    (hpq : MixedWindowPosetLess M p q) :
    mixedMergePredecessorRank M a b p <
      mixedMergePredecessorRank M a b q := by
  exact mixedWindowKeyRank_lt_of_key_lt M _ p q hp
    (mixedWindowTopoKey_lt_of_mixedWindowPosetLess M hirr hpq)

theorem mixedMergeRemainingRank_lt
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b p q : Fin n) (hp : p ∈ mixedMergeRemaining M a b)
    (_hq : q ∈ mixedMergeRemaining M a b)
    (hpq : MixedWindowPosetLess M p q) :
    mixedMergeRemainingRank M a b p <
      mixedMergeRemainingRank M a b q := by
  exact mixedWindowKeyRank_lt_of_key_lt M _ p q hp
    (mixedWindowTopoKey_lt_of_mixedWindowPosetLess M hirr hpq)

theorem mixedMergeRemaining_of_left_less
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b q : Fin n) (hab : ¬ MixedWindowPosetLess M a b)
    (haq : MixedWindowPosetLess M a q) :
    q ∈ mixedMergeRemaining M a b := by
  apply (mem_mixedMergeRemaining_iff M a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mixedMergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hirr a (Relation.TransGen.trans haq hqa)
    · exact hab (Relation.TransGen.trans haq hqb)
  · intro hqa
    subst q
    exact hirr a haq
  · intro hqb
    subst q
    exact hab haq
theorem mixedMergeRemaining_of_right_less
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b q : Fin n) (hba : ¬ MixedWindowPosetLess M b a)
    (hbq : MixedWindowPosetLess M b q) :
    q ∈ mixedMergeRemaining M a b := by
  apply (mem_mixedMergeRemaining_iff M a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [mem_mixedMergePredecessors_iff] at hq
    rcases hq with hqa | hqb
    · exact hba (Relation.TransGen.trans hbq hqa)
    · exact hirr b (Relation.TransGen.trans hbq hqb)
  · intro hqa
    subst q
    exact hba hbq
  · intro hqb
    subst q
    exact hirr b hbq

theorem mixedMergeRemaining_upward
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (a b p q : Fin n) (hp : p ∈ mixedMergeRemaining M a b)
    (hpq : MixedWindowPosetLess M p q) :
    q ∈ mixedMergeRemaining M a b := by
  rcases (mem_mixedMergeRemaining_iff M a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  apply (mem_mixedMergeRemaining_iff M a b q).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro hqD
    exact hpD (mixedMergePredecessors_isOrderIdeal M a b hpq hqD)
  · intro hqa
    subst q
    exact hpD ((mem_mixedMergePredecessors_iff M a b p).mpr (Or.inl hpq))
  · intro hqb
    subst q
    exact hpD ((mem_mixedMergePredecessors_iff M a b p).mpr (Or.inr hpq))

/-- The literal one-double word in the proof of Lemma `lem:merge`. -/
noncomputable def mixedNonChainMergeWord
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) : Word n (n - 1) :=
  fun p => by
    let D := mixedMergePredecessors M a b
    let R := mixedMergeRemaining M a b
    have hdecomp : D.card + 2 + R.card = n := by
      simpa [D, R] using mixedMerge_card_decomposition M hirr a b hne hab hba
    by_cases hpD : p ∈ D
    · exact ⟨mixedMergePredecessorRank M a b p, by
        have hr : mixedMergePredecessorRank M a b p < D.card := by
          simpa [D] using mixedMergePredecessorRank_lt_card M a b p hpD
        omega⟩
    · by_cases hpAB : p = a ∨ p = b
      · exact ⟨D.card, by omega⟩
      · have hpR : p ∈ R := by
          apply (mem_mixedMergeRemaining_iff M a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        exact ⟨D.card + 1 + mixedMergeRemainingRank M a b p, by
          have hr : mixedMergeRemainingRank M a b p < R.card := by
            simpa [R] using mixedMergeRemainingRank_lt_card M a b p hpR
          omega⟩

theorem mixedNonChainMergeWord_of_mem_predecessors
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a)
    (p : Fin n) (hp : p ∈ mixedMergePredecessors M a b) :
    (mixedNonChainMergeWord M hirr a b hne hab hba p).val =
      mixedMergePredecessorRank M a b p := by
  simp [mixedNonChainMergeWord, hp]

theorem mixedNonChainMergeWord_left
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    (mixedNonChainMergeWord M hirr a b hne hab hba a).val =
      (mixedMergePredecessors M a b).card := by
  have ha := left_not_mem_mixedMergePredecessors M hirr a b hab
  simp [mixedNonChainMergeWord, ha]

theorem mixedNonChainMergeWord_right
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    (mixedNonChainMergeWord M hirr a b hne hab hba b).val =
      (mixedMergePredecessors M a b).card := by
  have hb := right_not_mem_mixedMergePredecessors M hirr a b hba
  simp [mixedNonChainMergeWord, hb]

theorem mixedNonChainMergeWord_of_mem_remaining
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a)
    (p : Fin n) (hp : p ∈ mixedMergeRemaining M a b) :
    (mixedNonChainMergeWord M hirr a b hne hab hba p).val =
      (mixedMergePredecessors M a b).card + 1 +
        mixedMergeRemainingRank M a b p := by
  rcases (mem_mixedMergeRemaining_iff M a b p).mp hp with
    ⟨hpD, hpa, hpb⟩
  simp [mixedNonChainMergeWord, hpD, hpa, hpb]

theorem mixedNonChainMergeWord_strict_labeling
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    IsStrictMixedWindowLabeling M
      (mixedNonChainMergeWord M hirr a b hne hab hba) := by
  intro p q hpq
  change (mixedNonChainMergeWord M hirr a b hne hab hba p).val <
    (mixedNonChainMergeWord M hirr a b hne hab hba q).val
  let D := mixedMergePredecessors M a b
  let R := mixedMergeRemaining M a b
  by_cases hqD : q ∈ D
  · have hpD : p ∈ D := by
      exact mixedMergePredecessors_isOrderIdeal M a b hpq hqD
    rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD,
      mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba q hqD]
    exact mixedMergePredecessorRank_lt M hirr a b p q hpD hqD hpq
  · by_cases hpD : p ∈ D
    · have hpRank : mixedMergePredecessorRank M a b p < D.card := by
        simpa [D] using mixedMergePredecessorRank_lt_card M a b p hpD
      rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD]
      by_cases hqAB : q = a ∨ q = b
      · rcases hqAB with hqa | hqb
        · rw [hqa, mixedNonChainMergeWord_left M hirr a b hne hab hba]
          exact hpRank
        · rw [hqb, mixedNonChainMergeWord_right M hirr a b hne hab hba]
          exact hpRank
      · have hqR : q ∈ R := by
          apply (mem_mixedMergeRemaining_iff M a b q).mpr
          exact ⟨hqD, fun h => hqAB (Or.inl h),
            fun h => hqAB (Or.inr h)⟩
        rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba q hqR]
        have hpRank' : mixedMergePredecessorRank M a b p <
            (mixedMergePredecessors M a b).card := by
          simpa [D] using hpRank
        omega
    · by_cases hpAB : p = a ∨ p = b
      · rcases hpAB with hpa | hpb
        · have haq := hpq
          rw [hpa] at haq
          have hqR : q ∈ R :=
            mixedMergeRemaining_of_left_less M hirr a b q hab haq
          rw [hpa,
            mixedNonChainMergeWord_left M hirr a b hne hab hba,
            mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba q hqR]
          omega
        · have hbq := hpq
          rw [hpb] at hbq
          have hqR : q ∈ R :=
            mixedMergeRemaining_of_right_less M hirr a b q hba hbq
          rw [hpb,
            mixedNonChainMergeWord_right M hirr a b hne hab hba,
            mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba q hqR]
          omega
      · have hpR : p ∈ R := by
          apply (mem_mixedMergeRemaining_iff M a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h),
            fun h => hpAB (Or.inr h)⟩
        have hqR : q ∈ R := mixedMergeRemaining_upward M a b p q hpR hpq
        rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p hpR,
          mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba q hqR]
        exact Nat.add_lt_add_left
          (mixedMergeRemainingRank_lt M hirr a b p q hpR hqR hpq) _

noncomputable def mixedNonChainMergeRepeatedLetter
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) : Fin (n - 1) :=
  ⟨(mixedMergePredecessors M a b).card, by
    have hdecomp := mixedMerge_card_decomposition M hirr a b hne hab hba
    omega⟩

theorem mixedNonChainMergeWord_surjective
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    Function.Surjective (mixedNonChainMergeWord M hirr a b hne hab hba) := by
  intro j
  let D := mixedMergePredecessors M a b
  let R := mixedMergeRemaining M a b
  have hdecomp : D.card + 2 + R.card = n := by
    simpa [D, R] using mixedMerge_card_decomposition M hirr a b hne hab hba
  rcases lt_trichotomy j.val D.card with hj | hj | hj
  · let r : Fin D.card := ⟨j.val, hj⟩
    rcases mixedWindowKeyRankFin_surjective M D r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p.1 p.2]
    exact congrArg Fin.val hp
  · refine ⟨a, Fin.ext ?_⟩
    rw [mixedNonChainMergeWord_left M hirr a b hne hab hba]
    exact hj.symm
  · have hrlt : j.val - (D.card + 1) < R.card := by omega
    let r : Fin R.card := ⟨j.val - (D.card + 1), hrlt⟩
    rcases mixedWindowKeyRankFin_surjective M R r with ⟨p, hp⟩
    refine ⟨p.1, Fin.ext ?_⟩
    rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p.1 p.2]
    have hval : mixedMergeRemainingRank M a b p.1 =
        j.val - ((mixedMergePredecessors M a b).card + 1) := by
      simpa [mixedWindowKeyRankFin, mixedMergeRemainingRank, R, D] using
        congrArg Fin.val hp
    have hj' : (mixedMergePredecessors M a b).card < j.val := by
      simpa [D] using hj
    omega

theorem mixedNonChainMergeWord_eq_repeated_iff
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) (p : Fin n) :
    mixedNonChainMergeWord M hirr a b hne hab hba p =
        mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba ↔
      p = a ∨ p = b := by
  let D := mixedMergePredecessors M a b
  let R := mixedMergeRemaining M a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · have hr : mixedMergePredecessorRank M a b p < D.card := by
        simpa [D] using mixedMergePredecessorRank_lt_card M a b p hpD
      have hval := congrArg Fin.val hp
      rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD] at hval
      change mixedMergePredecessorRank M a b p = D.card at hval
      omega
    · by_cases hpAB : p = a ∨ p = b
      · exact hpAB
      · have hpR : p ∈ R := by
          apply (mem_mixedMergeRemaining_iff M a b p).mpr
          exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
        have hval := congrArg Fin.val hp
        rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p hpR] at hval
        change D.card + 1 + mixedMergeRemainingRank M a b p = D.card at hval
        omega
  · rintro (hpa | hpb)
    · apply Fin.ext
      rw [hpa]
      exact mixedNonChainMergeWord_left M hirr a b hne hab hba
    · apply Fin.ext
      rw [hpb]
      exact mixedNonChainMergeWord_right M hirr a b hne hab hba

theorem mixedNonChainMergeWord_repeated_content
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) :
    content (mixedNonChainMergeWord M hirr a b hne hab hba)
      (mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba) = 2 := by
  classical
  unfold content
  have hfilter :
      (Finset.univ.filter fun p : Fin n =>
        mixedNonChainMergeWord M hirr a b hne hab hba p =
          mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba) = {a, b} := by
    ext p
    simp [mixedNonChainMergeWord_eq_repeated_iff M hirr a b hne hab hba]
  rw [hfilter]
  exact Finset.card_pair hne

theorem mixedNonChainMergeWord_lt_repeated_iff
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) (p : Fin n) :
    mixedNonChainMergeWord M hirr a b hne hab hba p <
        mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba ↔
      p ∈ mixedMergePredecessors M a b := by
  let D := mixedMergePredecessors M a b
  let R := mixedMergeRemaining M a b
  constructor
  · intro hp
    by_contra hpD
    by_cases hpAB : p = a ∨ p = b
    · have heq := (mixedNonChainMergeWord_eq_repeated_iff
        M hirr a b hne hab hba p).mpr hpAB
      exact (lt_irrefl _ (heq ▸ hp))
    · have hpR : p ∈ R := by
        apply (mem_mixedMergeRemaining_iff M a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
      change (mixedNonChainMergeWord M hirr a b hne hab hba p).val <
        (mixedMergePredecessors M a b).card at hp
      rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p hpR] at hp
      omega
  · intro hpD
    change (mixedNonChainMergeWord M hirr a b hne hab hba p).val < D.card
    rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD]
    simpa [D] using mixedMergePredecessorRank_lt_card M a b p hpD

theorem mixedNonChainMergeWord_repeated_lt_iff
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) (p : Fin n) :
    mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba <
        mixedNonChainMergeWord M hirr a b hne hab hba p ↔
      p ∈ mixedMergeRemaining M a b := by
  let D := mixedMergePredecessors M a b
  let R := mixedMergeRemaining M a b
  constructor
  · intro hp
    by_cases hpD : p ∈ D
    · change D.card < (mixedNonChainMergeWord M hirr a b hne hab hba p).val at hp
      rw [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD] at hp
      have hr : mixedMergePredecessorRank M a b p < D.card := by
        simpa [D] using mixedMergePredecessorRank_lt_card M a b p hpD
      omega
    · by_cases hpAB : p = a ∨ p = b
      · have heq := (mixedNonChainMergeWord_eq_repeated_iff
          M hirr a b hne hab hba p).mpr hpAB
        exact (lt_irrefl _ (heq ▸ hp)).elim
      · apply (mem_mixedMergeRemaining_iff M a b p).mpr
        exact ⟨hpD, fun h => hpAB (Or.inl h), fun h => hpAB (Or.inr h)⟩
  · intro hpR
    change (mixedMergePredecessors M a b).card <
      (mixedNonChainMergeWord M hirr a b hne hab hba p).val
    rw [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p hpR]
    omega

theorem mixedNonChainMergeWord_injective_away_from_repeated
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) {p q : Fin n}
    (hp : mixedNonChainMergeWord M hirr a b hne hab hba p ≠
      mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba)
    (hpq : mixedNonChainMergeWord M hirr a b hne hab hba p =
      mixedNonChainMergeWord M hirr a b hne hab hba q) : p = q := by
  let w := mixedNonChainMergeWord M hirr a b hne hab hba
  let c := mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba
  rcases lt_trichotomy (w p) c with hpc | hpc | hcp
  · have hpD := (mixedNonChainMergeWord_lt_repeated_iff
      M hirr a b hne hab hba p).mp hpc
    have hqD := (mixedNonChainMergeWord_lt_repeated_iff
      M hirr a b hne hab hba q).mp (hpq ▸ hpc)
    have hrank : mixedWindowKeyRankFin M (mixedMergePredecessors M a b) ⟨p, hpD⟩ =
        mixedWindowKeyRankFin M (mixedMergePredecessors M a b) ⟨q, hqD⟩ := by
      apply Fin.ext
      change mixedMergePredecessorRank M a b p = mixedMergePredecessorRank M a b q
      have hval := congrArg Fin.val hpq
      simpa [mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba p hpD,
        mixedNonChainMergeWord_of_mem_predecessors M hirr a b hne hab hba q hqD] using hval
    exact congrArg Subtype.val
      (mixedWindowKeyRankFin_injective M (mixedMergePredecessors M a b) hrank)
  · exact (hp hpc).elim
  · have hpR := (mixedNonChainMergeWord_repeated_lt_iff
      M hirr a b hne hab hba p).mp hcp
    have hqR := (mixedNonChainMergeWord_repeated_lt_iff
      M hirr a b hne hab hba q).mp (hpq ▸ hcp)
    have hrank : mixedWindowKeyRankFin M (mixedMergeRemaining M a b) ⟨p, hpR⟩ =
        mixedWindowKeyRankFin M (mixedMergeRemaining M a b) ⟨q, hqR⟩ := by
      apply Fin.ext
      change mixedMergeRemainingRank M a b p = mixedMergeRemainingRank M a b q
      have hval := congrArg Fin.val hpq
      simpa [mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba p hpR,
        mixedNonChainMergeWord_of_mem_remaining M hirr a b hne hab hba q hqR] using hval
    exact congrArg Subtype.val
      (mixedWindowKeyRankFin_injective M (mixedMergeRemaining M a b) hrank)

theorem mixedNonChainMergeWord_other_content
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a)
    (j : Fin (n - 1))
    (hj : j ≠ mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba) :
    content (mixedNonChainMergeWord M hirr a b hne hab hba) j = 1 := by
  classical
  let w := mixedNonChainMergeWord M hirr a b hne hab hba
  let c := mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba
  rcases mixedNonChainMergeWord_surjective M hirr a b hne hab hba j with ⟨p, hpj⟩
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
      exact (mixedNonChainMergeWord_injective_away_from_repeated
        M hirr a b hne hab hba (p := p) (q := q)
          hpc (hpj.trans hq.symm)).symm
    · intro hq
      subst q
      exact hpj
  rw [hfilter]
  exact Finset.card_singleton p

theorem mixedNonChainMergeWord_content
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (a b : Fin n) (hne : a ≠ b)
    (hab : ¬ MixedWindowPosetLess M a b)
    (hba : ¬ MixedWindowPosetLess M b a) (j : Fin (n - 1)) :
    content (mixedNonChainMergeWord M hirr a b hne hab hba) j =
      singleRepeatContent
        (mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba) j := by
  by_cases hj : j = mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba
  · subst j
    rw [mixedNonChainMergeWord_repeated_content M hirr a b hne hab hba]
    exact (singleRepeatContent_self _).symm
  · rw [mixedNonChainMergeWord_other_content M hirr a b hne hab hba j hj]
    exact (singleRepeatContent_other hj).symm

/-- Manuscript Lemma `lem:merge`: every acyclic non-chain literal window
poset has a positive coefficient on alphabet `[n-1]` with exactly one doubled
letter. -/
theorem strictMixedWindowLabelContentCount_pos_singleRepeat_of_not_chain
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hnot : ¬ MixedWindowPosetIsChain (n := n) M) :
    ∃ c : Fin (n - 1),
      0 < strictMixedWindowLabelContentCount M n (n - 1)
        (singleRepeatContent c) := by
  classical
  rcases exists_incomparable_of_not_mixedWindowPosetIsChain M hnot with
    ⟨a, b, hne, hab, hba⟩
  let c := mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba
  refine ⟨c, ?_⟩
  unfold strictMixedWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨mixedNonChainMergeWord M hirr a b hne hab hba, ?_⟩
  simp only [Finset.mem_filter, strictMixedWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨mixedNonChainMergeWord_strict_labeling M hirr a b hne hab hba,
    mixedNonChainMergeWord_content M hirr a b hne hab hba⟩

/-- Second sentence of Lemma `lem:merge`: with a unique minimum, the positive
one-double coefficient can be chosen with doubled letter different from the
smallest alphabet letter (index `0` in Lean). -/
theorem strictMixedWindowLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hmin : MixedWindowPosetHasUniqueMinimum (n := n) M)
    (hnot : ¬ MixedWindowPosetIsChain (n := n) M) :
    ∃ c : Fin (n - 1), c.val ≠ 0 ∧
      0 < strictMixedWindowLabelContentCount M n (n - 1)
        (singleRepeatContent c) := by
  classical
  rcases hmin with ⟨z, hz⟩
  rcases exists_incomparable_of_not_mixedWindowPosetIsChain M hnot with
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
  have hzD : z ∈ mixedMergePredecessors M a b :=
    (mem_mixedMergePredecessors_iff M a b z).mpr (Or.inl (hz a hza.symm))
  let c := mixedNonChainMergeRepeatedLetter M hirr a b hne hab hba
  have hcne : c.val ≠ 0 := by
    change (mixedMergePredecessors M a b).card ≠ 0
    exact Finset.card_ne_zero.mpr ⟨z, hzD⟩
  refine ⟨c, hcne, ?_⟩
  unfold strictMixedWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨mixedNonChainMergeWord M hirr a b hne hab hba, ?_⟩
  simp only [Finset.mem_filter, strictMixedWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨mixedNonChainMergeWord_strict_labeling M hirr a b hne hab hba,
    mixedNonChainMergeWord_content M hirr a b hne hab hba⟩

end

section

/-! ### A positive coefficient away from the doubled minimum -/

/-- The exact cluster-coefficient symmetry needed in the manuscript's
`(ii) -> (iii)` step, before the marked-decomposition inversion transports
condition (ii) to connected mixed clusters. -/
def SatisfiesMixedClusterSingleRepeatTest
    {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ (N : ℕ) (r : PatternMember B → ℕ), 2 ≤ N →
    ∀ a b : Fin (N - 1),
      mixedClusterCoefficient B N (N - 1) (singleRepeatContent a) r =
        mixedClusterCoefficient B N (N - 1) (singleRepeatContent b) r

theorem mixedClusterCoefficient_pos_of_nonchain_markSet
    {m N : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (r : PatternMember B → ℕ) {M : Finset (MixedMark B)}
    (hM : M ∈ mixedClusterMarkSets B N r)
    (hnot : ¬ MixedWindowPosetIsChain (n := N) M) :
    ∃ c : Fin (N - 1), c.val ≠ 0 ∧
      0 < mixedClusterCoefficient B N (N - 1)
        (singleRepeatContent c) r := by
  classical
  have hdata := (mem_mixedClusterMarkSets_iff B N r M).mp hM
  have hmin : MixedWindowPosetHasUniqueMinimum (n := N) M :=
    mixed_cluster_firstPosition_uniqueMinimum M hm hfirst hdata.2.1
  rcases strictMixedWindowLabelContentCount_pos_singleRepeat_nonzero_of_not_chain
      M hdata.2.2.2 hmin hnot with ⟨c, hc0, hcpos⟩
  refine ⟨c, hc0, ?_⟩
  unfold mixedClusterCoefficient
  have hle := Finset.single_le_sum
    (f := fun T => strictMixedWindowLabelContentCount T N (N - 1)
      (singleRepeatContent c))
    (fun T hT => Nat.zero_le _) hM
  exact lt_of_lt_of_le hcpos hle

/-- The structural consumer in manuscript Theorem `thm:joint`: if every
fixed mixed-cluster multidegree has the one-double symmetry, then every
consistent oriented mixed cluster is a chain. -/
theorem mixed_windowPosetIsChain_of_clusterSingleRepeatTest_oriented
    {m N : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (htest : SatisfiesMixedClusterSingleRepeatTest B)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (r : PatternMember B → ℕ) {M : Finset (MixedMark B)}
    (hM : M ∈ mixedClusterMarkSets B N r) :
    MixedWindowPosetIsChain (n := N) M := by
  by_contra hnot
  have hdata := (mem_mixedClusterMarkSets_iff B N r M).mp hM
  have hmN : m ≤ N := hdata.2.1.1
  have hN : 2 ≤ N := by omega
  rcases mixedClusterCoefficient_pos_of_nonchain_markSet
      B hm hfirst r hM hnot with ⟨c, _hc0, hcpos⟩
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  have hsymm := htest N r hN c zero
  have hzero :=
    mixedClusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
      (N := N) B hm hN hfirst r
  change mixedClusterCoefficient B N (N - 1)
      (singleRepeatContent zero) r = 0 at hzero
  rw [hzero] at hsymm
  omega

end

section

/-! ### Permutation of the content coordinates -/

theorem jointOccurrenceCounts_standardizeWord
    {m n d : ℕ} (B : Finset (Pattern m))
    (A : Finset (Fin d)) (w : Word n d) (hw : ∀ p, w p ∈ A) :
    jointOccurrenceCounts B (standardizeWord A w hw) =
      jointOccurrenceCounts B w := by
  funext τ
  exact occurrenceCount_standardizeWord τ.1 A w hw

theorem jointOccurrenceCounts_destandardizeWord
    {m n d : ℕ} (B : Finset (Pattern m))
    (A : Finset (Fin d)) (v : Word n A.card) :
    jointOccurrenceCounts B (destandardizeWord A v) =
      jointOccurrenceCounts B v := by
  funext τ
  exact occurrenceCount_destandardizeWord τ.1 A v

/-- Exact order-preserving support relabeling of the complete joint-count
fiber. -/
theorem jointOccurrenceContentCount_eq_supportStandard
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (c : PatternMember B → ℕ) :
    jointOccurrenceContentCount B n d k c =
      jointOccurrenceContentCount B n (contentSupport k).card
        (supportStandardContent k) c := by
  classical
  unfold jointOccurrenceContentCount
  apply Finset.card_bij
    (fun w hw =>
      standardizeWord (contentSupport k) w
        (word_value_mem_contentSupport_of_content_eq
          ((Finset.mem_filter.mp
            (Finset.mem_filter.mp hw).1).2)))
  · intro w hw
    have hwContent : ∀ j, content w j = k j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    have hwCount : jointOccurrenceCounts B w = c :=
      (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,
        content_standardizeWord_of_content_eq hwContent⟩
    · rw [jointOccurrenceCounts_standardizeWord]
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
    have hvCount : jointOccurrenceCounts B v = c :=
      (Finset.mem_filter.mp hv).2
    let w := destandardizeWord (contentSupport k) v
    have hwContent : ∀ j, content w j = k j :=
      content_destandardizeWord_supportStandardContent k v hvContent
    have hwCount : jointOccurrenceCounts B w = c := by
      rw [jointOccurrenceCounts_destandardizeWord]
      exact hvCount
    have hw : w ∈ (wordsWithContent n d k).filter
        (fun u => jointOccurrenceCounts B u = c) := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hwContent⟩
      · exact hwCount
    refine ⟨w, hw, ?_⟩
    exact standardize_destandardizeWord (contentSupport k) v

theorem jointOccurrenceContentCount_castAlphabet
    {m n d e : ℕ} (B : Finset (Pattern m)) (hde : d = e)
    (k : Fin d → ℕ) (c : PatternMember B → ℕ) :
    jointOccurrenceContentCount B n d k c =
      jointOccurrenceContentCount B n e
        (fun j => k (Fin.cast hde.symm j)) c := by
  subst e
  rfl

/-- Condition (ii) makes every exact joint-count coefficient surviving modulo
the manuscript ideal invariant under coordinate permutations. -/
theorem jointSingleRepeatTest_jointOccurrenceContentCount_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k)
    (c : PatternMember B → ℕ) :
    jointOccurrenceContentCount B n d k c =
      jointOccurrenceContentCount B n d (permuteContent π k) c := by
  let l := permuteContent π k
  have hkstd := jointOccurrenceContentCount_eq_supportStandard
    (n := n) B k c
  have hlstd := jointOccurrenceContentCount_eq_supportStandard
    (n := n) B l c
  have hcard : (contentSupport l).card = (contentSupport k).card :=
    contentSupport_card_permuteContent π k
  rcases hk with hk | hk
  · have hl : IsSquarefreeContent l := squarefree_permuteContent π hk
    have hkone := supportStandardContent_eq_allOne_of_squarefree hk
    have hlone := supportStandardContent_eq_allOne_of_squarefree hl
    calc
      jointOccurrenceContentCount B n d k c =
          jointOccurrenceContentCount B n (contentSupport k).card
            (supportStandardContent k) c := hkstd
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (allOneContent (contentSupport k).card) c := by rw [hkone]
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (allOneContent (contentSupport l).card) c := by rw [hcard]
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (supportStandardContent l) c := by rw [hlone]
      _ = jointOccurrenceContentCount B n d l c := hlstd.symm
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
    have htestab := htest (contentSupport k).card n hpos a b' c
    calc
      jointOccurrenceContentCount B n d k c =
          jointOccurrenceContentCount B n (contentSupport k).card
            (supportStandardContent k) c := hkstd
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (singleRepeatContent a) c := by rw [hka]
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (singleRepeatContent b') c := htestab
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (singleRepeatContent b) c := by
        rw [jointOccurrenceContentCount_castAlphabet B hcard.symm]
        congr 2
        funext j
        simp [singleRepeatContent, b']
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (supportStandardContent l) c := by rw [hlb]
      _ = jointOccurrenceContentCount B n d l c := hlstd.symm

/-- The joint marked series inherits the exact surviving-content symmetry. -/
theorem jointSingleRepeatTest_jointMarkedCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      jointMarkedCoefficient B n d (permuteContent π k) r := by
  apply jointMarkedCoefficient_eq_of_jointOccurrenceContentCount_eq
  intro c
  exact jointSingleRepeatTest_jointOccurrenceContentCount_permute_of_surviving
    htest k π hk c

/-- Coordinate permutation of the complete mixed lower-head statistics. -/
def lowerMixedClusterStatisticsPermEquiv
    {m n d : ℕ} (π : Equiv.Perm (Fin d))
    (B : Finset (Pattern m)) (k : Fin d → ℕ)
    (r : PatternMember B → ℕ) :
    LowerMixedClusterStatistics (n := n) B k r ≃
      LowerMixedClusterStatistics (n := n) B (permuteContent π k) r :=
  Equiv.prodCongr (Equiv.refl _) <|
    Equiv.prodCongr (boundedContentPermEquiv π k) (Equiv.refl _)

/-- The literal singleton-head sum transports on every surviving target. -/
theorem jointSingleRepeatTest_singletonHeadSum_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    (∑ a : Fin d,
      if 0 < k a then
        jointMarkedCoefficient B n d (removeSingletonContent k a) r
      else 0) =
    ∑ a : Fin d,
      if 0 < permuteContent π k a then
        jointMarkedCoefficient B n d
          (removeSingletonContent (permuteContent π k) a) r
      else 0 := by
  nth_rewrite 2 [← Equiv.sum_comp π]
  apply Fintype.sum_congr
  intro a
  simp only [permuteContent, Equiv.symm_apply_apply]
  by_cases ha : 0 < k a
  · rw [ite_eq_left ha, ite_eq_left ha]
    rw [removeSingletonContent_permute]
    apply jointSingleRepeatTest_jointMarkedCoefficient_permute_of_surviving
      htest
    apply quotientSurviving_of_le hk
    intro j
    by_cases hja : j = a
    · simp [removeSingletonContent, hja]
    · simp [removeSingletonContent, hja]
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- If every strictly shorter literal mixed-cluster coefficient transports,
then the grouped strict-lower convolution transports at the current length. -/
theorem jointSingleRepeatTest_lowerMixedClusterConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ)
    (hcluster : ∀ (N : ℕ), N < n →
      ∀ (c : Fin d → ℕ) (s : PatternMember B → ℕ),
        IsQuotientSurvivingContent c →
        mixedClusterCoefficient B N d c s =
          mixedClusterCoefficient B N d (permuteContent π c) s) :
    lowerMixedClusterConvolutionCoefficient B n k r =
      lowerMixedClusterConvolutionCoefficient B n
        (permuteContent π k) r := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics,
    lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  classical
  apply Fintype.sum_equiv
    (lowerMixedClusterStatisticsPermEquiv π B k r)
  rintro ⟨N, h, s⟩
  simp only [lowerMixedClusterStatisticsPermEquiv, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, boundedContentPermEquiv, Equiv.coe_fn_mk]
  rw [permuteBoundedContent_toContent,
    permuteBoundedContent_residual]
  rw [hcluster N.val N.isLt h.toContent s.toMultidegree
    (boundedContent_toContent_surviving hk h)]
  rw [jointSingleRepeatTest_jointMarkedCoefficient_permute_of_surviving
    htest (BoundedContent.residual k h) π
    (boundedContent_residual_surviving hk h) s.residual]

/-- Positive pattern length excludes a mixed cluster of host length zero. -/
theorem mixedClusterCoefficient_zero_of_patternLength_pos
    {m d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B 0 d k r = 0 := by
  classical
  unfold mixedClusterCoefficient
  apply Finset.sum_eq_zero
  intro M hM
  have hdata := (mem_mixedClusterMarkSets_iff B 0 r M).mp hM
  have hm0 := hdata.2.1.1
  omega

/-- Condition (ii) determines every surviving coefficient of the actual
mixed-cluster series by the literal multivariate triangular inverse. -/
theorem jointSingleRepeatTest_mixedClusterCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B) (hm : 0 < m)
    {d n : ℕ} (k : Fin d → ℕ) (π : Equiv.Perm (Fin d))
    (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B n d k r =
      mixedClusterCoefficient B n d (permuteContent π k) r := by
  induction n using Nat.strong_induction_on generalizing k r with
  | h n ih =>
      cases n with
      | zero =>
          rw [mixedClusterCoefficient_zero_of_patternLength_pos B hm,
            mixedClusterCoefficient_zero_of_patternLength_pos B hm]
      | succ n =>
          rw [mixedClusterCoefficient_succ_eq_jointMarked_sub_lower
              B hm k r,
            mixedClusterCoefficient_succ_eq_jointMarked_sub_lower
              B hm (permuteContent π k) r]
          rw [jointSingleRepeatTest_jointMarkedCoefficient_permute_of_surviving
            htest k π hk r]
          rw [jointSingleRepeatTest_singletonHeadSum_permute_of_surviving
            htest k π hk r]
          rw [jointSingleRepeatTest_lowerMixedClusterConvolutionCoefficient_permute_of_surviving
            htest k π hk r]
          intro N hN c s hc
          exact ih N (by omega) c hc s

/-- Manuscript condition (ii) transports to exact one-double symmetry of every
literal mixed-cluster coefficient. -/
theorem jointSingleRepeatTest_implies_mixedClusterSingleRepeatTest
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTest B) (hm : 0 < m) :
    SatisfiesMixedClusterSingleRepeatTest B := by
  intro N r hN a b
  let π : Equiv.Perm (Fin (N - 1)) := Equiv.swap a b
  have hk : IsQuotientSurvivingContent (singleRepeatContent a) := by
    exact Or.inr ⟨a, by simp [singleRepeatContent], by
      intro j hja
      simp [singleRepeatContent, hja]⟩
  have h := jointSingleRepeatTest_mixedClusterCoefficient_permute_of_surviving
    htest hm (n := N) (singleRepeatContent a) π hk r
  rw [permuteContent_swap_singleRepeatContent a b] at h
  exact h

end

section

/-! ### The joint single-repeat test forces chain clusters -/

/-- Under the common first-position orientation, the manuscript joint
single-repeat condition forces every consistent connected mixed cluster to be
a chain. -/
theorem jointSingleRepeatTest_implies_mixedChainFamily
    {m : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (htest : SatisfiesJointSingleRepeatTest B) :
    IsMixedChainFamily B := by
  intro N M hcluster hirr
  let r : PatternMember B → ℕ := mixedMarkCounts M
  have hsubset : M ⊆ mixedAvailableMarks B N := by
    intro z hz
    apply (mem_mixedAvailableMarks_iff B N z).mpr
    apply mem_availableStarts_iff.mpr
    apply hcluster.2.2.2.1 z.2
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hM : M ∈ mixedClusterMarkSets B N r := by
    apply (mem_mixedClusterMarkSets_iff B N r M).mpr
    exact ⟨hsubset, hcluster, rfl, hirr⟩
  exact mixed_windowPosetIsChain_of_clusterSingleRepeatTest_oriented
    (N := N) B hm
    (jointSingleRepeatTest_implies_mixedClusterSingleRepeatTest
      htest (by omega)) hfirst r hM

end

section

/-! ## Chain clusters and content symmetry -/

theorem strictMixedWindowLabeling_injective_of_chain
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (hlabel : IsStrictMixedWindowLabeling M w) : Function.Injective w := by
  intro p q hpq
  by_contra hpqne
  rcases hchain p q hpqne with hpqlt | hqplt
  · exact (ne_of_lt (hlabel p q hpqlt)) hpq
  · exact (ne_of_lt (hlabel q p hqplt)) hpq.symm
theorem mixedWindowRankWord_injective
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) :
    Function.Injective (mixedWindowRankWord M hirr) := by
  exact strictMixedWindowLabeling_injective_of_chain M
    (mixedWindowRankWord M hirr) hchain
    (mixedWindowRankWord_strict_labeling M hirr)

theorem mixedWindowRankWord_content_one
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) (j : Fin n) :
    content (mixedWindowRankWord M hirr) j = 1 := by
  classical
  have hinj := mixedWindowRankWord_injective M hirr hchain
  have hsurj : Function.Surjective (mixedWindowRankWord M hirr) :=
    Finite.surjective_of_injective hinj
  rcases hsurj j with ⟨p, hp⟩
  unfold content
  have hfilter :
      (Finset.univ.filter fun q : Fin n =>
        mixedWindowRankWord M hirr q = j) = {p} := by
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

theorem strictMixedWindowLabelContentCount_pos_all_one
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) :
    0 < strictMixedWindowLabelContentCount M n n (fun _ => 1) := by
  classical
  unfold strictMixedWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨mixedWindowRankWord M hirr, ?_⟩
  simp only [Finset.mem_filter, strictMixedWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨mixedWindowRankWord_strict_labeling M hirr,
    mixedWindowRankWord_content_one M hirr hchain⟩

theorem mixedWindowPosetLess_iff_rank_lt
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) (p q : Fin n) :
    MixedWindowPosetLess M p q ↔
      mixedWindowRankWord M hirr p < mixedWindowRankWord M hirr q := by
  constructor
  · exact mixedWindowLowerSet_card_lt_of_less M hirr
  · intro hpq
    have hpqne : p ≠ q := by
      intro heq
      subst q
      exact (lt_irrefl _ hpq)
    rcases hchain p q hpqne with hpqRel | hqpRel
    · exact hpqRel
    · have hreverse := mixedWindowLowerSet_card_lt_of_less M hirr hqpRel
      exact (lt_asymm hpq hreverse).elim

theorem mixedWindowPosetLess_iff_label_lt
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (w : Word n d) (hlabel : IsStrictMixedWindowLabeling M w)
    (p q : Fin n) :
    MixedWindowPosetLess M p q ↔ w p < w q := by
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

theorem strictMixedWindowLabeling_lower_value_card
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (w : Word n n) (hlabel : IsStrictMixedWindowLabeling M w)
    (p : Fin n) :
    (Finset.univ.filter fun q : Fin n => w q < w p).card = (w p).val := by
  classical
  have hinj := strictMixedWindowLabeling_injective_of_chain M w hchain hlabel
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

theorem strictMixedWindowLabeling_eq_rankWord
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (w : Word n n) (hlabel : IsStrictMixedWindowLabeling M w) :
    w = mixedWindowRankWord M hirr := by
  funext p
  apply Fin.ext
  have hset : mixedWindowLowerSet M p =
      Finset.univ.filter fun q : Fin n => w q < w p := by
    ext q
    simp only [mem_mixedWindowLowerSet_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact mixedWindowPosetLess_iff_label_lt M hchain w hlabel q p
  calc
    (w p).val = (Finset.univ.filter fun q : Fin n => w q < w p).card :=
      (strictMixedWindowLabeling_lower_value_card M hchain w hlabel p).symm
    _ = (mixedWindowLowerSet M p).card := congrArg Finset.card hset.symm
    _ = (mixedWindowRankWord M hirr p).val := rfl

theorem strictMixedWindowLabelContentCount_all_one
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) :
    strictMixedWindowLabelContentCount M n n (fun _ => 1) = 1 := by
  classical
  unfold strictMixedWindowLabelContentCount
  have hset :
      (strictMixedWindowLabelWords M n n).filter
          (fun w => ∀ j, content w j = 1) =
        {mixedWindowRankWord M hirr} := by
    ext w
    simp only [Finset.mem_filter, strictMixedWindowLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictMixedWindowLabeling_eq_rankWord M hirr hchain w hw.1
    · intro hw
      subst w
      exact ⟨mixedWindowRankWord_strict_labeling M hirr,
        mixedWindowRankWord_content_one M hirr hchain⟩
  rw [hset]
  exact Finset.card_singleton _

noncomputable def mixedWindowSupportWord
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (A : Finset (Fin d)) (hA : A.card = n) : Word n d :=
  fun p => A.orderEmbOfFin hA (mixedWindowRankWord M hirr p)

theorem mixedWindowSupportWord_strict_labeling
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (A : Finset (Fin d)) (hA : A.card = n) :
    IsStrictMixedWindowLabeling M
      (mixedWindowSupportWord M hirr A hA) := by
  intro p q hpq
  exact (A.orderEmbOfFin hA).lt_iff_lt.mpr
    (mixedWindowLowerSet_card_lt_of_less M hirr hpq)

theorem mixedWindowSupportWord_injective
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Function.Injective (mixedWindowSupportWord M hirr A hA) := by
  exact strictMixedWindowLabeling_injective_of_chain M
    (mixedWindowSupportWord M hirr A hA) hchain
    (mixedWindowSupportWord_strict_labeling M hirr A hA)

theorem mixedWindowSupportWord_range
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n) :
    Finset.univ.image (mixedWindowSupportWord M hirr A hA) = A := by
  classical
  have hrankSurj : Function.Surjective (mixedWindowRankWord M hirr) :=
    Finite.surjective_of_injective
      (mixedWindowRankWord_injective M hirr hchain)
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
    change A.orderEmbOfFin hA (mixedWindowRankWord M hirr p) = j
    rw [hp]
    exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨j, hj⟩)

theorem mixedWindowSupportWord_content
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n) (j : Fin d) :
    content (mixedWindowSupportWord M hirr A hA) j =
      if j ∈ A then 1 else 0 := by
  classical
  let w := mixedWindowSupportWord M hirr A hA
  have hinj : Function.Injective w :=
    mixedWindowSupportWord_injective M hirr hchain A hA
  by_cases hj : j ∈ A
  · have hjRange : j ∈ Finset.univ.image w := by
      rw [mixedWindowSupportWord_range M hirr hchain A hA]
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
      rw [mixedWindowSupportWord_range M hirr hchain A hA] at hpRange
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

theorem strictMixedWindowLabelContentCount_pos_support
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n) :
    0 < strictMixedWindowLabelContentCount M n d
      (fun j => if j ∈ A then 1 else 0) := by
  classical
  unfold strictMixedWindowLabelContentCount
  apply Finset.card_pos.mpr
  refine ⟨mixedWindowSupportWord M hirr A hA, ?_⟩
  simp only [Finset.mem_filter, strictMixedWindowLabelWords,
    Finset.mem_univ, true_and]
  exact ⟨mixedWindowSupportWord_strict_labeling M hirr A hA,
    mixedWindowSupportWord_content M hirr hchain A hA⟩

theorem strictMixedWindowLabeling_mem_support_of_content
    {m n d : ℕ} {B : Finset (Pattern m)} (_M : Finset (MixedMark B))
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

theorem strictMixedWindowLabeling_eq_supportWord
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n)
    (w : Word n d) (hlabel : IsStrictMixedWindowLabeling M w)
    (hcontent : ∀ j, content w j = if j ∈ A then 1 else 0) :
    w = mixedWindowSupportWord M hirr A hA := by
  let wA : Word n n := fun p =>
    (A.orderIsoOfFin hA).symm
      ⟨w p, strictMixedWindowLabeling_mem_support_of_content
        M w A hcontent p⟩
  have hlabelA : IsStrictMixedWindowLabeling M wA := by
    intro p q hpq
    exact (A.orderIsoOfFin hA).symm.lt_iff_lt.mpr (hlabel p q hpq)
  have heq : wA = mixedWindowRankWord M hirr :=
    strictMixedWindowLabeling_eq_rankWord M hirr hchain wA hlabelA
  funext p
  have hp := congrFun heq p
  have hp' : (A.orderIsoOfFin hA).symm
        ⟨w p, strictMixedWindowLabeling_mem_support_of_content
          M w A hcontent p⟩ =
      mixedWindowRankWord M hirr p := by
    simpa [wA] using hp
  calc
    w p = ((A.orderIsoOfFin hA)
        ((A.orderIsoOfFin hA).symm
          ⟨w p, strictMixedWindowLabeling_mem_support_of_content
            M w A hcontent p⟩)).val := by
      exact congrArg Subtype.val
        ((A.orderIsoOfFin hA).apply_symm_apply
          ⟨w p, strictMixedWindowLabeling_mem_support_of_content
            M w A hcontent p⟩).symm
    _ = ((A.orderIsoOfFin hA)
        (mixedWindowRankWord M hirr p)).val := by rw [hp']
    _ = mixedWindowSupportWord M hirr A hA p := rfl

theorem strictMixedWindowLabelContentCount_support
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (A : Finset (Fin d)) (hA : A.card = n) :
    strictMixedWindowLabelContentCount M n d
      (fun j => if j ∈ A then 1 else 0) = 1 := by
  classical
  unfold strictMixedWindowLabelContentCount
  have hset :
      (strictMixedWindowLabelWords M n d).filter
          (fun w => ∀ j, content w j = if j ∈ A then 1 else 0) =
        {mixedWindowSupportWord M hirr A hA} := by
    ext w
    simp only [Finset.mem_filter, strictMixedWindowLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      exact strictMixedWindowLabeling_eq_supportWord M hirr hchain
        A hA w hw.1 hw.2
    · intro hw
      subst w
      exact ⟨mixedWindowSupportWord_strict_labeling M hirr A hA,
        mixedWindowSupportWord_content M hirr hchain A hA⟩
  rw [hset]
  exact Finset.card_singleton _

theorem strictMixedWindowLabeling_content_eq_rangeIndicator
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (w : Word n d) (hlabel : IsStrictMixedWindowLabeling M w)
    (j : Fin d) :
    content w j = if j ∈ Finset.univ.image w then 1 else 0 := by
  classical
  have hinj := strictMixedWindowLabeling_injective_of_chain M w hchain hlabel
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

theorem strictMixedWindowLabeling_range_card_eq
    {m n d : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (w : Word n d)
    (hchain : MixedWindowPosetIsChain (n := n) M)
    (hlabel : IsStrictMixedWindowLabeling M w) :
    (Finset.univ.image w).card = n := by
  classical
  rw [Finset.card_image_of_injective _
    (strictMixedWindowLabeling_injective_of_chain M w hchain hlabel)]
  simp

theorem strictMixedWindowLabelContentCount_eq_elementary
    {m n d : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (hchain : MixedWindowPosetIsChain (n := n) M) (k : Fin d → ℕ) :
    strictMixedWindowLabelContentCount M n d k =
      elementaryContentCoefficient n k := by
  classical
  unfold elementaryContentCoefficient
  by_cases hsupport : ∃ A : Finset (Fin d), A.card = n ∧
      k = fun j => if j ∈ A then 1 else 0
  · rcases hsupport with ⟨A, hA, rfl⟩
    rw [ite_eq_left]
    exact strictMixedWindowLabelContentCount_support M hirr hchain A hA
    exact ⟨A, hA, rfl⟩
  · rw [ite_eq_right hsupport]
    unfold strictMixedWindowLabelContentCount
    rw [Finset.card_eq_zero]
    ext w
    constructor
    · intro hw
      simp only [Finset.mem_filter, strictMixedWindowLabelWords,
        Finset.mem_univ, true_and] at hw
      let A := Finset.univ.image w
      have hA : A.card = n :=
        strictMixedWindowLabeling_range_card_eq M w hchain hw.1
      have hk : k = fun j => if j ∈ A then 1 else 0 := by
        funext j
        exact (hw.2 j).symm.trans
          (strictMixedWindowLabeling_content_eq_rangeIndicator
            M hchain w hw.1 j)
      exact (hsupport ⟨A, hA, hk⟩).elim
    · intro hw
      simp at hw

end

section

/-! ### Chain labelings on individual factors -/

theorem IsMixedChainFamily.localFactor_windowPosetIsChain
    {m d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (F : MixedLocalFactor B d) :
    MixedWindowPosetIsChain (n := F.length) F.marks := by
  cases F with
  | singleton a =>
      change MixedWindowPosetIsChain (n := 1)
        (∅ : Finset (MixedMark B))
      intro p q hpq
      exact (hpq (Subsingleton.elim p q)).elim
  | cluster N M hstarts word hocc =>
      exact hchain M hstarts
        (mixedWindowPosetLess_irrefl_of_labeling M word
          (mixed_selected_occurrences_strict_labeling M word hocc))

/-- Every literal mixed factor contributes exactly the elementary coefficient
of its physical length.  All pattern labels remain in `F.marks` throughout. -/
theorem IsMixedChainFamily.localFactor_strictLabelContentCount_eq_elementary
    {m d e : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (F : MixedLocalFactor B d)
    (k : Fin e → ℕ) :
    strictMixedWindowLabelContentCount F.marks F.length e k =
      elementaryContentCoefficient F.length k := by
  have hirr : ∀ p : Fin F.length,
      ¬ MixedWindowPosetLess F.marks p p :=
    mixedWindowPosetLess_irrefl_of_labeling F.marks F.word
      (mixed_selected_occurrences_strict_labeling F.marks F.word
        F.selected_occurs)
  exact strictMixedWindowLabelContentCount_eq_elementary F.marks hirr
    (hchain.localFactor_windowPosetIsChain F) k

end

section

/-! ### Relabeling a fixed factor sequence -/

abbrev MixedFactorRelabeling
    {m e : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (d : ℕ) :=
  {w : Word F.length d // ∀ z ∈ F.marks, OccurrenceAt z.1.1 w z.2}

def MixedFactorSequenceRelabeling
    {m e : ℕ} {B : Finset (Pattern m)} (d : ℕ) :
    List (MixedLocalFactor B e) → Type
  | [] => PUnit
  | F :: Fs =>
      MixedFactorRelabeling F d × MixedFactorSequenceRelabeling d Fs

noncomputable instance mixedFactorRelabelingFintype
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) : Fintype (MixedFactorRelabeling F d) :=
  Fintype.ofFinite _

noncomputable instance mixedFactorSequenceRelabelingFintype
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) :
    Fintype (MixedFactorSequenceRelabeling d Fs) := by
  induction Fs with
  | nil =>
      simp only [MixedFactorSequenceRelabeling]
      infer_instance
  | cons F Fs ih =>
      simp only [MixedFactorSequenceRelabeling]
      infer_instance

def mixedFactorSequenceRelabelingWord
    {m e d : ℕ} {B : Finset (Pattern m)} :
    (Fs : List (MixedLocalFactor B e)) →
      MixedFactorSequenceRelabeling d Fs →
      Word ((Fs.map MixedLocalFactor.length).sum) d
  | [], _ => fun p => Fin.elim0 p
  | _F :: Fs, q =>
      appendWord q.1.1 (mixedFactorSequenceRelabelingWord Fs q.2)

/-- Global constraint carrier for the exact recursively shifted labelled mark
set of the fixed factor list. -/
abbrev MixedFactorSequenceConstraintWord
    {m e : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (d : ℕ) :=
  {w : Word ((Fs.map MixedLocalFactor.length).sum) d //
    ∀ z ∈ mixedLocalFactorSequenceMarksRec Fs,
      OccurrenceAt z.1.1 w z.2}

def mixedFactorSequenceWordHead
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (w : Word (((F :: Fs).map MixedLocalFactor.length).sum) d) :
    Word F.length d :=
  fun p => w ⟨p.val, by simp; omega⟩

def mixedFactorSequenceWordTail
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (w : Word (((F :: Fs).map MixedLocalFactor.length).sum) d) :
    Word ((Fs.map MixedLocalFactor.length).sum) d :=
  fun p => w ⟨F.length + p.val, by simp⟩

theorem append_mixedFactorSequenceWordHead_tail
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (w : Word (((F :: Fs).map MixedLocalFactor.length).sum) d) :
    appendWord (mixedFactorSequenceWordHead F Fs w)
      (mixedFactorSequenceWordTail F Fs w) = w := by
  funext p
  by_cases hp : p.val < F.length
  · simp [appendWord, mixedFactorSequenceWordHead, hp]
    rfl
  · have htail : p.val - F.length <
        (Fs.map MixedLocalFactor.length).sum := by
      have hpLt : p.val < F.length +
          (Fs.map MixedLocalFactor.length).sum := p.isLt
      omega
    let q : Fin ((Fs.map MixedLocalFactor.length).sum) :=
      ⟨p.val - F.length, htail⟩
    have hpEq : F.length + q.val = p.val := by
      dsimp [q]
      omega
    rw [show p = ⟨F.length + q.val, by omega⟩ from Fin.ext hpEq.symm]
    rw [appendWord_right]
    simp [mixedFactorSequenceWordTail, q]
    rfl

theorem occurrenceAt_mixedFactorSequenceWordHead
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (w : Word (((F :: Fs).map MixedLocalFactor.length).sum) d)
    (z : MixedMark B) (hz : z.2 + m ≤ F.length)
    (hocc : OccurrenceAt z.1.1 w z.2) :
    OccurrenceAt z.1.1 (mixedFactorSequenceWordHead F Fs w) z.2 := by
  refine ⟨hz, ?_⟩
  intro a b
  simpa [mixedFactorSequenceWordHead] using hocc.2 a b

theorem occurrenceAt_mixedFactorSequenceWordTail
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (w : Word (((F :: Fs).map MixedLocalFactor.length).sum) d)
    (z : MixedMark B)
    (hocc : OccurrenceAt z.1.1 w (F.length + z.2)) :
    OccurrenceAt z.1.1 (mixedFactorSequenceWordTail F Fs w) z.2 := by
  have hbound' : F.length + z.2 + m ≤
      F.length + (Fs.map MixedLocalFactor.length).sum := by
    simpa only [List.map_cons, List.sum_cons] using hocc.1
  refine ⟨by omega, ?_⟩
  intro a b
  simpa [mixedFactorSequenceWordTail, Nat.add_assoc] using hocc.2 a b

noncomputable def mixedFactorSequenceRelabelingOfConstraintWord
    {m e d : ℕ} {B : Finset (Pattern m)} :
    (Fs : List (MixedLocalFactor B e)) →
      MixedFactorSequenceConstraintWord Fs d →
      MixedFactorSequenceRelabeling d Fs
  | [], _ => PUnit.unit
  | F :: Fs, q =>
      let head : MixedFactorRelabeling F d :=
        ⟨mixedFactorSequenceWordHead F Fs q.1, by
          intro z hz
          have hzGlobal : z ∈ mixedLocalFactorSequenceMarksRec (F :: Fs) := by
            exact Finset.mem_union.mpr (Or.inl hz)
          exact occurrenceAt_mixedFactorSequenceWordHead F Fs q.1 z
            ((F.selected_occurs z hz).1) (q.2 z hzGlobal)⟩
      let tail : MixedFactorSequenceConstraintWord Fs d :=
        ⟨mixedFactorSequenceWordTail F Fs q.1, by
          intro z hz
          have hzShift : (z.1, F.length + z.2) ∈
              shiftMixedMarks F.length
                (mixedLocalFactorSequenceMarksRec Fs) := by
            exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
          have hzGlobal : (z.1, F.length + z.2) ∈
              mixedLocalFactorSequenceMarksRec (F :: Fs) :=
            Finset.mem_union.mpr (Or.inr hzShift)
          exact occurrenceAt_mixedFactorSequenceWordTail F Fs q.1 z
            (q.2 (z.1, F.length + z.2) hzGlobal)⟩
      (head, mixedFactorSequenceRelabelingOfConstraintWord Fs tail)

theorem mixedFactorSequenceRelabelingWord_constraints
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e))
    (q : MixedFactorSequenceRelabeling d Fs) :
    ∀ z ∈ mixedLocalFactorSequenceMarksRec Fs,
      OccurrenceAt z.1.1 (mixedFactorSequenceRelabelingWord Fs q) z.2 := by
  induction Fs with
  | nil =>
      intro z hz
      simp [mixedLocalFactorSequenceMarksRec] at hz
  | cons F Fs ih =>
      intro z hz
      simp only [mixedLocalFactorSequenceMarksRec, Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact occurrenceAt_appendWord_left z.1.1 q.1.1
          (mixedFactorSequenceRelabelingWord Fs q.2) z.2
          (q.1.2 z hz)
      · rcases Finset.mem_image.mp hz with ⟨y, hy, hyz⟩
        have htail := occurrenceAt_appendWord_right y.1.1 q.1.1
          (mixedFactorSequenceRelabelingWord Fs q.2) y.2
          (ih q.2 y hy)
        subst z
        simpa only [mixedFactorSequenceRelabelingWord] using! htail

noncomputable def mixedFactorSequenceRelabelingToConstraintWord
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e))
    (q : MixedFactorSequenceRelabeling d Fs) :
    MixedFactorSequenceConstraintWord Fs d :=
  ⟨mixedFactorSequenceRelabelingWord Fs q,
    mixedFactorSequenceRelabelingWord_constraints Fs q⟩

theorem mixedFactorSequenceRelabeling_split_fold
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e))
    (q : MixedFactorSequenceRelabeling d Fs) :
    mixedFactorSequenceRelabelingOfConstraintWord Fs
      (mixedFactorSequenceRelabelingToConstraintWord Fs q) = q := by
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
          (mixedFactorSequenceRelabelingWord Fs tail) p
      · change mixedFactorSequenceRelabelingOfConstraintWord Fs
          ⟨mixedFactorSequenceWordTail F Fs
            (mixedFactorSequenceRelabelingWord (F :: Fs) (head, tail)), by
              intro z hz
              have htailOcc := mixedFactorSequenceRelabelingWord_constraints
                Fs tail z hz
              exact occurrenceAt_mixedFactorSequenceWordTail F Fs
                (mixedFactorSequenceRelabelingWord
                  (F :: Fs) (head, tail)) z
                (occurrenceAt_appendWord_right z.1.1 head.1
                  (mixedFactorSequenceRelabelingWord Fs tail) z.2
                  htailOcc)⟩ = tail
        have htail :
            (⟨mixedFactorSequenceWordTail F Fs
                (mixedFactorSequenceRelabelingWord (F :: Fs) (head, tail)), by
                  intro z hz
                  have htailOcc := mixedFactorSequenceRelabelingWord_constraints
                    Fs tail z hz
                  exact occurrenceAt_mixedFactorSequenceWordTail F Fs
                    (mixedFactorSequenceRelabelingWord
                      (F :: Fs) (head, tail)) z
                    (occurrenceAt_appendWord_right z.1.1 head.1
                      (mixedFactorSequenceRelabelingWord Fs tail) z.2
                      htailOcc)⟩ :
              MixedFactorSequenceConstraintWord Fs d) =
            mixedFactorSequenceRelabelingToConstraintWord Fs tail := by
          apply Subtype.ext
          funext p
          exact appendWord_right head.1
            (mixedFactorSequenceRelabelingWord Fs tail) p
        rw [htail]
        exact ih tail

theorem mixedFactorSequenceRelabeling_fold_split
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e))
    (q : MixedFactorSequenceConstraintWord Fs d) :
    mixedFactorSequenceRelabelingToConstraintWord Fs
      (mixedFactorSequenceRelabelingOfConstraintWord Fs q) = q := by
  induction Fs with
  | nil =>
      apply Subtype.ext
      funext p
      exact Fin.elim0 p
  | cons F Fs ih =>
      apply Subtype.ext
      change appendWord (mixedFactorSequenceWordHead F Fs q.1)
          (mixedFactorSequenceRelabelingWord Fs
            (mixedFactorSequenceRelabelingOfConstraintWord Fs
              ⟨mixedFactorSequenceWordTail F Fs q.1, _⟩)) = q.1
      have htail := congrArg Subtype.val
        (ih ⟨mixedFactorSequenceWordTail F Fs q.1, by
          intro z hz
          have hzShift : (z.1, F.length + z.2) ∈
              shiftMixedMarks F.length
                (mixedLocalFactorSequenceMarksRec Fs) :=
            Finset.mem_image.mpr ⟨z, hz, rfl⟩
          have hzGlobal : (z.1, F.length + z.2) ∈
              mixedLocalFactorSequenceMarksRec (F :: Fs) :=
            Finset.mem_union.mpr (Or.inr hzShift)
          exact occurrenceAt_mixedFactorSequenceWordTail F Fs q.1 z
            (q.2 (z.1, F.length + z.2) hzGlobal)⟩)
      simp only [mixedFactorSequenceRelabelingToConstraintWord] at htail
      rw [htail]
      exact append_mixedFactorSequenceWordHead_tail F Fs q.1

noncomputable def mixedFactorSequenceRelabelingEquivConstraintWord
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) :
    MixedFactorSequenceRelabeling d Fs ≃
      MixedFactorSequenceConstraintWord Fs d where
  toFun := mixedFactorSequenceRelabelingToConstraintWord Fs
  invFun := mixedFactorSequenceRelabelingOfConstraintWord Fs
  left_inv := mixedFactorSequenceRelabeling_split_fold Fs
  right_inv := mixedFactorSequenceRelabeling_fold_split Fs

end

section

/-! ### Content convolution for lists of factors -/

abbrev MixedFactorRelabelingContent
    {m e : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (d : ℕ) (k : Fin d → ℕ) :=
  {q : MixedFactorRelabeling F d // ∀ j, content q.1 j = k j}

abbrev MixedFactorSequenceRelabelingContent
    {m e : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (d : ℕ) (k : Fin d → ℕ) :=
  {q : MixedFactorSequenceRelabeling d Fs //
    ∀ j, content (mixedFactorSequenceRelabelingWord Fs q) j = k j}

abbrev MixedFactorSequenceConstraintContentWord
    {m e : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (d : ℕ) (k : Fin d → ℕ) :=
  {q : MixedFactorSequenceConstraintWord Fs d //
    ∀ j, content q.1 j = k j}

noncomputable def mixedFactorRelabelingContentEquivStrictWords
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (k : Fin d → ℕ) :
    MixedFactorRelabelingContent F d k ≃
      ↥((strictMixedWindowLabelWords F.marks F.length d).filter fun w =>
        ∀ j, content w j = k j) where
  toFun q := ⟨q.1.1, Finset.mem_filter.mpr ⟨
    by
      simp only [strictMixedWindowLabelWords, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact mixed_selected_occurrences_strict_labeling F.marks q.1.1 q.1.2,
    q.2⟩⟩
  invFun q := ⟨⟨q.1, by
    have hlabel : IsStrictMixedWindowLabeling F.marks q.1 := by
      simpa [strictMixedWindowLabelWords] using
        (Finset.mem_filter.mp q.2).1
    exact strict_mixed_labeling_selected_occurrences F.marks q.1
      (by
        intro z hz
        exact (F.selected_occurs z hz).1) hlabel⟩,
    (Finset.mem_filter.mp q.2).2⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_mixedFactorRelabelingContent_eq_strict
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (k : Fin d → ℕ) :
    Fintype.card (MixedFactorRelabelingContent F d k) =
      strictMixedWindowLabelContentCount F.marks F.length d k := by
  classical
  calc
    Fintype.card (MixedFactorRelabelingContent F d k) =
        Fintype.card
          ↥((strictMixedWindowLabelWords F.marks F.length d).filter fun w =>
            ∀ j, content w j = k j) :=
      Fintype.card_congr (mixedFactorRelabelingContentEquivStrictWords F k)
    _ = strictMixedWindowLabelContentCount F.marks F.length d k := by
      rw [Fintype.card_coe]
      rfl

theorem IsMixedChainFamily.card_mixedFactorRelabelingContent_eq_elementary
    {m e d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (F : MixedLocalFactor B e)
    (k : Fin d → ℕ) :
    Fintype.card (MixedFactorRelabelingContent F d k) =
      elementaryContentCoefficient F.length k := by
  rw [card_mixedFactorRelabelingContent_eq_strict]
  exact hchain.localFactor_strictLabelContentCount_eq_elementary F k

noncomputable def mixedFactorSequenceRelabelingContentEquivConstraintContent
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (k : Fin d → ℕ) :
    MixedFactorSequenceRelabelingContent Fs d k ≃
      MixedFactorSequenceConstraintContentWord Fs d k where
  toFun q := ⟨mixedFactorSequenceRelabelingToConstraintWord Fs q.1, q.2⟩
  invFun q := ⟨mixedFactorSequenceRelabelingOfConstraintWord Fs q.1, by
    intro j
    have hword := congrArg Subtype.val
      (mixedFactorSequenceRelabeling_fold_split Fs q.1)
    change content (mixedFactorSequenceRelabelingWord Fs
      (mixedFactorSequenceRelabelingOfConstraintWord Fs q.1)) j = k j
    exact (congrArg (fun w => content w j) hword).trans (q.2 j)⟩
  left_inv q := by
    apply Subtype.ext
    exact mixedFactorSequenceRelabeling_split_fold Fs q.1
  right_inv q := by
    apply Subtype.ext
    exact mixedFactorSequenceRelabeling_fold_split Fs q.1

noncomputable def mixedFactorSequenceHeadBoundedContent
    {m e d : ℕ} {B : Finset (Pattern m)}
    {F : MixedLocalFactor B e} {Fs : List (MixedLocalFactor B e)}
    {k : Fin d → ℕ}
    (q : MixedFactorSequenceRelabelingContent (F :: Fs) d k) :
    BoundedContent k := fun j =>
  ⟨content q.1.1.1 j, by
    have htotal := q.2 j
    change content
      (appendWord q.1.1.1
        (mixedFactorSequenceRelabelingWord Fs q.1.2)) j = k j at htotal
    rw [content_appendWord] at htotal
    omega⟩

abbrev MixedFactorSequenceContentSplit
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (k : Fin d → ℕ) :=
  Σ h : BoundedContent k,
    MixedFactorRelabelingContent F d h.toContent ×
      MixedFactorSequenceRelabelingContent Fs d
        (BoundedContent.residual k h)

abbrev MixedFactorSequenceHeadContentFiber
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (k : Fin d → ℕ) (h : BoundedContent k) :=
  {q : MixedFactorSequenceRelabelingContent (F :: Fs) d k //
    mixedFactorSequenceHeadBoundedContent q = h}

noncomputable def mixedFactorSequenceHeadContentFiberEquiv
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (k : Fin d → ℕ) (h : BoundedContent k) :
    MixedFactorSequenceHeadContentFiber F Fs k h ≃
      MixedFactorRelabelingContent F d h.toContent ×
        MixedFactorSequenceRelabelingContent Fs d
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
          (mixedFactorSequenceRelabelingWord Fs q.1.1.2)) j = k j at htotal
      rw [content_appendWord] at htotal
      have hhead := congrArg Fin.val (congrFun q.2 j)
      change content q.1.1.1.1 j = (h j).val at hhead
      simp only [BoundedContent.residual, BoundedContent.toContent]
      have hle : (h j).val ≤ k j := Nat.le_of_lt_succ (h j).isLt
      omega⟩)
  invFun q :=
    ⟨⟨(q.1.1, q.2.1), by
      intro j
      change content
        (appendWord q.1.1.1
          (mixedFactorSequenceRelabelingWord Fs q.2.1)) j = k j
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

noncomputable def mixedFactorSequenceRelabelingContentSplitEquiv
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (k : Fin d → ℕ) :
    MixedFactorSequenceRelabelingContent (F :: Fs) d k ≃
      MixedFactorSequenceContentSplit F Fs k :=
  (Equiv.sigmaFiberEquiv
    (mixedFactorSequenceHeadBoundedContent
      (F := F) (Fs := Fs) (k := k))).symm.trans
    (Equiv.sigmaCongrRight fun h =>
      mixedFactorSequenceHeadContentFiberEquiv F Fs k h)

theorem card_mixedFactorSequenceRelabelingContent_cons
    {m e d : ℕ} {B : Finset (Pattern m)}
    (F : MixedLocalFactor B e) (Fs : List (MixedLocalFactor B e))
    (k : Fin d → ℕ) :
    Fintype.card (MixedFactorSequenceRelabelingContent (F :: Fs) d k) =
      ∑ h : BoundedContent k,
        Fintype.card (MixedFactorRelabelingContent F d h.toContent) *
          Fintype.card (MixedFactorSequenceRelabelingContent Fs d
            (BoundedContent.residual k h)) := by
  classical
  calc
    Fintype.card (MixedFactorSequenceRelabelingContent (F :: Fs) d k) =
        Fintype.card (MixedFactorSequenceContentSplit F Fs k) :=
      Fintype.card_congr
        (mixedFactorSequenceRelabelingContentSplitEquiv F Fs k)
    _ = ∑ h : BoundedContent k,
        Fintype.card (MixedFactorRelabelingContent F d h.toContent) *
          Fintype.card (MixedFactorSequenceRelabelingContent Fs d
            (BoundedContent.residual k h)) := by
      rw [Fintype.card_sigma]
      apply Fintype.sum_congr
      intro h
      rw [Fintype.card_prod]

theorem IsMixedChainFamily.card_mixedFactorSequenceRelabelingContent_eq_elementaryProduct
    {m e d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B)
    (Fs : List (MixedLocalFactor B e)) (k : Fin d → ℕ) :
    Fintype.card (MixedFactorSequenceRelabelingContent Fs d k) =
      elementaryProductCoefficient (Fs.map MixedLocalFactor.length) k := by
  induction Fs generalizing k with
  | nil =>
      classical
      let Fs : List (MixedLocalFactor B e) := []
      have hz (q : MixedFactorSequenceRelabeling d Fs) (j : Fin d) :
          content (mixedFactorSequenceRelabelingWord Fs q) j = 0 := by
        change content (fun i : Fin 0 => (Fin.elim0 i : Fin d)) j = 0
        simp [content]
      change Fintype.card (MixedFactorSequenceRelabelingContent Fs d k) =
        elementaryProductCoefficient [] k
      rw [elementaryProductCoefficient_nil, ← Finset.card_univ]
      by_cases hk : ∀ j, k j = 0
      · rw [ite_eq_left hk, Finset.card_eq_one]
        let q : MixedFactorSequenceRelabelingContent
            ([] : List (MixedLocalFactor B e)) d k :=
          ⟨PUnit.unit, fun j => (hz PUnit.unit j).trans (hk j).symm⟩
        refine ⟨q, ?_⟩
        apply Finset.ext
        intro x
        refine ⟨fun _ => Finset.mem_singleton.mpr ?_, fun _ => Finset.mem_univ _⟩
        apply Subtype.ext
        have hunit : ∀ t : PUnit.{1}, t = PUnit.unit := by
          intro t
          cases t
          rfl
        exact hunit x.val
      · rw [ite_eq_right hk, Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q _
        exact hk (fun j => (q.2 j).symm.trans (hz q.val j))

  | cons F Fs ih =>
      rw [card_mixedFactorSequenceRelabelingContent_cons F Fs k]
      simp only [List.map_cons, elementaryProductCoefficient_cons]
      apply Fintype.sum_congr
      intro h
      rw [hchain.card_mixedFactorRelabelingContent_eq_elementary
        F h.toContent]
      rw [ih]

end

section

/-! ### Elementary products for prescribed marks -/

noncomputable def mixedFactorSequenceConstraintContentWords
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (k : Fin d → ℕ) :
    Finset (Word (Fs.map MixedLocalFactor.length).sum d) := by
  classical
  exact (wordsWithContent (Fs.map MixedLocalFactor.length).sum d k).filter
    fun w => ∀ z ∈ mixedLocalFactorSequenceMarksRec Fs,
      OccurrenceAt z.1.1 w z.2

noncomputable def mixedFactorSequenceConstraintContentEquivSelectedWords
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (k : Fin d → ℕ) :
    MixedFactorSequenceConstraintContentWord Fs d k ≃
      ↥(mixedFactorSequenceConstraintContentWords Fs k) where
  toFun q := by
    classical
    refine ⟨q.1.1, ?_⟩
    unfold mixedFactorSequenceConstraintContentWords
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, q.1.2⟩
  invFun q := by
    classical
    refine ⟨⟨q.1, ?_⟩, ?_⟩
    · unfold mixedFactorSequenceConstraintContentWords at q
      exact (Finset.mem_filter.mp q.2).2
    · unfold mixedFactorSequenceConstraintContentWords at q
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_mixedFactorSequenceRelabelingContent_eq_constraintCount
    {m e d : ℕ} {B : Finset (Pattern m)}
    (Fs : List (MixedLocalFactor B e)) (k : Fin d → ℕ) :
    Fintype.card (MixedFactorSequenceRelabelingContent Fs d k) =
      mixedSelectedConstraintContentCount
        (mixedLocalFactorSequenceMarksRec Fs)
        (Fs.map MixedLocalFactor.length).sum d k := by
  classical
  calc
    Fintype.card (MixedFactorSequenceRelabelingContent Fs d k) =
        Fintype.card (MixedFactorSequenceConstraintContentWord Fs d k) :=
      Fintype.card_congr
        (mixedFactorSequenceRelabelingContentEquivConstraintContent Fs k)
    _ = Fintype.card
        ↥(mixedFactorSequenceConstraintContentWords Fs k) :=
      Fintype.card_congr
        (mixedFactorSequenceConstraintContentEquivSelectedWords Fs k)
    _ = mixedSelectedConstraintContentCount
        (mixedLocalFactorSequenceMarksRec Fs)
        (Fs.map MixedLocalFactor.length).sum d k := by
      rw [Fintype.card_coe]
      rfl

theorem orderedMixedLocalFactors_lengths_sum_eq_host
    {m n e : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n e) (hm : 0 < m) :
    ((orderedMixedLocalFactors W).map MixedLocalFactor.length).sum = n := by
  calc
    ((orderedMixedLocalFactors W).map MixedLocalFactor.length).sum =
        (orderedMixedLocalFactorFold W).1 := by
      unfold orderedMixedLocalFactorFold
      rw [packedFold_length]
      apply congrArg List.sum
      induction orderedMixedLocalFactors W with
      | nil => rfl
      | cons F Fs ih =>
          simp only [List.map_cons]
          rw [ih]
          rfl
    _ = n := orderedMixedLocalFactorFold_length_eq_host W hm

theorem orderedMixedLocalFactors_marksRec_eq_marks
    {m n e : ℕ} {B : Finset (Pattern m)}
    (W : MixedMarkedWord B n e) (hm : 0 < m) :
    mixedLocalFactorSequenceMarksRec (orderedMixedLocalFactors W) = W.marks := by
  rw [← mixedLocalFactorSequenceMarks_eq_rec]
  exact orderedMixedLocalFactorSequenceMarks_eq_marks W hm

theorem IsMixedChainFamily.mixedSelectedConstraintContentCount_eq_product_of_markedWord
    {m n e d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (W : MixedMarkedWord B n e)
    (hm : 0 < m) (k : Fin d → ℕ) :
    mixedSelectedConstraintContentCount W.marks n d k =
      elementaryProductCoefficient
        ((orderedMixedLocalFactors W).map MixedLocalFactor.length) k := by
  let Fs := orderedMixedLocalFactors W
  have hlength : (Fs.map MixedLocalFactor.length).sum = n :=
    orderedMixedLocalFactors_lengths_sum_eq_host W hm
  have hmarks : mixedLocalFactorSequenceMarksRec Fs = W.marks :=
    orderedMixedLocalFactors_marksRec_eq_marks W hm
  calc
    mixedSelectedConstraintContentCount W.marks n d k =
        mixedSelectedConstraintContentCount
          (mixedLocalFactorSequenceMarksRec Fs)
          (Fs.map MixedLocalFactor.length).sum d k := by
      rw [hmarks, hlength]
    _ = Fintype.card (MixedFactorSequenceRelabelingContent Fs d k) :=
      (card_mixedFactorSequenceRelabelingContent_eq_constraintCount Fs k).symm
    _ = elementaryProductCoefficient
        (Fs.map MixedLocalFactor.length) k :=
      hchain.card_mixedFactorSequenceRelabelingContent_eq_elementaryProduct
        Fs k

theorem IsMixedChainFamily.mixedSelectedConstraintContentCount_permute_of_markedWord
    {m n e d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (W : MixedMarkedWord B n e)
    (hm : 0 < m) (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    mixedSelectedConstraintContentCount W.marks n d
        (permuteContent π k) =
      mixedSelectedConstraintContentCount W.marks n d k := by
  rw [hchain.mixedSelectedConstraintContentCount_eq_product_of_markedWord
    W hm (permuteContent π k)]
  rw [hchain.mixedSelectedConstraintContentCount_eq_product_of_markedWord
    W hm k]
  exact elementaryProductCoefficient_permute π
    ((orderedMixedLocalFactors W).map MixedLocalFactor.length) k

/-- Every prescribed literal pattern-and-position set has content-coordinate
symmetry.  If inconsistent, both fibers are empty; otherwise one actual host
fixes the canonical physical component geometry used on both sides. -/
theorem IsMixedChainFamily.mixedSelectedConstraintContentCount_permute
    {m n d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (hm : 0 < m)
    (π : Equiv.Perm (Fin d)) (M : Finset (MixedMark B))
    (k : Fin d → ℕ) :
    mixedSelectedConstraintContentCount M n d (permuteContent π k) =
      mixedSelectedConstraintContentCount M n d k := by
  classical
  by_cases hex : ∃ w : Word n d, ∀ z ∈ M, OccurrenceAt z.1.1 w z.2
  · rcases hex with ⟨w, hw⟩
    let W : MixedMarkedWord B n d := ⟨w, M, by
      intro z hz
      exact (mem_mixedOccurrenceMarks_iff B w z).mpr (hw z hz)⟩
    exact hchain.mixedSelectedConstraintContentCount_permute_of_markedWord
      W hm π k
  · have hempty : ∀ k' : Fin d → ℕ,
        mixedSelectedConstraintContentCount M n d k' = 0 := by
      intro k'
      unfold mixedSelectedConstraintContentCount
      rw [Finset.card_eq_zero]
      ext w
      constructor
      · intro hwMem
        have hconstraints := (Finset.mem_filter.mp hwMem).2
        exact (hex ⟨w, hconstraints⟩).elim
      · intro hwMem
        simp at hwMem
    rw [hempty, hempty]

end

section

/-! ### Inclusion–exclusion for exact joint position sets -/

noncomputable def availableMixedMarks
    {m : ℕ} (B : Finset (Pattern m)) (n : ℕ) :
    Finset (MixedMark B) := by
  classical
  exact Finset.univ.biUnion fun τ : PatternMember B =>
    (availableStarts n m).image fun i => (τ, i)

theorem mem_availableMixedMarks_iff
    {m n : ℕ} (B : Finset (Pattern m)) (z : MixedMark B) :
    z ∈ availableMixedMarks B n ↔ z.2 ∈ availableStarts n m := by
  classical
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨τ, -, hτ⟩
    rcases Finset.mem_image.mp hτ with ⟨i, hi, hiz⟩
    subst z
    exact hi
  · intro hz
    apply Finset.mem_biUnion.mpr
    refine ⟨z.1, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨z.2, hz, rfl⟩

theorem mixedOccurrenceMarks_subset_availableMixedMarks
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d) :
    mixedOccurrenceMarks B w ⊆ availableMixedMarks B n := by
  classical
  intro z hz
  apply (mem_availableMixedMarks_iff B z).mpr
  have hocc : OccurrenceAt z.1.1 w z.2 :=
    (mem_mixedOccurrenceMarks_iff B w z).mp hz
  have hzStart : z.2 ∈ occurrenceStarts z.1.1 w :=
    (mem_occurrenceStarts_iff z.1.1 w).mpr hocc
  exact (Finset.mem_filter.mp hzStart).1

noncomputable def exactMixedOccurrenceContentWords
    {m : ℕ} (B : Finset (Pattern m)) (T : Finset (MixedMark B))
    (n d : ℕ) (k : Fin d → ℕ) : Finset (Word n d) := by
  classical
  exact Finset.univ.filter fun w =>
    (∀ j, content w j = k j) ∧ mixedOccurrenceMarks B w = T

noncomputable def exactMixedOccurrenceContentCount
    {m : ℕ} (B : Finset (Pattern m)) (T : Finset (MixedMark B))
    (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  (exactMixedOccurrenceContentWords B T n d k).card

noncomputable def prescribedMixedContentWords
    {m : ℕ} {B : Finset (Pattern m)} (T : Finset (MixedMark B))
    (n d : ℕ) (k : Fin d → ℕ) : Finset (Word n d) := by
  classical
  exact (wordsWithContent n d k).filter fun w =>
    ∀ z ∈ T, OccurrenceAt z.1.1 w z.2

abbrev PrescribedMixedContentWord
    {m : ℕ} {B : Finset (Pattern m)} (T : Finset (MixedMark B))
    (n d : ℕ) (k : Fin d → ℕ) :=
  ↥(prescribedMixedContentWords T n d k)

noncomputable def extraAvailableMixedMarks
    {m : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (T : Finset (MixedMark B)) : Finset (MixedMark B) :=
  availableMixedMarks B n \ T

noncomputable def badMixedOccurrenceAt
    {m d : ℕ} {B : Finset (Pattern m)}
    (T : Finset (MixedMark B)) (n : ℕ)
    (k : Fin d → ℕ) (z : MixedMark B) :
    Finset (PrescribedMixedContentWord T n d k) := by
  classical
  exact Finset.univ.filter fun q => OccurrenceAt z.1.1 q.1 z.2

noncomputable def exactMixedOccurrenceContentEquivInfCompl
    {m n d : ℕ} (B : Finset (Pattern m))
    (T : Finset (MixedMark B)) (k : Fin d → ℕ) :
    ↥(exactMixedOccurrenceContentWords B T n d k) ≃
      ↥((extraAvailableMixedMarks B n T).inf fun z =>
        (badMixedOccurrenceAt T n k z)ᶜ) where
  toFun q := by
    classical
    let base : PrescribedMixedContentWord T n d k := ⟨q.1, by
      apply Finset.mem_filter.mpr
      have hq := (Finset.mem_filter.mp q.2).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩, ?_⟩
      intro z hz
      exact (mem_mixedOccurrenceMarks_iff B q.1 z).mp (hq.2.symm ▸ hz)⟩
    refine ⟨base, (mem_finset_inf_iff _ _ base).mpr ?_⟩
    intro z hz
    apply Finset.mem_compl.mpr
    intro hbad
    have hzExtra := Finset.mem_sdiff.mp hz
    have hzOcc : OccurrenceAt z.1.1 q.1 z.2 := by
      simpa [badMixedOccurrenceAt] using hbad
    have hzMark : z ∈ mixedOccurrenceMarks B q.1 :=
      (mem_mixedOccurrenceMarks_iff B q.1 z).mpr hzOcc
    have hqExact := (Finset.mem_filter.mp q.2).2.2
    exact hzExtra.2 (hqExact ▸ hzMark)
  invFun q := by
    classical
    refine ⟨q.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hbase := Finset.mem_filter.mp q.1.2
    have hcontent := (Finset.mem_filter.mp hbase.1).2
    refine ⟨hcontent, ?_⟩
    apply Finset.Subset.antisymm
    · intro z hzOcc
      by_contra hzT
      have hzAvail : z ∈ availableMixedMarks B n :=
        mixedOccurrenceMarks_subset_availableMixedMarks B q.1.1 hzOcc
      have hzExtra : z ∈ extraAvailableMixedMarks B n T :=
        Finset.mem_sdiff.mpr ⟨hzAvail, hzT⟩
      have hcompl := (mem_finset_inf_iff _ _ q.1).mp q.2 z hzExtra
      have hnotBad := Finset.mem_compl.mp hcompl
      apply hnotBad
      simp [badMixedOccurrenceAt]
      exact (mem_mixedOccurrenceMarks_iff B q.1.1 z).mp hzOcc
    · intro z hzT
      exact (mem_mixedOccurrenceMarks_iff B q.1.1 z).mpr
        (hbase.2 z hzT)
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_exactMixedOccurrenceContentWords_eq_inf_compl
    {m n d : ℕ} (B : Finset (Pattern m))
    (T : Finset (MixedMark B)) (k : Fin d → ℕ) :
    (exactMixedOccurrenceContentWords B T n d k).card =
      ((extraAvailableMixedMarks B n T).inf fun z =>
        (badMixedOccurrenceAt T n k z)ᶜ).card := by
  classical
  calc
    (exactMixedOccurrenceContentWords B T n d k).card =
        Fintype.card ↥(exactMixedOccurrenceContentWords B T n d k) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥((extraAvailableMixedMarks B n T).inf fun z =>
          (badMixedOccurrenceAt T n k z)ᶜ) :=
      Fintype.card_congr (exactMixedOccurrenceContentEquivInfCompl B T k)
    _ = ((extraAvailableMixedMarks B n T).inf fun z =>
          (badMixedOccurrenceAt T n k z)ᶜ).card := Fintype.card_coe _

noncomputable def infBadMixedOccurrenceEquivPrescribedUnion
    {m n d : ℕ} {B : Finset (Pattern m)}
    (T U : Finset (MixedMark B)) (k : Fin d → ℕ) :
    ↥(U.inf fun z => badMixedOccurrenceAt T n k z) ≃
      PrescribedMixedContentWord (T ∪ U) n d k where
  toFun q := ⟨q.1.1, by
    classical
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp q.1.2).1, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_filter.mp q.1.2).2 z hz
    · have hbad := (mem_finset_inf_iff _ _ q.1).mp q.2 z hz
      simpa [badMixedOccurrenceAt] using hbad⟩
  invFun q := by
    classical
    let base : PrescribedMixedContentWord T n d k := ⟨q.1, by
      apply Finset.mem_filter.mpr
      have hq := Finset.mem_filter.mp q.2
      exact ⟨hq.1, fun z hz => hq.2 z (Finset.mem_union_left U hz)⟩⟩
    refine ⟨base, (mem_finset_inf_iff _ _ base).mpr ?_⟩
    intro z hz
    simp [badMixedOccurrenceAt]
    exact (Finset.mem_filter.mp q.2).2 z (Finset.mem_union_right T hz)
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

theorem card_inf_badMixedOccurrence_eq_constraintCount
    {m n d : ℕ} {B : Finset (Pattern m)}
    (T U : Finset (MixedMark B)) (k : Fin d → ℕ) :
    (U.inf fun z => badMixedOccurrenceAt T n k z).card =
      mixedSelectedConstraintContentCount (T ∪ U) n d k := by
  classical
  calc
    (U.inf fun z => badMixedOccurrenceAt T n k z).card =
        Fintype.card ↥(U.inf fun z => badMixedOccurrenceAt T n k z) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (PrescribedMixedContentWord (T ∪ U) n d k) :=
      Fintype.card_congr
        (infBadMixedOccurrenceEquivPrescribedUnion T U k)
    _ = (prescribedMixedContentWords (T ∪ U) n d k).card :=
      Fintype.card_coe _
    _ = mixedSelectedConstraintContentCount (T ∪ U) n d k := rfl

theorem exactMixedOccurrenceContentCount_inclusionExclusion
    {m n d : ℕ} (B : Finset (Pattern m))
    (T : Finset (MixedMark B))
    (_hT : T ⊆ availableMixedMarks B n) (k : Fin d → ℕ) :
    (exactMixedOccurrenceContentCount B T n d k : ℤ) =
      ∑ U ∈ (extraAvailableMixedMarks B n T).powerset,
        (-1 : ℤ) ^ U.card *
          (mixedSelectedConstraintContentCount (T ∪ U) n d k : ℤ) := by
  classical
  unfold exactMixedOccurrenceContentCount
  rw [card_exactMixedOccurrenceContentWords_eq_inf_compl B T k]
  rw [Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro U hU
  rw [card_inf_badMixedOccurrence_eq_constraintCount T U k]

theorem IsMixedChainFamily.exactMixedOccurrenceContentCount_permute
    {m n d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (hm : 0 < m)
    (π : Equiv.Perm (Fin d)) (T : Finset (MixedMark B))
    (hT : T ⊆ availableMixedMarks B n) (k : Fin d → ℕ) :
    exactMixedOccurrenceContentCount B T n d (permuteContent π k) =
      exactMixedOccurrenceContentCount B T n d k := by
  apply Int.ofNat_inj.mp
  rw [exactMixedOccurrenceContentCount_inclusionExclusion B T hT
    (permuteContent π k)]
  rw [exactMixedOccurrenceContentCount_inclusionExclusion B T hT k]
  apply Finset.sum_congr rfl
  intro U hU
  rw [hchain.mixedSelectedConstraintContentCount_permute hm π (T ∪ U) k]

end

section

/-! ### Summing exact position sets by the occurrence vector -/

/-- For the complete actual mixed occurrence set, the number of marks carrying
one retained pattern is exactly that pattern's literal occurrence count. -/
theorem mixedMarkCounts_mixedOccurrenceMarks
    {m n d : ℕ} (B : Finset (Pattern m)) (w : Word n d)
    (τ : PatternMember B) :
    mixedMarkCounts (mixedOccurrenceMarks B w) τ =
      jointOccurrenceCounts B w τ := by
  classical
  have hstarts :
      mixedSelectionPatternStarts (mixedOccurrenceMarks B w) τ =
        occurrenceStarts τ.1 w := by
    ext i
    rw [mem_mixedSelectionPatternStarts_iff,
      mem_mixedOccurrenceMarks_iff, mem_occurrenceStarts_iff]
  calc
    mixedMarkCounts (mixedOccurrenceMarks B w) τ =
        (mixedSelectionPatternStarts (mixedOccurrenceMarks B w) τ).card :=
      (card_mixedSelectionPatternStarts (mixedOccurrenceMarks B w) τ).symm
    _ = (occurrenceStarts τ.1 w).card := congrArg Finset.card hstarts
    _ = jointOccurrenceCounts B w τ := rfl

/-- All available literal mixed mark sets with one exact complete
pattern-indexed count vector. -/
noncomputable def mixedOccurrenceMarkSetsWithCounts
    {m : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (c : PatternMember B → ℕ) : Finset (Finset (MixedMark B)) := by
  classical
  exact (availableMixedMarks B n).powerset.filter fun T =>
    mixedMarkCounts T = c

theorem mem_mixedOccurrenceMarkSetsWithCounts_iff
    {m n : ℕ} (B : Finset (Pattern m))
    (c : PatternMember B → ℕ) (T : Finset (MixedMark B)) :
    T ∈ mixedOccurrenceMarkSetsWithCounts B n c ↔
      T ⊆ availableMixedMarks B n ∧ mixedMarkCounts T = c := by
  classical
  simp [mixedOccurrenceMarkSetsWithCounts]

/-- An exact joint occurrence-count fiber is the disjoint sum of the complete
literal occurrence-position-set fibers with the same pattern-indexed counts. -/
theorem jointOccurrenceContentCount_eq_sum_exactMixedOccurrenceContentCount
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (c : PatternMember B → ℕ) :
    jointOccurrenceContentCount B n d k c =
      ∑ T ∈ mixedOccurrenceMarkSetsWithCounts B n c,
        exactMixedOccurrenceContentCount B T n d k := by
  classical
  let W := (wordsWithContent n d k).filter fun w =>
    jointOccurrenceCounts B w = c
  have hmaps : ∀ w ∈ W,
      mixedOccurrenceMarks B w ∈
        mixedOccurrenceMarkSetsWithCounts B n c := by
    intro w hw
    apply (mem_mixedOccurrenceMarkSetsWithCounts_iff B c _).mpr
    refine ⟨mixedOccurrenceMarks_subset_availableMixedMarks B w, ?_⟩
    funext τ
    rw [mixedMarkCounts_mixedOccurrenceMarks B w τ]
    exact congrFun (Finset.mem_filter.mp hw).2 τ
  calc
    jointOccurrenceContentCount B n d k c = ∑ w ∈ W, 1 := by
      unfold jointOccurrenceContentCount W
      simp
    _ = ∑ T ∈ mixedOccurrenceMarkSetsWithCounts B n c,
          ∑ w ∈ W with mixedOccurrenceMarks B w = T, 1 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)
    _ = ∑ T ∈ mixedOccurrenceMarkSetsWithCounts B n c,
          exactMixedOccurrenceContentCount B T n d k := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTdata :=
        (mem_mixedOccurrenceMarkSetsWithCounts_iff B c T).mp hT
      have hfiber :
          (W.filter fun w => mixedOccurrenceMarks B w = T) =
            exactMixedOccurrenceContentWords B T n d k := by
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
          · funext τ
            rw [← hTdata.2, ← hw'.2]
            exact (mixedMarkCounts_mixedOccurrenceMarks B w τ).symm
      unfold exactMixedOccurrenceContentCount
      rw [← hfiber]
      simp

/-- Manuscript Theorem `thm:joint`, implication `(iii) -> (i)`: complete
mixed-chain geometry forces invariance of every exact joint occurrence-count
fiber under every permutation of content coordinates. -/
theorem IsMixedChainFamily.isJointlyStable
    {m : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (hm : 0 < m) :
    IsJointlyStable B := by
  intro d n hd k π c
  rw [jointOccurrenceContentCount_eq_sum_exactMixedOccurrenceContentCount,
    jointOccurrenceContentCount_eq_sum_exactMixedOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  exact (hchain.exactMixedOccurrenceContentCount_permute hm π T
    ((mem_mixedOccurrenceMarkSetsWithCounts_iff B c T).mp hT).1 k).symm

end

section

/-! ### Theorem 5.1, equivalence of the three conditions -/

theorem jointlyStable_iff_satisfiesJointSingleRepeatTest
    {m : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm) :
    IsJointlyStable B ↔ SatisfiesJointSingleRepeatTest B := by
  constructor
  · exact IsJointlyStable.satisfiesJointSingleRepeatTest
  · intro htest
    exact IsMixedChainFamily.isJointlyStable
      (jointSingleRepeatTest_implies_mixedChainFamily B hm hfirst htest)
      (by omega)

theorem satisfiesJointSingleRepeatTest_iff_mixedChainFamily
    {m : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm) :
    SatisfiesJointSingleRepeatTest B ↔ IsMixedChainFamily B := by
  constructor
  · exact jointSingleRepeatTest_implies_mixedChainFamily B hm hfirst
  · intro hchain
    exact (hchain.isJointlyStable (by omega)).satisfiesJointSingleRepeatTest

theorem jointlyStable_iff_mixedChainFamily
    {m : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm) :
    IsJointlyStable B ↔ IsMixedChainFamily B := by
  exact (jointlyStable_iff_satisfiesJointSingleRepeatTest B hm hfirst).trans
    (satisfiesJointSingleRepeatTest_iff_mixedChainFamily B hm hfirst)

end

section

/-! ### Truncation by host length -/

/-- Exact bounded version of manuscript joint condition (ii): only host
lengths at most `L` are assumed. -/
def SatisfiesJointSingleRepeatTestThrough
    {m : ℕ} (B : Finset (Pattern m)) (L : ℕ) : Prop :=
  ∀ (d n : ℕ), n ≤ L → 1 ≤ d → ∀ a b : Fin d,
    ∀ c : PatternMember B → ℕ,
      jointOccurrenceContentCount B n d (singleRepeatContent a) c =
        jointOccurrenceContentCount B n d (singleRepeatContent b) c

/-- The bounded joint tests transport every surviving exact joint-count
coefficient at a bounded host length. -/
theorem jointSingleRepeatTestThrough_jointOccurrenceContentCount_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (c : PatternMember B → ℕ) :
    jointOccurrenceContentCount B n d k c =
      jointOccurrenceContentCount B n d (permuteContent π k) c := by
  let l := permuteContent π k
  have hkstd := jointOccurrenceContentCount_eq_supportStandard
    (n := n) B k c
  have hlstd := jointOccurrenceContentCount_eq_supportStandard
    (n := n) B l c
  have hcard : (contentSupport l).card = (contentSupport k).card :=
    contentSupport_card_permuteContent π k
  rcases hk with hk | hk
  · have hl : IsSquarefreeContent l := squarefree_permuteContent π hk
    have hkone := supportStandardContent_eq_allOne_of_squarefree hk
    have hlone := supportStandardContent_eq_allOne_of_squarefree hl
    calc
      jointOccurrenceContentCount B n d k c =
          jointOccurrenceContentCount B n (contentSupport k).card
            (supportStandardContent k) c := hkstd
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (allOneContent (contentSupport k).card) c := by rw [hkone]
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (allOneContent (contentSupport l).card) c := by rw [hcard]
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (supportStandardContent l) c := by rw [hlone]
      _ = jointOccurrenceContentCount B n d l c := hlstd.symm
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
    have htestab :=
      htest (contentSupport k).card n hn hpos a b' c
    calc
      jointOccurrenceContentCount B n d k c =
          jointOccurrenceContentCount B n (contentSupport k).card
            (supportStandardContent k) c := hkstd
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (singleRepeatContent a) c := by rw [hka]
      _ = jointOccurrenceContentCount B n (contentSupport k).card
            (singleRepeatContent b') c := htestab
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (singleRepeatContent b) c := by
        rw [jointOccurrenceContentCount_castAlphabet B hcard.symm]
        congr 2
        funext j
        simp [singleRepeatContent, b']
      _ = jointOccurrenceContentCount B n (contentSupport l).card
            (supportStandardContent l) c := by rw [hlb]
      _ = jointOccurrenceContentCount B n d l c := hlstd.symm

/-- The literal joint marked series inherits the bounded surviving-content
symmetry. -/
theorem jointSingleRepeatTestThrough_jointMarkedCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      jointMarkedCoefficient B n d (permuteContent π k) r := by
  apply jointMarkedCoefficient_eq_of_jointOccurrenceContentCount_eq
  intro c
  exact jointSingleRepeatTestThrough_jointOccurrenceContentCount_permute_of_surviving
    htest hn k π hk c

/-- The bounded literal singleton-head sum transports on every surviving
target. -/
theorem jointSingleRepeatTestThrough_singletonHeadSum_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    (∑ a : Fin d,
      if 0 < k a then
        jointMarkedCoefficient B n d (removeSingletonContent k a) r
      else 0) =
    ∑ a : Fin d,
      if 0 < permuteContent π k a then
        jointMarkedCoefficient B n d
          (removeSingletonContent (permuteContent π k) a) r
      else 0 := by
  nth_rewrite 2 [← Equiv.sum_comp π]
  apply Fintype.sum_congr
  intro a
  simp only [permuteContent, Equiv.symm_apply_apply]
  by_cases ha : 0 < k a
  · rw [ite_eq_left ha, ite_eq_left ha]
    rw [removeSingletonContent_permute]
    apply jointSingleRepeatTestThrough_jointMarkedCoefficient_permute_of_surviving
      htest hn
    apply quotientSurviving_of_le hk
    intro j
    by_cases hja : j = a
    · simp [removeSingletonContent, hja]
    · simp [removeSingletonContent, hja]
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- If every strictly shorter bounded literal mixed-cluster coefficient
transports, the grouped strict-lower mixed convolution transports. -/
theorem jointSingleRepeatTestThrough_lowerMixedClusterConvolutionCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ)
    (hcluster : ∀ (N : ℕ), N < n →
      ∀ (c : Fin d → ℕ) (s : PatternMember B → ℕ),
        IsQuotientSurvivingContent c →
        mixedClusterCoefficient B N d c s =
          mixedClusterCoefficient B N d (permuteContent π c) s) :
    lowerMixedClusterConvolutionCoefficient B n k r =
      lowerMixedClusterConvolutionCoefficient B n
        (permuteContent π k) r := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics,
    lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  classical
  apply Fintype.sum_equiv
    (lowerMixedClusterStatisticsPermEquiv π B k r)
  rintro ⟨N, h, s⟩
  simp only [lowerMixedClusterStatisticsPermEquiv, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, boundedContentPermEquiv, Equiv.coe_fn_mk]
  rw [permuteBoundedContent_toContent,
    permuteBoundedContent_residual]
  rw [hcluster N.val N.isLt h.toContent s.toMultidegree
    (boundedContent_toContent_surviving hk h)]
  rw [jointSingleRepeatTestThrough_jointMarkedCoefficient_permute_of_surviving
    htest (Nat.sub_le n N.val |>.trans hn)
    (BoundedContent.residual k h) π
    (boundedContent_residual_surviving hk h) s.residual]

/-- The bounded joint tests determine every surviving literal mixed-cluster
coefficient through the same host-length bound. -/
theorem jointSingleRepeatTestThrough_mixedClusterCoefficient_permute_of_surviving
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L) (hm : 0 < m)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k)
    (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B n d k r =
      mixedClusterCoefficient B n d (permuteContent π k) r := by
  induction n using Nat.strong_induction_on generalizing k r with
  | h n ih =>
      cases n with
      | zero =>
          rw [mixedClusterCoefficient_zero_of_patternLength_pos B hm,
            mixedClusterCoefficient_zero_of_patternLength_pos B hm]
      | succ n =>
          rw [mixedClusterCoefficient_succ_eq_jointMarked_sub_lower
              B hm k r,
            mixedClusterCoefficient_succ_eq_jointMarked_sub_lower
              B hm (permuteContent π k) r]
          rw [jointSingleRepeatTestThrough_jointMarkedCoefficient_permute_of_surviving
            htest hn k π hk r]
          rw [jointSingleRepeatTestThrough_singletonHeadSum_permute_of_surviving
            htest (n := n) (Nat.le_succ n |>.trans hn) k π hk r]
          rw [jointSingleRepeatTestThrough_lowerMixedClusterConvolutionCoefficient_permute_of_surviving
            htest hn k π hk r]
          intro N hN c s hc
          exact ih N hN
            (((Nat.le_of_lt_succ hN).trans (Nat.le_succ n)).trans hn) c hc s

/-- Bounded one-double symmetry of a literal mixed-cluster coefficient at one
bounded host length. -/
theorem jointSingleRepeatTestThrough_mixedClusterCoefficient_singleRepeat
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L) (hm : 0 < m)
    {N : ℕ} (hNL : N ≤ L) (r : PatternMember B → ℕ)
    (a b : Fin (N - 1)) :
    mixedClusterCoefficient B N (N - 1) (singleRepeatContent a) r =
      mixedClusterCoefficient B N (N - 1) (singleRepeatContent b) r := by
  have hk : IsQuotientSurvivingContent (singleRepeatContent a) :=
    singleRepeatContent_quotientSurviving a
  have h := jointSingleRepeatTestThrough_mixedClusterCoefficient_permute_of_surviving
    htest hm hNL (singleRepeatContent a)
    (Equiv.swap a b) hk r
  rw [permuteContent_swap_singleRepeatContent a b] at h
  exact h

end

section

/-! ## The mixed generating series in separate marking variables -/

open MvPowerSeries

noncomputable def mixedMarkExponent {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) : PatternMember B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (mixedMarkCounts M)

theorem mixedMarkExponent_eq_iff {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (r : PatternMember B →₀ ℕ) :
    mixedMarkExponent M = r ↔ mixedMarkCounts M = r := by
  constructor
  · intro h
    exact congrArg (fun e : PatternMember B →₀ ℕ => (e : PatternMember B → ℕ)) h
  · intro h
    exact Finsupp.ext (congrFun h)

theorem mixedMarkExponent_sum {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) :
    mixedMarkExponent M = ∑ z ∈ M, Finsupp.single z.1 1 := by
  classical
  ext τ
  simp only [mixedMarkExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
    mixedMarkCounts, Finset.card_filter, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

theorem mixedMark_product_eq_monomial {m : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) :
    (∏ z ∈ M, MvPolynomial.X z.1 : MvPolynomial (PatternMember B) ℚ) =
      MvPolynomial.monomial (mixedMarkExponent M) 1 := by
  classical
  rw [mixedMarkExponent_sum]
  induction M using Finset.induction_on with
  | empty => simp
  | @insert z M hz ih =>
      rw [Finset.prod_insert hz, Finset.sum_insert hz, ih]
      simp only [MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

theorem mixedMarkCounts_all_occurrences {m n d : ℕ}
    (B : Finset (Pattern m)) (w : Word n d) :
    mixedMarkCounts (mixedOccurrenceMarks B w) = jointOccurrenceCounts B w := by
  funext τ
  rw [← card_mixedSelectionPatternStarts]
  have heq : mixedSelectionPatternStarts (mixedOccurrenceMarks B w) τ =
      occurrenceStarts τ.1 w := by
    ext i
    rw [mem_mixedSelectionPatternStarts_iff, mem_mixedOccurrenceMarks_iff,
      mem_occurrenceStarts_iff]
  rw [heq]
  rfl

noncomputable def literalJointOccurrenceSeries {m : ℕ}
    (B : Finset (Pattern m)) (d : ℕ) :
    MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ) :=
  fun v => ∑ w ∈ wordsWithContent v.degree d v,
    MvPolynomial.monomial (mixedMarkExponent (mixedOccurrenceMarks B w)) 1

noncomputable def literalJointMarkedSeries {m : ℕ}
    (B : Finset (Pattern m)) (d : ℕ) :
    MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ) :=
  fun v => ∑ w ∈ wordsWithContent v.degree d v,
    ∑ M ∈ mixedMarkedSelections B w, MvPolynomial.monomial (mixedMarkExponent M) 1

noncomputable def literalMixedClusterSeries {m : ℕ}
    (B : Finset (Pattern m)) (d : ℕ) :
    MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ) := by
  classical
  exact fun v => ∑ M ∈ (mixedAvailableMarks B v.degree).powerset.filter
      (fun M => ClusterStarts m v.degree (mixedSelectedStarts M) ∧
        ∀ p : Fin v.degree, ¬ MixedWindowPosetLess M p p),
    MvPolynomial.monomial (mixedMarkExponent M)
      (strictMixedWindowLabelContentCount M v.degree d v : ℚ)

/-- Independent substitution u_τ=1+t_τ, proved by expanding the powerset of
the actual pattern-and-position occurrence set. -/
theorem literalJointMarkedSeries_substitution {m : ℕ}
    (B : Finset (Pattern m)) (d : ℕ) :
    literalJointMarkedSeries B d =
      MvPowerSeries.map
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun τ => 1 + MvPolynomial.X τ))
        (literalJointOccurrenceSeries B d) := by
  classical
  apply MvPowerSeries.ext
  intro v
  rw [coeff_map]
  simp only [literalJointMarkedSeries, literalJointOccurrenceSeries, coeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← mixedMark_product_eq_monomial, map_prod]
  simp only [MvPolynomial.eval₂Hom_X', Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro M _
  exact (mixedMark_product_eq_monomial M).symm

theorem literalJointMarkedSeries_coefficient {m d : ℕ}
    (B : Finset (Pattern m)) (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ) :
    (coeff v (literalJointMarkedSeries B d)).coeff r =
      (jointMarkedCoefficient B v.degree d v r : ℚ) := by
  classical
  simp only [literalJointMarkedSeries, coeff_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, mixedMarkExponent_eq_iff,
    jointMarkedCoefficient, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← card_mixedMarkedSelectionsWithCounts]
  simp only [mixedMarkedSelectionsWithCounts, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem literalMixedClusterSeries_coefficient {m d : ℕ}
    (B : Finset (Pattern m)) (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ) :
    (coeff v (literalMixedClusterSeries B d)).coeff r =
      (mixedClusterCoefficient B v.degree d v r : ℚ) := by
  classical
  simp only [literalMixedClusterSeries, coeff_apply, MvPolynomial.coeff_sum,
    mixedClusterCoefficient, mixedClusterMarkSets, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hc : ClusterStarts m v.degree (mixedSelectedStarts M)
  <;> by_cases hr : mixedMarkCounts M = r
  <;> by_cases ha : ∀ p : Fin v.degree, ¬ MixedWindowPosetLess M p p
  <;> simp [hc, hr, ha, MvPolynomial.coeff_monomial, mixedMarkExponent_eq_iff]

theorem jointMarkedCoefficient_zero_of_wrong_degree
    {m n d : ℕ} (B : Finset (Pattern m)) (v : Fin d →₀ ℕ)
    (r : PatternMember B → ℕ) (hn : n ≠ v.degree) :
    jointMarkedCoefficient B n d v r = 0 := by
  classical
  rw [← card_mixedMarkedCoefficientSelections]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have h := (mem_mixedMarkedCoefficientSelections_iff B v r q).mp hq
  have hv := (wordContentExponent_eq_iff q.1 v).mpr h.1
  exact hn ((wordContentExponent_degree q.1).symm.trans (congrArg Finsupp.degree hv))

theorem mixedClusterCoefficient_zero_of_wrong_degree
    {m n d : ℕ} (B : Finset (Pattern m)) (v : Fin d →₀ ℕ)
    (r : PatternMember B → ℕ) (hn : n ≠ v.degree) :
    mixedClusterCoefficient B n d v r = 0 := by
  classical
  rw [← card_mixedClusterCoefficientObjects]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have h := (mem_mixedClusterCoefficientObjects_iff B n d v r q).mp hq
  have hv := (wordContentExponent_eq_iff q.2 v).mpr h.2.2
  exact hn ((wordContentExponent_degree q.2).symm.trans (congrArg Finsupp.degree hv))

/-- The bounded mixed quotient claim on the actual formal series. -/
theorem literalMixedClusterSeries_quotient_invariant_through
    {m d L : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (htest : SatisfiesJointSingleRepeatTestThrough B L) (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (MvPolynomial (PatternMember B) ℚ))
        (rename π (literalMixedClusterSeries B d)) =
      Ideal.Quotient.mk (paperBoundedSeriesIdeal d L (MvPolynomial (PatternMember B) ℚ))
        (literalMixedClusterSeries B d) := by
  apply (paperBoundedSeriesIdeal_quotient_eq_iff _ _).mpr
  intro v hv hL
  rw [series_coeff_rename_permutation]
  apply MvPolynomial.ext
  intro r
  rw [literalMixedClusterSeries_coefficient, literalMixedClusterSeries_coefficient,
    Finsupp.degree_mapDomain]
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  have hc := jointSingleRepeatTestThrough_mixedClusterCoefficient_permute_of_surviving
    htest (by omega) hL v π.symm hv r
  change (mixedClusterCoefficient B v.degree d (fun j => (v.mapDomain π.symm) j) r : ℚ) = _
  rw [heq, ← hc]

end

section

/-! ### Grouping the mixed convolution by the marking multidegree -/

noncomputable def boundedMixedClusterEquivLowerSucc {m n d : ℕ}
    (B : Finset (Pattern m)) (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    BoundedMixedClusterObject (n := n) B k r ≃
      LowerBoundedMixedClusterObject (n := n + 1) B k r where
  toFun q := by
    have hq := (mem_boundedMixedClusterTriples_iff B k r q.1).mp q.2
    refine ⟨⟨q.1, (mem_boundedMixedClusterTriples_iff B k r q.1).mpr
      ⟨hq.1.trans (Nat.le_succ n), hq.2⟩⟩, ?_⟩
    change q.1.1 < n + 1
    omega
  invFun q := by
    have hq := (mem_boundedMixedClusterTriples_iff B k r q.1.1).mp q.1.2
    have hlt : q.1.1.1 < n + 1 := q.2
    exact ⟨q.1.1, (mem_boundedMixedClusterTriples_iff B k r q.1.1).mpr
      ⟨by omega, hq.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mixedClusterConvolutionCoefficient_eq_sum_statistics
    {m n d : ℕ} (B : Finset (Pattern m)) (k : Fin d → ℕ)
    (r : PatternMember B → ℕ) :
    mixedClusterConvolutionCoefficient B n k r =
      ∑ stats : LowerMixedClusterStatistics (n := n + 1) B k r,
        mixedClusterCoefficient B stats.1.val d
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient B (n - stats.1.val) d
            (BoundedContent.residual k stats.2.1)
            (BoundedMixedMultidegree.residual r stats.2.2) := by
  classical
  have hlower :
      mixedClusterConvolutionCoefficient B n k r =
        ∑ q : LowerBoundedMixedClusterObject (n := n + 1) B k r,
          jointMarkedCoefficient B (n - q.1.toLocalFactor.length) d
            (removeMixedFactorContent k q.1.toLocalFactor)
            (removeMixedFactorMarkCounts r q.1.toLocalFactor) := by
    unfold mixedClusterConvolutionCoefficient
    exact Fintype.sum_equiv (boundedMixedClusterEquivLowerSucc B k r) _ _ (fun _ => rfl)
  have hgroup :
      mixedClusterConvolutionCoefficient B n k r =
        ∑ g : GroupedLowerMixedClusterObject (n := n + 1) B k r,
          jointMarkedCoefficient B (n - g.1.1.val) d
            (BoundedContent.residual k g.1.2.1)
            (BoundedMixedMultidegree.residual r g.1.2.2) := by
    rw [hlower]
    exact Fintype.sum_equiv
      (lowerBoundedMixedClusterObjectEquivGrouped B k r) _ _ (fun _ => rfl)
  rw [hgroup, Fintype.sum_sigma]
  apply Fintype.sum_congr
  rintro ⟨N, h, s⟩
  rw [show
      (∑ _q : {q : LowerBoundedMixedClusterObject (n := n + 1) B k r //
          lowerBoundedMixedClusterStatistics q = (N, h, s)},
        jointMarkedCoefficient B (n - N.val) d
          (BoundedContent.residual k h) (BoundedMixedMultidegree.residual r s)) =
        Fintype.card (LowerMixedClusterStatisticsFiber B k r N h s) *
          jointMarkedCoefficient B (n - N.val) d
            (BoundedContent.residual k h) (BoundedMixedMultidegree.residual r s) by simp]
  rw [card_lowerMixedStatisticsFiber_eq_mixedClusterCoefficient B k r N h s]

end

section

/-! ### Cauchy multiplication in both sets of variables -/

open MvPowerSeries

noncomputable def boundedMarkExponent {m : ℕ} {B : Finset (Pattern m)}
    {r : PatternMember B →₀ ℕ} (s : BoundedMixedMultidegree (B := B) r) :
    PatternMember B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm s.toMultidegree

theorem boundedMarkExponent_le {m : ℕ} {B : Finset (Pattern m)}
    {r : PatternMember B →₀ ℕ} (s : BoundedMixedMultidegree (B := B) r) :
    boundedMarkExponent s ≤ r := by
  intro τ
  exact Nat.le_of_lt_succ (s τ).isLt

noncomputable def markAntidiagonalEquiv {m : ℕ} (B : Finset (Pattern m))
    (r : PatternMember B →₀ ℕ) :
    BoundedMixedMultidegree (B := B) r ≃ ↥(Finset.antidiagonal r) where
  toFun s := ⟨(boundedMarkExponent s, r - boundedMarkExponent s),
    Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (boundedMarkExponent_le s))⟩
  invFun p := fun τ => ⟨p.1.1 τ, by
    have h := congrArg (fun e : PatternMember B →₀ ℕ => e τ)
      (Finset.mem_antidiagonal.mp p.2)
    change p.1.1 τ + p.1.2 τ = r τ at h
    omega⟩
  left_inv s := by funext τ; apply Fin.ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext τ; rfl
    · ext τ
      have h := congrArg (fun e : PatternMember B →₀ ℕ => e τ)
        (Finset.mem_antidiagonal.mp p.2)
      change p.1.1 τ + p.1.2 τ = r τ at h
      change r τ - p.1.1 τ = p.1.2 τ
      omega

theorem mixedSeries_product_content_coefficient {m d : ℕ}
    (B : Finset (Pattern m))
    (F G : MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ))
    (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ) :
    (coeff v (F * G)).coeff r =
      ∑ h : BoundedContent v, ∑ s : BoundedMixedMultidegree (B := B) r,
        (coeff (boundedContentExponent h) F).coeff (boundedMarkExponent s) *
          (coeff (v - boundedContentExponent h) G).coeff (r - boundedMarkExponent s) := by

  classical
  rw [coeff_mul, MvPolynomial.coeff_sum, ← Finset.sum_coe_sort]
  rw [← (contentAntidiagonalEquiv v).sum_comp]
  apply Fintype.sum_congr
  intro h
  rw [MvPolynomial.coeff_mul, ← Finset.sum_coe_sort]
  rw [← (markAntidiagonalEquiv B r).sum_comp]
  rfl

theorem mixedClusterConvolutionCoefficient_eq_content_antidiagonal
    {m d : ℕ} (B : Finset (Pattern m)) (v : Fin d →₀ ℕ)
    (r : PatternMember B →₀ ℕ) :
    mixedClusterConvolutionCoefficient B v.degree v r =
      ∑ h : BoundedContent v, ∑ s : BoundedMixedMultidegree (B := B) r,
        mixedClusterCoefficient B (boundedContentExponent h).degree d
            (boundedContentExponent h) (boundedMarkExponent s) *
          jointMarkedCoefficient B (v - boundedContentExponent h).degree d
            (v - boundedContentExponent h) (r - boundedMarkExponent s) := by
  classical
  rw [mixedClusterConvolutionCoefficient_eq_sum_statistics]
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
    have hzero := mixedClusterCoefficient_zero_of_wrong_degree B
      (boundedContentExponent h) s.toMultidegree hwrong
    change mixedClusterCoefficient B M.val d (boundedContentExponent h) s.toMultidegree * _ = 0
    rw [hzero, zero_mul]
  · simp

theorem literalMixedClusterSeries_mul_marked_coefficient {m d : ℕ}
    (B : Finset (Pattern m)) (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ) :
    (coeff v (literalMixedClusterSeries B d * literalJointMarkedSeries B d)).coeff r =
      (mixedClusterConvolutionCoefficient B v.degree v r : ℚ) := by
  rw [mixedSeries_product_content_coefficient,
    mixedClusterConvolutionCoefficient_eq_content_antidiagonal]
  simp only [literalMixedClusterSeries_coefficient, literalJointMarkedSeries_coefficient,
    Nat.cast_sum, Nat.cast_mul, Finsupp.coe_tsub]

end

section

/-! ### The mixed inverse in the power series ring -/

open MvPowerSeries

noncomputable def literalMixedE1Series {m : ℕ} (B : Finset (Pattern m)) (d : ℕ) :
    MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ) :=
  ∑ j : Fin d, X j

theorem literalMixedE1Series_mul_coefficient {m d : ℕ}
    (B : Finset (Pattern m))
    (F : MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ))
    (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ) :
    (coeff v (literalMixedE1Series B d * F)).coeff r =
      ∑ j : Fin d, if 0 < v j then
        (coeff (v - Finsupp.single j 1) F).coeff r else 0 := by
  classical
  simp only [literalMixedE1Series, Finset.sum_mul, map_sum,
    MvPolynomial.coeff_sum, X_def, coeff_monomial_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < v j
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr hj), ite_eq_left hj, one_mul]
  · rw [ite_eq_right (by simpa only [Finsupp.single_le_iff] using! hj), ite_eq_right hj]
    simp

theorem literalMixedE1Series_mul_marked_coefficient {m d n : ℕ}
    (B : Finset (Pattern m)) (v : Fin d →₀ ℕ) (r : PatternMember B →₀ ℕ)
    (hn : v.degree = n + 1) :
    (coeff v (literalMixedE1Series B d * literalJointMarkedSeries B d)).coeff r =
      ((∑ j : Fin d, if 0 < v j then
        jointMarkedCoefficient B n d (removeSingletonContent v j) r else 0) : ℕ) := by
  classical
  rw [literalMixedE1Series_mul_coefficient]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < v j
  · rw [ite_eq_left hj, ite_eq_left hj, literalJointMarkedSeries_coefficient]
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

theorem literalJointMarkedSeries_constant_one {m d : ℕ}
    (B : Finset (Pattern m)) (hm : 0 < m) :
    constantCoeff (literalJointMarkedSeries B d) = 1 := by
  classical
  apply MvPolynomial.ext
  intro r
  rw [← coeff_zero_eq_constantCoeff_apply, literalJointMarkedSeries_coefficient]
  have hzero : (∀ τ, r τ = 0) ↔ r = 0 := by
    constructor
    · exact fun h => Finsupp.ext h
    · rintro rfl; simp
  simp only [map_zero, jointMarkedCoefficient_zero B hm, Finsupp.coe_zero,
    Pi.zero_apply, eq_self, implies_true, true_and, hzero, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, MvPolynomial.coeff_one]
  simp only [eq_comm]

theorem literalMixedClusterSeries_constant_zero {m d : ℕ}
    (B : Finset (Pattern m)) (hm : 0 < m) :
    constantCoeff (literalMixedClusterSeries B d) = 0 := by
  apply MvPolynomial.ext
  intro r
  rw [← coeff_zero_eq_constantCoeff_apply, literalMixedClusterSeries_coefficient]
  simp [mixedClusterCoefficient_zero_of_patternLength_pos B hm]

/-- The literal identity displayed as eq:mixedGF in the manuscript. -/
theorem literalJointMarkedSeries_formal_inverse {m d : ℕ}
    (B : Finset (Pattern m)) (hm : 2 ≤ m) :
    (1 - literalMixedE1Series B d - literalMixedClusterSeries B d) *
      literalJointMarkedSeries B d = 1 := by
  classical
  apply MvPowerSeries.ext
  intro v
  cases hn : v.degree with
  | zero =>
      have hv : v = 0 := (Finsupp.degree_eq_zero_iff v).mp hn
      subst v
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
        literalJointMarkedSeries_constant_one B (by omega),
        literalMixedClusterSeries_constant_zero B (by omega)]
      simp [literalMixedE1Series]
  | succ n =>
      apply MvPolynomial.ext
      intro r
      rw [sub_mul, sub_mul, one_mul]
      simp only [map_sub, MvPolynomial.coeff_sub]
      rw [literalJointMarkedSeries_coefficient,
        literalMixedE1Series_mul_marked_coefficient B v r hn,
        literalMixedClusterSeries_mul_marked_coefficient]
      have h := jointMarkedCoefficient_succ_mixedClusterConvolution_recurrence
        (n := n) B (by omega) v r
      have hrat : (jointMarkedCoefficient B (n + 1) d v r : ℚ) =
        ((∑ j : Fin d, if 0 < v j then
            jointMarkedCoefficient B n d (removeSingletonContent v j) r else 0) : ℕ) +
          (mixedClusterConvolutionCoefficient B (n + 1) v r : ℚ) := by
        exact_mod_cast h
      have hv : v ≠ 0 := by intro hv; subst v; simp at hn
      rw [hn, hrat, coeff_one, ite_eq_right hv]
      simp

theorem literalJointMarkedSeries_quotient_invariant
    {m d : ℕ} (B : Finset (Pattern m))
    (htest : SatisfiesJointSingleRepeatTest B) (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperSeriesIdeal d (MvPolynomial (PatternMember B) ℚ))
        (rename π (literalJointMarkedSeries B d)) =
      Ideal.Quotient.mk (paperSeriesIdeal d (MvPolynomial (PatternMember B) ℚ))
        (literalJointMarkedSeries B d) := by
  apply (paperSeriesIdeal_quotient_eq_iff _ _).mpr
  intro v hv
  rw [series_coeff_rename_permutation]
  apply MvPolynomial.ext
  intro r
  rw [literalJointMarkedSeries_coefficient, literalJointMarkedSeries_coefficient,
    Finsupp.degree_mapDomain]
  have heq : (fun j => (v.mapDomain π.symm) j) = permuteContent π.symm v := by
    funext j
    simp [permuteContent, Finsupp.mapDomain_equiv_apply]
  have hc := jointSingleRepeatTest_jointMarkedCoefficient_permute_of_surviving
    (n := v.degree) htest v π.symm hv r
  change (jointMarkedCoefficient B v.degree d (fun j => (v.mapDomain π.symm) j) r : ℚ) = _
  rw [heq, ← hc]

theorem literalMixedE1Series_rename {m d : ℕ} (B : Finset (Pattern m))
    (π : Equiv.Perm (Fin d)) :
    rename π (literalMixedE1Series B d) = literalMixedE1Series B d := by
  simp only [literalMixedE1Series, map_sum, rename_X]
  exact Equiv.sum_comp π _

/-- Mixed quotient symmetry by the paper's inverse-uniqueness argument,
with the full pattern-indexed coefficient ring. -/
theorem literalMixedClusterSeries_quotient_invariant {m d : ℕ}
    (B : Finset (Pattern m)) (hm : 2 ≤ m) (htest : SatisfiesJointSingleRepeatTest B)
    (π : Equiv.Perm (Fin d)) :
    Ideal.Quotient.mk (paperSeriesIdeal d (MvPolynomial (PatternMember B) ℚ))
        (rename π (literalMixedClusterSeries B d)) =
      Ideal.Quotient.mk (paperSeriesIdeal d (MvPolynomial (PatternMember B) ℚ))
        (literalMixedClusterSeries B d) := by
  let q := Ideal.Quotient.mk (paperSeriesIdeal d (MvPolynomial (PatternMember B) ℚ))
  have hmul : q (literalJointMarkedSeries B d) *
      q (1 - literalMixedE1Series B d - literalMixedClusterSeries B d) = 1 := by
    rw [← map_mul, mul_comm, literalJointMarkedSeries_formal_inverse B hm, map_one]
  have hinv := paperSeriesQuotient_inverse_permute (literalJointMarkedSeries B d)
    (literalJointMarkedSeries_constant_one B (by omega)) π
    (literalJointMarkedSeries_quotient_invariant B htest π)
    (q (1 - literalMixedE1Series B d - literalMixedClusterSeries B d)) hmul
  change q (rename π (1 - literalMixedE1Series B d - literalMixedClusterSeries B d)) =
    q (1 - literalMixedE1Series B d - literalMixedClusterSeries B d) at hinv
  simp only [map_sub, map_one, literalMixedE1Series_rename] at hinv
  exact sub_right_inj.mp hinv

end

section

/-! ### The mixed identity in each physical degree -/

/-- Coefficient of the manuscript `e₁ F_B` term at one exact host length,
content, and complete pattern-indexed mark multidegree. -/
noncomputable def jointE1ConvolutionCoefficient
    {m d : ℕ} (B : Finset (Pattern m)) (n : ℕ)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | q + 1 =>
      ∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B q d (removeSingletonContent k a) r
        else 0

@[simp] theorem jointE1ConvolutionCoefficient_zero
    {m d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointE1ConvolutionCoefficient B 0 k r = 0 := rfl

@[simp] theorem jointE1ConvolutionCoefficient_succ
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointE1ConvolutionCoefficient B (n + 1) k r =
      ∑ a : Fin d,
        if 0 < k a then
          jointMarkedCoefficient B n d (removeSingletonContent k a) r
        else 0 := rfl

theorem lowerMixedClusterConvolutionCoefficient_zero
    {m d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    lowerMixedClusterConvolutionCoefficient B 0 k r = 0 := by
  classical
  unfold lowerMixedClusterConvolutionCoefficient
  apply Finset.sum_eq_zero
  intro q hq
  simp

theorem mixedClusterCoefficient_zero_length
    {m d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B 0 d k r = 0 := by
  classical
  unfold mixedClusterCoefficient
  apply Finset.sum_eq_zero
  intro M hM
  have hdata := (mem_mixedClusterMarkSets_iff B 0 r M).mp hM
  have hm0 := hdata.2.1.1
  omega

/-- Exact coefficientwise finite-carrier form of
`F_B(x, 1+t) = 1 + (e₁(x) + C_B(x,t)) F_B(x,1+t)`, equivalently manuscript
equation `eq:mixedGF`.  The last summand consists only of strictly shorter
literal mixed-cluster heads, making the identity triangular in physical host
length. -/
theorem jointMarkedCoefficient_mixedGF_degreewise
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      (if n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) then 1 else 0) +
      jointE1ConvolutionCoefficient B n k r +
      mixedClusterCoefficient B n d k r +
      lowerMixedClusterConvolutionCoefficient B n k r := by
  cases n with
  | zero =>
      rw [jointMarkedCoefficient_zero B hm]
      rw [mixedClusterCoefficient_zero_length B hm]
      rw [lowerMixedClusterConvolutionCoefficient_zero]
      simp
  | succ n =>
      rw [jointMarkedCoefficient_mixedCluster_triangular_recurrence B hm]
      simp

/-- Coefficientwise extraction of the literal mixed-cluster series from the
same marked-word series and its strictly lower convolution. -/
theorem mixedClusterCoefficient_eq_jointMarked_sub_lower
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    mixedClusterCoefficient B n d k r =
      jointMarkedCoefficient B n d k r -
        (if n = 0 ∧ (∀ j, k j = 0) ∧ (∀ τ, r τ = 0) then 1 else 0) -
        jointE1ConvolutionCoefficient B n k r -
        lowerMixedClusterConvolutionCoefficient B n k r := by
  have h := jointMarkedCoefficient_mixedGF_degreewise (n := n) B hm k r
  omega

end

section

/-! ## Proposition 5.2, the family {12435, 13245} -/

def jointFailureFamily : Finset (Pattern 5) :=
  {pattern12435, pattern13245}

theorem pattern12435_ne_pattern13245 : pattern12435 ≠ pattern13245 := by
  decide

def jointFailureA : PatternMember jointFailureFamily :=
  ⟨pattern12435, by simp [jointFailureFamily]⟩

def jointFailureB : PatternMember jointFailureFamily :=
  ⟨pattern13245, by simp [jointFailureFamily]⟩

def jointFailureMarkDegree : PatternMember jointFailureFamily → ℕ :=
  fun _ => 1

/-- Manuscript content `(1,1,1,2,1,1,1)`. -/
def jointFailureFourthDoubleContent : Fin 7 → ℕ :=
  singleRepeatContent (3 : Fin 7)

/-- Manuscript content `(2,1,1,1,1,1,1)`. -/
def jointFailureFirstDoubleContent : Fin 7 → ℕ :=
  singleRepeatContent (0 : Fin 7)

theorem jointFailure_pattern_product
    (w : Word 8 7) :
    (∏ τ : PatternMember jointFailureFamily,
      Nat.choose (occurrenceCount τ.1 w) (jointFailureMarkDegree τ)) =
      occurrenceCount pattern12435 w * occurrenceCount pattern13245 w := by
  classical
  simp only [jointFailureMarkDegree, Nat.choose_one_right]
  rw [← Finset.prod_subtype jointFailureFamily (fun _ => Iff.rfl)
    (fun σ => occurrenceCount σ w)]
  simp [jointFailureFamily, pattern12435_ne_pattern13245]

/-- The literal joint marked coefficient is exactly the first displayed
mixed moment in the manuscript, before its numerical evaluation. -/
theorem jointFailureMarkedCoefficient_eq_fourthDoubleMoment :
    jointMarkedCoefficient jointFailureFamily 8 7
      jointFailureFourthDoubleContent jointFailureMarkDegree =
      ∑ w ∈ wordsWithContent 8 7 jointFailureFourthDoubleContent,
        occurrenceCount pattern12435 w * occurrenceCount pattern13245 w := by
  unfold jointMarkedCoefficient
  apply Finset.sum_congr rfl
  intro w hw
  exact jointFailure_pattern_product w

/-- The second literal joint marked coefficient is the manuscript's
first-letter-double mixed moment. -/
theorem jointFailureMarkedCoefficient_eq_firstDoubleMoment :
    jointMarkedCoefficient jointFailureFamily 8 7
      jointFailureFirstDoubleContent jointFailureMarkDegree =
      ∑ w ∈ wordsWithContent 8 7 jointFailureFirstDoubleContent,
        occurrenceCount pattern12435 w * occurrenceCount pattern13245 w := by
  unfold jointMarkedCoefficient
  apply Finset.sum_congr rfl
  intro w hw
  exact jointFailure_pattern_product w

end

section

/-! ### The four compatible ordered overlaps -/

def jointFailureAB1Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureA, 0), (jointFailureB, 1)}

def jointFailureBA2Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureB, 0), (jointFailureA, 2)}

def jointFailureAB3Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureA, 0), (jointFailureB, 3)}

def jointFailureBA3Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureB, 0), (jointFailureA, 3)}

/-- The two remaining ordered start assignments at lengths six and seven;
both are inconsistent and are excluded by explicit comparison cycles. -/
def jointFailureBA1Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureB, 0), (jointFailureA, 1)}

def jointFailureAB2Marks : Finset (MixedMark jointFailureFamily) :=
  {(jointFailureA, 0), (jointFailureB, 2)}

def jointFailureAB1Word : Word 6 6 := ![0, 1, 3, 2, 4, 5]
def jointFailureBA2Word : Word 7 7 := ![0, 2, 1, 3, 5, 4, 6]
def jointFailureAB3Word : Word 8 7 := ![0, 1, 3, 2, 4, 3, 5, 6]
def jointFailureBA3Word : Word 8 8 := ![0, 2, 1, 3, 4, 6, 5, 7]

theorem jointFailureAB1_occA :
    OccurrenceAt pattern12435 jointFailureAB1Word 0 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureAB1_occB :
    OccurrenceAt pattern13245 jointFailureAB1Word 1 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureBA2_occB :
    OccurrenceAt pattern13245 jointFailureBA2Word 0 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureBA2_occA :
    OccurrenceAt pattern12435 jointFailureBA2Word 2 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureAB3_occA :
    OccurrenceAt pattern12435 jointFailureAB3Word 0 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureAB3_occB :
    OccurrenceAt pattern13245 jointFailureAB3Word 3 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureBA3_occB :
    OccurrenceAt pattern13245 jointFailureBA3Word 0 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureBA3_occA :
    OccurrenceAt pattern12435 jointFailureBA3Word 3 := by
  refine ⟨by omega, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem jointFailureMarkCounts_pair
    (i j : ℕ) :
    mixedMarkCounts
      ({(jointFailureA, i), (jointFailureB, j)} :
        Finset (MixedMark jointFailureFamily)) =
      jointFailureMarkDegree := by
  funext τ
  have hAB : jointFailureA ≠ jointFailureB := by
    intro h
    exact pattern12435_ne_pattern13245 (congrArg Subtype.val h)
  have hBA : jointFailureB ≠ jointFailureA := Ne.symm hAB
  have hcases : τ = jointFailureA ∨ τ = jointFailureB := by
    rcases τ with ⟨σ, hσ⟩
    have hsigma : σ = pattern12435 ∨ σ = pattern13245 := by
      simpa [jointFailureFamily] using hσ
    rcases hsigma with hA | hB
    · left
      apply Subtype.ext
      exact hA
    · right
      apply Subtype.ext
      exact hB
  rcases hcases with rfl | rfl
  · unfold mixedMarkCounts jointFailureMarkDegree
    rw [show
      ((({(jointFailureA, i), (jointFailureB, j)} :
          Finset (MixedMark jointFailureFamily)).filter
        fun z => z.1 = jointFailureA)) = {(jointFailureA, i)} by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hfst⟩
            rcases hz with rfl | rfl
            · rfl
            · exact (hBA hfst).elim
          · intro hz
            subst z
            exact ⟨Or.inl rfl, rfl⟩]
    simp
  · unfold mixedMarkCounts jointFailureMarkDegree
    rw [show
      ((({(jointFailureA, i), (jointFailureB, j)} :
          Finset (MixedMark jointFailureFamily)).filter
        fun z => z.1 = jointFailureB)) = {(jointFailureB, j)} by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hfst⟩
            rcases hz with rfl | rfl
            · exact (hAB hfst).elim
            · rfl
          · intro hz
            subst z
            exact ⟨Or.inr rfl, rfl⟩]
    simp

theorem jointFailureAB1_mem_clusterMarkSets :
    jointFailureAB1Marks ∈
      mixedClusterMarkSets jointFailureFamily 6 jointFailureMarkDegree := by
  apply (mem_mixedClusterMarkSets_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (mem_mixedAvailableMarks_iff _ _ _).mpr
    simp [jointFailureAB1Marks] at hz
    rcases hz with rfl | rfl <;> simp [availableStarts]
  · norm_num [jointFailureAB1Marks, mixedSelectedStarts, ClusterStarts]

  · exact jointFailureMarkCounts_pair 0 1
  · apply mixed_marked_selection_acyclic jointFailureFamily
      jointFailureAB1Word jointFailureAB1Marks
    intro z hz
    simp [jointFailureAB1Marks] at hz
    rcases hz with rfl | rfl
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureAB1_occA
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureAB1_occB

theorem jointFailureBA2_mem_clusterMarkSets :
    jointFailureBA2Marks ∈
      mixedClusterMarkSets jointFailureFamily 7 jointFailureMarkDegree := by
  apply (mem_mixedClusterMarkSets_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (mem_mixedAvailableMarks_iff _ _ _).mpr
    simp [jointFailureBA2Marks] at hz
    rcases hz with rfl | rfl <;> simp [availableStarts]
  · norm_num [jointFailureBA2Marks, mixedSelectedStarts, ClusterStarts]

  · simpa [jointFailureBA2Marks, Finset.pair_comm] using
      jointFailureMarkCounts_pair 2 0
  · apply mixed_marked_selection_acyclic jointFailureFamily
      jointFailureBA2Word jointFailureBA2Marks
    intro z hz
    simp [jointFailureBA2Marks] at hz
    rcases hz with rfl | rfl
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureBA2_occB
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureBA2_occA

theorem jointFailureAB3_mem_clusterMarkSets :
    jointFailureAB3Marks ∈
      mixedClusterMarkSets jointFailureFamily 8 jointFailureMarkDegree := by
  apply (mem_mixedClusterMarkSets_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (mem_mixedAvailableMarks_iff _ _ _).mpr
    simp [jointFailureAB3Marks] at hz
    rcases hz with rfl | rfl <;> simp [availableStarts]
  · norm_num [jointFailureAB3Marks, mixedSelectedStarts, ClusterStarts]

  · exact jointFailureMarkCounts_pair 0 3
  · apply mixed_marked_selection_acyclic jointFailureFamily
      jointFailureAB3Word jointFailureAB3Marks
    intro z hz
    simp [jointFailureAB3Marks] at hz
    rcases hz with rfl | rfl
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureAB3_occA
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureAB3_occB

theorem jointFailureBA3_mem_clusterMarkSets :
    jointFailureBA3Marks ∈
      mixedClusterMarkSets jointFailureFamily 8 jointFailureMarkDegree := by
  apply (mem_mixedClusterMarkSets_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (mem_mixedAvailableMarks_iff _ _ _).mpr
    simp [jointFailureBA3Marks] at hz
    rcases hz with rfl | rfl <;> simp [availableStarts]
  · norm_num [jointFailureBA3Marks, mixedSelectedStarts, ClusterStarts]

  · simpa [jointFailureBA3Marks, Finset.pair_comm] using
      jointFailureMarkCounts_pair 3 0
  · apply mixed_marked_selection_acyclic jointFailureFamily
      jointFailureBA3Word jointFailureBA3Marks
    intro z hz
    simp [jointFailureBA3Marks] at hz
    rcases hz with rfl | rfl
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureBA3_occB
    · exact (mem_mixedOccurrenceMarks_iff _ _ _).mpr jointFailureBA3_occA

theorem jointFailureBA1_cycle :
    MixedWindowPosetLess jointFailureBA1Marks (1 : Fin 6) (1 : Fin 6) := by
  have hA : MixedWindowChainLess jointFailureBA1Marks
      (1 : Fin 6) (2 : Fin 6) := by
    refine ⟨(jointFailureA, 1), by simp [jointFailureBA1Marks],
      (0 : Fin 5), (1 : Fin 5), by norm_num, by norm_num, ?_⟩
    decide
  have hB : MixedWindowChainLess jointFailureBA1Marks
      (2 : Fin 6) (1 : Fin 6) := by
    refine ⟨(jointFailureB, 0), by simp [jointFailureBA1Marks],
      (2 : Fin 5), (1 : Fin 5), by norm_num, by norm_num, ?_⟩
    decide
  exact Relation.TransGen.trans
    (Relation.TransGen.single hA) (Relation.TransGen.single hB)

theorem jointFailureAB2_cycle :
    MixedWindowPosetLess jointFailureAB2Marks (2 : Fin 7) (2 : Fin 7) := by
  have hB₁ : MixedWindowChainLess jointFailureAB2Marks
      (2 : Fin 7) (4 : Fin 7) := by
    refine ⟨(jointFailureB, 2), by simp [jointFailureAB2Marks],
      (0 : Fin 5), (2 : Fin 5), by norm_num, by norm_num, ?_⟩
    decide
  have hB₂ : MixedWindowChainLess jointFailureAB2Marks
      (4 : Fin 7) (3 : Fin 7) := by
    refine ⟨(jointFailureB, 2), by simp [jointFailureAB2Marks],
      (2 : Fin 5), (1 : Fin 5), by norm_num, by norm_num, ?_⟩
    decide
  have hA : MixedWindowChainLess jointFailureAB2Marks
      (3 : Fin 7) (2 : Fin 7) := by
    refine ⟨(jointFailureA, 0), by simp [jointFailureAB2Marks],
      (3 : Fin 5), (2 : Fin 5), by norm_num, by norm_num, ?_⟩
    decide
  exact Relation.TransGen.trans
    (Relation.TransGen.trans
      (Relation.TransGen.single hB₁) (Relation.TransGen.single hB₂))
    (Relation.TransGen.single hA)

theorem jointFailureBA1_not_mem_clusterMarkSets :
    jointFailureBA1Marks ∉
      mixedClusterMarkSets jointFailureFamily 6 jointFailureMarkDegree := by
  intro hmem
  have hirr :=
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp hmem).2.2.2
  exact hirr (1 : Fin 6) jointFailureBA1_cycle

theorem jointFailureAB2_not_mem_clusterMarkSets :
    jointFailureAB2Marks ∉
      mixedClusterMarkSets jointFailureFamily 7 jointFailureMarkDegree := by
  intro hmem
  have hirr :=
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp hmem).2.2.2
  exact hirr (2 : Fin 7) jointFailureAB2_cycle

end

section

/-! ### Classifying clusters contributing to the mixed moment -/

theorem jointFailure_member_eq_A_or_B
    (τ : PatternMember jointFailureFamily) :
    τ = jointFailureA ∨ τ = jointFailureB := by
  rcases τ with ⟨σ, hσ⟩
  have hsigma : σ = pattern12435 ∨ σ = pattern13245 := by
    simpa [jointFailureFamily] using hσ
  rcases hsigma with hA | hB
  · left
    apply Subtype.ext
    exact hA
  · right
    apply Subtype.ext
    exact hB

/-- Exact complete-mark reconstruction at multidegree `(1,1)`. -/
theorem mixedMarkSet_eq_jointFailure_pair
    (M : Finset (MixedMark jointFailureFamily))
    (hcounts : mixedMarkCounts M = jointFailureMarkDegree) :
    ∃ i j : ℕ, M = {(jointFailureA, i), (jointFailureB, j)} := by
  have hAcard : (mixedSelectionPatternStarts M jointFailureA).card = 1 := by
    rw [card_mixedSelectionPatternStarts, hcounts]
    rfl
  have hBcard : (mixedSelectionPatternStarts M jointFailureB).card = 1 := by
    rw [card_mixedSelectionPatternStarts, hcounts]
    rfl
  rcases Finset.card_eq_one.mp hAcard with ⟨i, hi⟩
  rcases Finset.card_eq_one.mp hBcard with ⟨j, hj⟩
  refine ⟨i, j, ?_⟩
  rw [← patternStartsToMixedSelection_mixedSelectionPatternStarts M]
  ext z
  rw [mem_patternStartsToMixedSelection_iff]
  rcases jointFailure_member_eq_A_or_B z.1 with hA | hB
  · have hz : z.1 = jointFailureA := hA
    rw [hz, hi]
    simp only [Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro hstart
      left
      apply Prod.ext
      · exact hz
      · exact hstart
    · intro hpair
      rcases hpair with hpair | hpair
      · exact congrArg Prod.snd hpair
      · have hBA : jointFailureB ≠ jointFailureA := by
          intro h
          exact pattern12435_ne_pattern13245
            (congrArg Subtype.val h.symm)
        exact (hBA ((congrArg Prod.fst hpair).symm.trans hz)).elim
  · have hz : z.1 = jointFailureB := hB
    rw [hz, hj]
    have hAB : jointFailureA ≠ jointFailureB := by
      intro h
      exact pattern12435_ne_pattern13245 (congrArg Subtype.val h)
    simp only [Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro hstart
      right
      apply Prod.ext
      · exact hz
      · exact hstart
    · intro hpair
      rcases hpair with hpair | hpair
      · exact (hAB ((congrArg Prod.fst hpair).symm.trans hz)).elim
      · exact congrArg Prod.snd hpair

theorem mixedClusterMarkSets_jointFailure_six :
    mixedClusterMarkSets jointFailureFamily 6 jointFailureMarkDegree =
      {jointFailureAB1Marks} := by
  ext M
  constructor
  · intro hM
    have hdata :=
      (mem_mixedClusterMarkSets_iff _ _ _ _).mp hM
    rcases mixedMarkSet_eq_jointFailure_pair M hdata.2.2.1 with
      ⟨i, j, rfl⟩
    have hcluster := hdata.2.1
    have hzero : 0 = i ∨ 0 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.1
    have hone : 1 = i ∨ 1 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.2.1
    rcases hzero with hzi | hzj <;> rcases hone with hoi | hoj
    · omega
    · subst i
      subst j
      simp [jointFailureAB1Marks]
    · subst i
      subst j
      have hEq :
          ({(jointFailureA, 1), (jointFailureB, 0)} :
            Finset (MixedMark jointFailureFamily)) =
            jointFailureBA1Marks := by
        ext z
        simp [jointFailureBA1Marks, or_comm]
      have hirr := hdata.2.2.2
      exfalso
      exact hirr (1 : Fin 6) (hEq ▸ jointFailureBA1_cycle)
    · omega
  · intro hM
    simp only [Finset.mem_singleton] at hM
    subst M
    exact jointFailureAB1_mem_clusterMarkSets

theorem mixedClusterMarkSets_jointFailure_seven :
    mixedClusterMarkSets jointFailureFamily 7 jointFailureMarkDegree =
      {jointFailureBA2Marks} := by
  ext M
  constructor
  · intro hM
    have hdata :=
      (mem_mixedClusterMarkSets_iff _ _ _ _).mp hM
    rcases mixedMarkSet_eq_jointFailure_pair M hdata.2.2.1 with
      ⟨i, j, rfl⟩
    have hcluster := hdata.2.1
    have hzero : 0 = i ∨ 0 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.1
    have htwo : 2 = i ∨ 2 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.2.1
    rcases hzero with hzi | hzj <;> rcases htwo with hti | htj
    · omega
    · subst i
      subst j
      have hEq :
          ({(jointFailureA, 0), (jointFailureB, 2)} :
            Finset (MixedMark jointFailureFamily)) =
            jointFailureAB2Marks := by rfl
      have hirr := hdata.2.2.2
      exfalso
      exact hirr (2 : Fin 7) (hEq ▸ jointFailureAB2_cycle)
    · subst i
      subst j
      simp only [Finset.mem_singleton, jointFailureBA2Marks]
      exact Finset.pair_comm (jointFailureA, 2) (jointFailureB, 0)
    · omega
  · intro hM
    simp only [Finset.mem_singleton] at hM
    subst M
    exact jointFailureBA2_mem_clusterMarkSets

theorem mixedClusterMarkSets_jointFailure_eight :
    mixedClusterMarkSets jointFailureFamily 8 jointFailureMarkDegree =
      {jointFailureAB3Marks, jointFailureBA3Marks} := by
  ext M
  constructor
  · intro hM
    have hdata :=
      (mem_mixedClusterMarkSets_iff _ _ _ _).mp hM
    rcases mixedMarkSet_eq_jointFailure_pair M hdata.2.2.1 with
      ⟨i, j, rfl⟩
    have hcluster := hdata.2.1
    have hzero : 0 = i ∨ 0 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.1
    have hthree : 3 = i ∨ 3 = j := by
      simpa [mixedSelectedStarts] using hcluster.2.2.1
    rcases hzero with hzi | hzj <;> rcases hthree with hti | htj
    · omega
    · subst i
      subst j
      apply Finset.mem_insert.mpr
      exact Or.inl rfl
    · subst i
      subst j
      apply Finset.mem_insert.mpr
      apply Or.inr
      apply Finset.mem_singleton.mpr
      simpa only [jointFailureBA3Marks] using
        (Finset.pair_comm (jointFailureA, 3) (jointFailureB, 0))
    · omega
  · intro hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact jointFailureAB3_mem_clusterMarkSets
    · exact jointFailureBA3_mem_clusterMarkSets

end

section

/-! ### Counting strict labelings of those clusters -/

/-- The literal nonchain host word `12435467`, with alphabet letters
represented by `0,1,2,3,4,5,6`. -/
theorem jointFailureAB3Word_strict_labeling :
    IsStrictMixedWindowLabeling jointFailureAB3Marks jointFailureAB3Word := by
  have hbound : ∀ z ∈ jointFailureAB3Marks, z.2 + 5 ≤ 8 := by
    intro z hz
    simp only [jointFailureAB3Marks, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  have hoccurrences : ∀ z ∈ jointFailureAB3Marks,
      OccurrenceAt z.1.1 jointFailureAB3Word z.2 := by
    intro z hz
    simp only [jointFailureAB3Marks, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact jointFailureAB3_occA
    · exact jointFailureAB3_occB
  exact (mixed_selected_occurrences_iff_strict_labeling
    jointFailureAB3Marks jointFailureAB3Word hbound).mp hoccurrences

private theorem jointFailureAB3Word_zero :
    jointFailureAB3Word (0 : Fin 8) = 0 := rfl
private theorem jointFailureAB3Word_one :
    jointFailureAB3Word (1 : Fin 8) = 1 := rfl
private theorem jointFailureAB3Word_two :
    jointFailureAB3Word (2 : Fin 8) = 3 := rfl
private theorem jointFailureAB3Word_three :
    jointFailureAB3Word (3 : Fin 8) = 2 := rfl
private theorem jointFailureAB3Word_four :
    jointFailureAB3Word (4 : Fin 8) = 4 := rfl
private theorem jointFailureAB3Word_five :
    jointFailureAB3Word (5 : Fin 8) = 3 := rfl
private theorem jointFailureAB3Word_six :
    jointFailureAB3Word (6 : Fin 8) = 5 := rfl
private theorem jointFailureAB3Word_seven :
    jointFailureAB3Word (7 : Fin 8) = 6 := rfl

private theorem jointFailureAB3_content_fourthDouble :
    ∀ j : Fin 7, content jointFailureAB3Word j =
      jointFailureFourthDoubleContent j := by
  intro j
  fin_cases j <;> decide

private theorem jointFailureAB3_strictLabels_forced
    (w : Word 8 7) (hw : IsStrictMixedWindowLabeling jointFailureAB3Marks w) :
    w = jointFailureAB3Word := by
  have h01 : MixedWindowChainLess jointFailureAB3Marks (0 : Fin 8) (1 : Fin 8) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB3Marks],
      0, 1, by norm_num, by norm_num, by decide⟩
  have h13 : MixedWindowChainLess jointFailureAB3Marks (1 : Fin 8) (3 : Fin 8) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB3Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h32 : MixedWindowChainLess jointFailureAB3Marks (3 : Fin 8) (2 : Fin 8) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB3Marks],
      3, 2, by norm_num, by norm_num, by decide⟩
  have h24 : MixedWindowChainLess jointFailureAB3Marks (2 : Fin 8) (4 : Fin 8) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB3Marks],
      2, 4, by norm_num, by norm_num, by decide⟩
  have h46 : MixedWindowChainLess jointFailureAB3Marks (4 : Fin 8) (6 : Fin 8) :=
    ⟨(jointFailureB, 3), by simp [jointFailureAB3Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h67 : MixedWindowChainLess jointFailureAB3Marks (6 : Fin 8) (7 : Fin 8) :=
    ⟨(jointFailureB, 3), by simp [jointFailureAB3Marks],
      3, 4, by norm_num, by norm_num, by decide⟩
  have h35 : MixedWindowChainLess jointFailureAB3Marks (3 : Fin 8) (5 : Fin 8) :=
    ⟨(jointFailureB, 3), by simp [jointFailureAB3Marks],
      0, 2, by norm_num, by norm_num, by decide⟩
  have h54 : MixedWindowChainLess jointFailureAB3Marks (5 : Fin 8) (4 : Fin 8) :=
    ⟨(jointFailureB, 3), by simp [jointFailureAB3Marks],
      2, 1, by norm_num, by norm_num, by decide⟩
  have i01 : w 0 < w 1 := hw _ _ (Relation.TransGen.single h01)
  have i13 : w 1 < w 3 := hw _ _ (Relation.TransGen.single h13)
  have i32 : w 3 < w 2 := hw _ _ (Relation.TransGen.single h32)
  have i24 : w 2 < w 4 := hw _ _ (Relation.TransGen.single h24)
  have i46 : w 4 < w 6 := hw _ _ (Relation.TransGen.single h46)
  have i67 : w 6 < w 7 := hw _ _ (Relation.TransGen.single h67)
  have i35 : w 3 < w 5 := hw _ _ (Relation.TransGen.single h35)
  have i54 : w 5 < w 4 := hw _ _ (Relation.TransGen.single h54)
  have hb : ∀ p : Fin 8, (w p).val < 7 := fun p => (w p).isLt
  have hc0 : (jointFailureAB3Word 0).val = 0 := by
    rw [jointFailureAB3Word_zero]; rfl
  have hc1 : (jointFailureAB3Word 1).val = 1 := by
    rw [jointFailureAB3Word_one]; rfl
  have hc2 : (jointFailureAB3Word 2).val = 3 := by
    rw [jointFailureAB3Word_two]; rfl
  have hc3 : (jointFailureAB3Word 3).val = 2 := by
    rw [jointFailureAB3Word_three]; rfl
  have hc4 : (jointFailureAB3Word 4).val = 4 := by
    rw [jointFailureAB3Word_four]; rfl
  have hc5 : (jointFailureAB3Word 5).val = 3 := by
    rw [jointFailureAB3Word_five]; rfl
  have hc6 : (jointFailureAB3Word 6).val = 5 := by
    rw [jointFailureAB3Word_six]; rfl
  have hc7 : (jointFailureAB3Word 7).val = 6 := by
    rw [jointFailureAB3Word_seven]; rfl
  have hp0 : w 0 = jointFailureAB3Word 0 := by
    apply Fin.ext; omega
  have hp1 : w 1 = jointFailureAB3Word 1 := by
    apply Fin.ext; omega
  have hp2 : w 2 = jointFailureAB3Word 2 := by
    apply Fin.ext; omega
  have hp3 : w 3 = jointFailureAB3Word 3 := by
    apply Fin.ext; omega
  have hp4 : w 4 = jointFailureAB3Word 4 := by
    apply Fin.ext; omega
  have hp5 : w 5 = jointFailureAB3Word 5 := by
    apply Fin.ext; omega
  have hp6 : w 6 = jointFailureAB3Word 6 := by
    apply Fin.ext; omega
  have hp7 : w 7 = jointFailureAB3Word 7 := by
    apply Fin.ext; omega
  funext p
  fin_cases p
  all_goals first
  | exact hp0
  | exact hp1
  | exact hp2
  | exact hp3
  | exact hp4
  | exact hp5
  | exact hp6
  | exact hp7

/-- Manuscript `K_P` contribution on content
`(1,1,1,2,1,1,1)`: exactly the displayed word `12435467`. -/
theorem strictMixedWindowLabelContentCount_jointFailureAB3_fourthDouble :
    strictMixedWindowLabelContentCount jointFailureAB3Marks 8 7
      jointFailureFourthDoubleContent = 1 := by
  have hset : (strictMixedWindowLabelWords jointFailureAB3Marks 8 7).filter
      (fun w => ∀ j, content w j = jointFailureFourthDoubleContent j) =
      {jointFailureAB3Word} := by
    ext w
    simp only [Finset.mem_filter, strictMixedWindowLabelWords,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hstrict, hcontent⟩
      exact jointFailureAB3_strictLabels_forced w hstrict
    · intro hw
      subst w
      exact ⟨jointFailureAB3Word_strict_labeling,
        jointFailureAB3_content_fourthDouble⟩
  unfold strictMixedWindowLabelContentCount
  rw [hset]
  simp

/-- The unique minimum forces the `K_P` coefficient on content
`(2,1,1,1,1,1,1)` to vanish. -/
theorem strictMixedWindowLabelContentCount_jointFailureAB3_firstDouble :
    strictMixedWindowLabelContentCount jointFailureAB3Marks 8 7
      jointFailureFirstDoubleContent = 0 := by
  have hempty : (strictMixedWindowLabelWords jointFailureAB3Marks 8 7).filter
      (fun w => ∀ j, content w j = jointFailureFirstDoubleContent j) = ∅ := by
    ext w
    simp only [Finset.mem_filter, strictMixedWindowLabelWords,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hstrict, hcontent⟩
      have hword : w = jointFailureAB3Word :=
        jointFailureAB3_strictLabels_forced w hstrict
      subst w
      have hactual : content jointFailureAB3Word 0 = 1 := by decide
      have hexpected : jointFailureFirstDoubleContent 0 = 2 := by decide
      have h0 := hcontent 0
      rw [hactual, hexpected] at h0
      exact absurd h0 (by decide)
    · intro hw
      simp at hw
  unfold strictMixedWindowLabelContentCount
  rw [hempty]
  simp

/-- A finite rank whose successive rank levels are actual one-step relation
edges generates every directed rank comparison by transitive closure. -/
private theorem transGen_of_succRank_edges
    {n : ℕ} {R : Fin n → Fin n → Prop} (ρ : Fin n → Fin n)
    (hinj : Function.Injective ρ)
    (hedge : ∀ p q : Fin n,
      (ρ q).val = (ρ p).val + 1 → R p q) :
    ∀ p q : Fin n, (ρ p).val < (ρ q).val →
      Relation.TransGen R p q := by
  classical
  have hsurj : Function.Surjective ρ :=
    Finite.surjective_of_injective hinj
  have key : ∀ V : ℕ, ∀ p q : Fin n,
      (ρ q).val ≤ V → (ρ p).val < (ρ q).val →
        Relation.TransGen R p q := by
    intro V
    induction V with
    | zero => intro p q hq hp; omega
    | succ V ih =>
      intro p q hq hp
      have hqpos : 0 < (ρ q).val := by omega
      have hprevVal : (ρ q).val - 1 < n := by omega
      rcases hsurj ⟨(ρ q).val - 1, hprevVal⟩ with ⟨x, hx⟩
      have hxval : (ρ x).val = (ρ q).val - 1 := by
        have h := congrArg Fin.val hx
        exact h
      have hxq : (ρ q).val = (ρ x).val + 1 := by
        omega
      have hstep : R x q := hedge x q hxq
      by_cases hpx : p = x
      · subst hpx
        exact Relation.TransGen.single hstep
      · have hpxlt : (ρ p).val < (ρ x).val := by
          have hpne : ρ p ≠ ρ x := fun h => hpx (hinj h)
          omega
        have hxle : (ρ x).val ≤ V := by
          omega
        exact Relation.TransGen.trans
          (ih p x hxle hpxlt) (Relation.TransGen.single hstep)
  intro p q hpq
  exact key (ρ q).val p q le_rfl hpq

/-- If successive rank levels are edges and the rank is injective, the
generated relation is literally total. -/
private theorem isChain_of_succRank_edges
    {n : ℕ} {R : Fin n → Fin n → Prop} (ρ : Fin n → Fin n)
    (hinj : Function.Injective ρ)
    (hedge : ∀ p q : Fin n,
      (ρ q).val = (ρ p).val + 1 → R p q) :
    ∀ p q : Fin n, p ≠ q →
      Relation.TransGen R p q ∨ Relation.TransGen R q p := by
  intro p q hpq
  rcases lt_trichotomy (ρ p).val (ρ q).val with hlt | heq | hgt
  · exact Or.inl (transGen_of_succRank_edges ρ hinj hedge p q hlt)
  · exact (hpq (hinj (Fin.ext heq))).elim
  · exact Or.inr (transGen_of_succRank_edges ρ hinj hedge q p hgt)

private theorem jointFailureAB1_chain :
    MixedWindowPosetIsChain (n := 6) jointFailureAB1Marks := by
  have h01 : MixedWindowChainLess jointFailureAB1Marks
      (0 : Fin 6) (1 : Fin 6) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
      0, 1, by norm_num, by norm_num, by decide⟩
  have h13 : MixedWindowChainLess jointFailureAB1Marks
      (1 : Fin 6) (3 : Fin 6) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h32 : MixedWindowChainLess jointFailureAB1Marks
      (3 : Fin 6) (2 : Fin 6) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
      3, 2, by norm_num, by norm_num, by decide⟩
  have h24 : MixedWindowChainLess jointFailureAB1Marks
      (2 : Fin 6) (4 : Fin 6) :=
    ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
      2, 4, by norm_num, by norm_num, by decide⟩
  have h45 : MixedWindowChainLess jointFailureAB1Marks
      (4 : Fin 6) (5 : Fin 6) :=
    ⟨(jointFailureB, 1), by simp [jointFailureAB1Marks],
      3, 4, by norm_num, by norm_num, by decide⟩
  refine isChain_of_succRank_edges jointFailureAB1Word ?_ ?_
  · decide
  · intro p q hpq
    fin_cases p <;> fin_cases q
    all_goals dsimp only at hpq ⊢
    all_goals first
    | exact ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
        0, 1, by decide, by decide, by decide⟩
    | exact ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
        1, 3, by decide, by decide, by decide⟩
    | exact ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
        3, 2, by decide, by decide, by decide⟩
    | exact ⟨(jointFailureA, 0), by simp [jointFailureAB1Marks],
        2, 4, by decide, by decide, by decide⟩
    | exact ⟨(jointFailureB, 1), by simp [jointFailureAB1Marks],
        3, 4, by decide, by decide, by decide⟩
    | exact absurd hpq (by decide)

private theorem jointFailureBA2_chain :
    MixedWindowPosetIsChain (n := 7) jointFailureBA2Marks := by
  have h02 : MixedWindowChainLess jointFailureBA2Marks
      (0 : Fin 7) (2 : Fin 7) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA2Marks],
      0, 2, by norm_num, by norm_num, by decide⟩
  have h21 : MixedWindowChainLess jointFailureBA2Marks
      (2 : Fin 7) (1 : Fin 7) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA2Marks],
      2, 1, by norm_num, by norm_num, by decide⟩
  have h13 : MixedWindowChainLess jointFailureBA2Marks
      (1 : Fin 7) (3 : Fin 7) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA2Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h35 : MixedWindowChainLess jointFailureBA2Marks
      (3 : Fin 7) (5 : Fin 7) :=
    ⟨(jointFailureA, 2), by simp [jointFailureBA2Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h54 : MixedWindowChainLess jointFailureBA2Marks
      (5 : Fin 7) (4 : Fin 7) :=
    ⟨(jointFailureA, 2), by simp [jointFailureBA2Marks],
      3, 2, by norm_num, by norm_num, by decide⟩
  have h46 : MixedWindowChainLess jointFailureBA2Marks
      (4 : Fin 7) (6 : Fin 7) :=
    ⟨(jointFailureA, 2), by simp [jointFailureBA2Marks],
      2, 4, by norm_num, by norm_num, by decide⟩
  refine isChain_of_succRank_edges jointFailureBA2Word ?_ ?_
  · decide
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> dsimp only at hpq ⊢ <;> first
    | exact h02
    | exact h21
    | exact h13
    | exact h35
    | exact h54
    | exact h46
    | exact absurd hpq (by decide)

private theorem jointFailureBA3_chain :
    MixedWindowPosetIsChain (n := 8) jointFailureBA3Marks := by
  have h02 : MixedWindowChainLess jointFailureBA3Marks
      (0 : Fin 8) (2 : Fin 8) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA3Marks],
      0, 2, by norm_num, by norm_num, by decide⟩
  have h21 : MixedWindowChainLess jointFailureBA3Marks
      (2 : Fin 8) (1 : Fin 8) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA3Marks],
      2, 1, by norm_num, by norm_num, by decide⟩
  have h13 : MixedWindowChainLess jointFailureBA3Marks
      (1 : Fin 8) (3 : Fin 8) :=
    ⟨(jointFailureB, 0), by simp [jointFailureBA3Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h34 : MixedWindowChainLess jointFailureBA3Marks
      (3 : Fin 8) (4 : Fin 8) :=
    ⟨(jointFailureA, 3), by simp [jointFailureBA3Marks],
      0, 1, by norm_num, by norm_num, by decide⟩
  have h46 : MixedWindowChainLess jointFailureBA3Marks
      (4 : Fin 8) (6 : Fin 8) :=
    ⟨(jointFailureA, 3), by simp [jointFailureBA3Marks],
      1, 3, by norm_num, by norm_num, by decide⟩
  have h65 : MixedWindowChainLess jointFailureBA3Marks
      (6 : Fin 8) (5 : Fin 8) :=
    ⟨(jointFailureA, 3), by simp [jointFailureBA3Marks],
      3, 2, by norm_num, by norm_num, by decide⟩
  have h57 : MixedWindowChainLess jointFailureBA3Marks
      (5 : Fin 8) (7 : Fin 8) :=
    ⟨(jointFailureA, 3), by simp [jointFailureBA3Marks],
      2, 4, by norm_num, by norm_num, by decide⟩
  refine isChain_of_succRank_edges jointFailureBA3Word ?_ ?_
  · decide
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> dsimp only at hpq ⊢ <;> first
    | exact h02
    | exact h21
    | exact h13
    | exact h34
    | exact h46
    | exact h65
    | exact h57
    | exact absurd hpq (by decide)

theorem strictMixedWindowLabelContentCount_jointFailureAB1_eq_elementary
    (k : Fin 6 → ℕ) :
    strictMixedWindowLabelContentCount jointFailureAB1Marks 6 6 k =
      elementaryContentCoefficient 6 k :=
  strictMixedWindowLabelContentCount_eq_elementary
    jointFailureAB1Marks
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp
      jointFailureAB1_mem_clusterMarkSets).2.2.2
    jointFailureAB1_chain k

/-- The same literal AB1 chain coefficient on the seven-letter alphabet used
by the manuscript's length-eight computation. -/
theorem strictMixedWindowLabelContentCount_jointFailureAB1_eq_elementary_fin7
    (k : Fin 7 → ℕ) :
    strictMixedWindowLabelContentCount jointFailureAB1Marks 6 7 k =
      elementaryContentCoefficient 6 k :=
  strictMixedWindowLabelContentCount_eq_elementary
    jointFailureAB1Marks
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp
      jointFailureAB1_mem_clusterMarkSets).2.2.2
    jointFailureAB1_chain k

theorem strictMixedWindowLabelContentCount_jointFailureBA2_eq_elementary
    (k : Fin 7 → ℕ) :
    strictMixedWindowLabelContentCount jointFailureBA2Marks 7 7 k =
      elementaryContentCoefficient 7 k :=
  strictMixedWindowLabelContentCount_eq_elementary
    jointFailureBA2Marks
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp
      jointFailureBA2_mem_clusterMarkSets).2.2.2
    jointFailureBA2_chain k

theorem strictMixedWindowLabelContentCount_jointFailureBA3_eq_elementary_fin7
    (k : Fin 7 → ℕ) :
    strictMixedWindowLabelContentCount jointFailureBA3Marks 8 7 k =
      elementaryContentCoefficient 8 k :=
  strictMixedWindowLabelContentCount_eq_elementary
    jointFailureBA3Marks
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp
      jointFailureBA3_mem_clusterMarkSets).2.2.2
    jointFailureBA3_chain k

theorem strictMixedWindowLabelContentCount_jointFailureBA3_eq_elementary
    (k : Fin 8 → ℕ) :
    strictMixedWindowLabelContentCount jointFailureBA3Marks 8 8 k =
      elementaryContentCoefficient 8 k :=
  strictMixedWindowLabelContentCount_eq_elementary
    jointFailureBA3Marks
    ((mem_mixedClusterMarkSets_iff _ _ _ _).mp
      jointFailureBA3_mem_clusterMarkSets).2.2.2
    jointFailureBA3_chain k

end

section

/-! ### The mixed moments 42 and 41 -/

private theorem jointFailure_occurrenceStarts_subset_singleton
    (w : Word 5 7) (σ : Pattern 5) :
    occurrenceStarts σ w ⊆ ({0} : Finset ℕ) := by
  classical
  intro i hi
  have hocc : OccurrenceAt σ w i := (mem_occurrenceStarts_iff σ w).mp hi
  have hav : i ∈ availableStarts 5 5 := mem_availableStarts_iff.mpr hocc.choose
  have h5 : availableStarts 5 5 = ({0} : Finset ℕ) := by decide
  rw [h5] at hav
  exact hav

private theorem jointFailure_occurrenceCount_le_one
    (w : Word 5 7) (σ : Pattern 5) :
    occurrenceCount σ w ≤ 1 := by
  unfold occurrenceCount
  exact le_trans (Finset.card_le_card
    (jointFailure_occurrenceStarts_subset_singleton w σ)) (by simp)

/-- At the pattern length itself the two distinct retained patterns cannot
both be selected: they would have to occur at the only physical start. -/
theorem jointFailure_markedCoefficient_five_zero
    (k : Fin 7 → ℕ) :
    jointMarkedCoefficient jointFailureFamily 5 7 k
      jointFailureMarkDegree = 0 := by
  classical
  unfold jointMarkedCoefficient
  apply Finset.sum_eq_zero
  intro w _
  have hA := jointFailure_occurrenceCount_le_one w pattern12435
  have hB := jointFailure_occurrenceCount_le_one w pattern13245
  by_cases hA0 : occurrenceCount pattern12435 w = 0
  · have hzeroA :
      Nat.choose (occurrenceCount jointFailureA.1 w)
        (jointFailureMarkDegree jointFailureA) = 0 := by
      change Nat.choose (occurrenceCount pattern12435 w) 1 = 0
      rw [hA0]
      rfl
    exact Finset.prod_eq_zero (Finset.mem_univ jointFailureA) hzeroA
  · by_cases hB0 : occurrenceCount pattern13245 w = 0
    · have hzeroB :
        Nat.choose (occurrenceCount jointFailureB.1 w)
          (jointFailureMarkDegree jointFailureB) = 0 := by
        change Nat.choose (occurrenceCount pattern13245 w) 1 = 0
        rw [hB0]
        rfl
      exact Finset.prod_eq_zero (Finset.mem_univ jointFailureB) hzeroB
    · exfalso
      have hA1 : occurrenceCount pattern12435 w = 1 := by omega
      have hB1 : occurrenceCount pattern13245 w = 1 := by omega
      have hAstart : (0 : ℕ) ∈ occurrenceStarts pattern12435 w := by
        unfold occurrenceCount at hA1
        have hcard := Finset.card_eq_one.mp hA1
        rcases hcard with ⟨i, hi⟩
        have himem : i ∈ occurrenceStarts pattern12435 w := by
          rw [hi]
          exact Finset.mem_singleton.mpr rfl
        have h0 : i = 0 := by
          simpa using (jointFailure_occurrenceStarts_subset_singleton w _ himem)
        rw [h0] at himem
        exact himem
      have hBstart : (0 : ℕ) ∈ occurrenceStarts pattern13245 w := by
        unfold occurrenceCount at hB1
        have hcard := Finset.card_eq_one.mp hB1
        rcases hcard with ⟨i, hi⟩
        have himem : i ∈ occurrenceStarts pattern13245 w := by
          rw [hi]
          exact Finset.mem_singleton.mpr rfl
        have h0 : i = 0 := by
          simpa using (jointFailure_occurrenceStarts_subset_singleton w _ himem)
        rw [h0] at himem
        exact himem
      have hoccA : OccurrenceAt pattern12435 w 0 :=
        (mem_occurrenceStarts_iff _ _).mp hAstart
      have hoccB : OccurrenceAt pattern13245 w 0 :=
        (mem_occurrenceStarts_iff _ _).mp hBstart
      exact pattern12435_ne_pattern13245
        (occurrenceAt_pattern_unique hoccA hoccB)

/-- There is no complete two-pattern mixed cluster at the pattern length:
the only possible start would have to carry both distinct patterns. -/
theorem jointFailure_mixedClusterMarkSets_five :
    mixedClusterMarkSets jointFailureFamily 5 jointFailureMarkDegree = ∅ := by
  ext M
  constructor
  · intro hM
    have hdata := (mem_mixedClusterMarkSets_iff _ _ _ _).mp hM
    rcases mixedMarkSet_eq_jointFailure_pair M hdata.2.2.1 with ⟨i, j, hpair⟩
    have hsubset := hdata.1
    rw [hpair] at hsubset
    have hAsub : (jointFailureA, i) ∈ mixedAvailableMarks jointFailureFamily 5 := by
      exact hsubset (by simp [jointFailureA])
    have hBsub : (jointFailureB, j) ∈ mixedAvailableMarks jointFailureFamily 5 := by
      exact hsubset (by simp [jointFailureB])
    have hi : i = 0 := by
      have hb := mixedAvailableMark_bound jointFailureFamily 5 hAsub
      omega
    have hj : j = 0 := by
      have hb := mixedAvailableMark_bound jointFailureFamily 5 hBsub
      omega
    have hAmem : (jointFailureA, 0) ∈ M := by
      rw [hpair, hi]
      simp [jointFailureA]
    have hBmem : (jointFailureB, 0) ∈ M := by
      rw [hpair, hj]
      simp [jointFailureB]
    have hbound : ∀ z ∈ M, z.2 + 5 ≤ 5 := by
      intro z hz
      exact mixedAvailableMark_bound jointFailureFamily 5 (hdata.1 hz)
    have hsame :
        jointFailureA = jointFailureB :=
      acyclic_mixed_same_start_pattern_eq M hbound hdata.2.2.2
        hAmem hBmem rfl
    exact (pattern12435_ne_pattern13245
      (congrArg Subtype.val hsame)).elim
  · intro hM
    exact absurd hM (by simp)

theorem jointFailure_mixedClusterCoefficient_five_zero
    (k : Fin 7 → ℕ) :
    mixedClusterCoefficient jointFailureFamily 5 7 k
      jointFailureMarkDegree = 0 := by
  unfold mixedClusterCoefficient
  rw [jointFailure_mixedClusterMarkSets_five]
  simp

/-- A positive mark cannot be realized below the pattern length. -/
theorem jointFailure_markedCoefficient_below_pattern_length_zero
    {n : ℕ} (hn : n < 5) (k : Fin 7 → ℕ)
    (r : PatternMember jointFailureFamily → ℕ)
    (hr : ∃ τ, r τ ≠ 0) :
    jointMarkedCoefficient jointFailureFamily n 7 k r = 0 := by
  classical
  unfold jointMarkedCoefficient
  apply Finset.sum_eq_zero
  intro w _
  rcases hr with ⟨τ, hτ⟩
  have hocc : occurrenceCount τ.1 w = 0 := by
    unfold occurrenceCount
    rw [occurrenceStarts_eq_empty_of_short τ.1 w (by omega)]
    rfl
  have hzero : Nat.choose (occurrenceCount τ.1 w) (r τ) = 0 := by
    rw [hocc]
    cases hrτ : r τ with
    | zero => exact absurd hrτ hτ
    | succ a => simp
  exact Finset.prod_eq_zero (Finset.mem_univ τ) hzero

/-- A mixed cluster of two length-five windows has length at least six. -/
theorem jointFailure_mixedClusterCoefficient_lt_five_zero
    {N : ℕ} (hN : N < 5) (k : Fin 7 → ℕ)
    (r : PatternMember jointFailureFamily → ℕ) :
    mixedClusterCoefficient jointFailureFamily N 7 k
      r = 0 := by
  classical
  unfold mixedClusterCoefficient
  apply Finset.sum_eq_zero
  intro M hM
  have hdata := (mem_mixedClusterMarkSets_iff _ _ _ _).mp hM
  have hge := hdata.2.1.1
  exact absurd hge (by omega)

/-- At target length six there is no strict-lower complete mixed head. -/
theorem jointFailure_lowerMixedClusterConvolution_six_zero
    (k : Fin 7 → ℕ) :
    lowerMixedClusterConvolutionCoefficient jointFailureFamily 6 k
      jointFailureMarkDegree = 0 := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  apply Finset.sum_eq_zero
  intro stats _
  rcases stats with ⟨⟨N, hN⟩, hcont, hdeg⟩
  change mixedClusterCoefficient jointFailureFamily N 7
      hcont.toContent hdeg.toMultidegree *
    jointMarkedCoefficient jointFailureFamily (6 - N) 7
      (BoundedContent.residual k hcont)
      (BoundedMixedMultidegree.residual jointFailureMarkDegree hdeg) = 0
  by_cases hfive : N = 5
  · subst hfive
    by_cases hfull : hdeg.toMultidegree = jointFailureMarkDegree
    · rw [hfull]
      rw [jointFailure_mixedClusterCoefficient_five_zero]
      simp
    · have hres : ∃ τ,
          BoundedMixedMultidegree.residual jointFailureMarkDegree hdeg τ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hfull
        funext τ
        have hres0 := hcon τ
        simp only [BoundedMixedMultidegree.residual,
          BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree] at hres0
        have hbound := (hdeg τ).isLt
        unfold jointFailureMarkDegree at hbound
        have hone : (hdeg τ).val = 1 := by omega
        simp [BoundedMixedMultidegree.toMultidegree,
          jointFailureMarkDegree, hone]
      have hshort : 1 < 5 := by norm_num
      rw [jointFailure_markedCoefficient_below_pattern_length_zero
        hshort _ _ hres]
      simp
  · have hlt : N < 5 := by omega
    rw [jointFailure_mixedClusterCoefficient_lt_five_zero hlt
      hcont.toContent hdeg.toMultidegree]
    simp

/-- At length six, the exact full mixed-cluster coefficient is the AB1
strict-labeling coefficient. -/
theorem jointFailure_mixedClusterCoefficient_six_eq_elementary
    (k : Fin 7 → ℕ) :
    mixedClusterCoefficient jointFailureFamily 6 7 k
      jointFailureMarkDegree =
      elementaryContentCoefficient 6 k := by
  unfold mixedClusterCoefficient
  rw [mixedClusterMarkSets_jointFailure_six]
  simp
  exact strictMixedWindowLabelContentCount_jointFailureAB1_eq_elementary_fin7 k

/-- At length seven, it is the BA2 strict-labeling coefficient. -/
theorem jointFailure_mixedClusterCoefficient_seven_eq_elementary
    (k : Fin 7 → ℕ) :
    mixedClusterCoefficient jointFailureFamily 7 7 k
      jointFailureMarkDegree =
      elementaryContentCoefficient 7 k := by
  unfold mixedClusterCoefficient
  rw [mixedClusterMarkSets_jointFailure_seven]
  simp
  exact strictMixedWindowLabelContentCount_jointFailureBA2_eq_elementary k

/-- At length eight, the chain BA3 summand is squarefree and the nonchain
AB3 summand retains the manuscript's literal `K_P`. -/
theorem jointFailure_mixedClusterCoefficient_eight_eq_AB3_plus_elementary
    (k : Fin 7 → ℕ) :
    mixedClusterCoefficient jointFailureFamily 8 7 k
      jointFailureMarkDegree =
      strictMixedWindowLabelContentCount jointFailureAB3Marks 8 7 k +
      elementaryContentCoefficient 8 k := by
  unfold mixedClusterCoefficient
  rw [mixedClusterMarkSets_jointFailure_eight]
  have hne : jointFailureAB3Marks ≠ jointFailureBA3Marks := by
    intro h
    have hmem : (jointFailureA, 0) ∈ jointFailureBA3Marks := by
      rw [← h]
      simp [jointFailureAB3Marks]
    simp only [jointFailureBA3Marks, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with hmem | hmem
    · exact pattern12435_ne_pattern13245 (congrArg Subtype.val hmem.1)
    · exact absurd hmem (by decide)
  have hnot : jointFailureAB3Marks ∉
      ({jointFailureBA3Marks} :
        Finset (Finset (MixedMark jointFailureFamily))) := by
    intro h
    exact hne (Finset.mem_singleton.mp h)
  rw [Finset.sum_insert hnot, Finset.sum_singleton]
  rw [strictMixedWindowLabelContentCount_jointFailureBA3_eq_elementary_fin7 k]

/-- The length-six joint moment is exactly the squarefree AB1 coefficient;
/ both shorter first factors are impossible at the complete `(1,1)` marks. -/
theorem jointFailure_markedCoefficient_six_eq_elementary
    (k : Fin 7 → ℕ) :
    jointMarkedCoefficient jointFailureFamily 6 7 k
      jointFailureMarkDegree =
      elementaryContentCoefficient 6 k := by
  have hE : jointE1ConvolutionCoefficient jointFailureFamily 6 k
      jointFailureMarkDegree = 0 := by
    unfold jointE1ConvolutionCoefficient
    apply Finset.sum_eq_zero
    intro a _
    by_cases hpos : 0 < k a
    · simp only [ite_eq_left hpos]
      exact jointFailure_markedCoefficient_five_zero
        (removeSingletonContent k a)
    · simp [hpos]
  rw [jointMarkedCoefficient_mixedGF_degreewise jointFailureFamily
      (by norm_num) k jointFailureMarkDegree]
  rw [hE, jointFailure_lowerMixedClusterConvolution_six_zero k,
    jointFailure_mixedClusterCoefficient_six_eq_elementary k]
  simp

/-- A one-letter residual factor with no selected marks contributes one
exactly on its literal singleton content. -/
private theorem jointFailure_markedCoefficient_singletonContent_zero_marks
    {m d : ℕ} (B : Finset (Pattern m)) (a : Fin d) :
    jointMarkedCoefficient B 1 d (singletonContent a) (fun _ => 0) = 1 := by
  classical
  have hword : wordsWithContent 1 d (singletonContent a)
      = {(fun _ => a : Word 1 d)} := by
    ext w
    constructor
    · intro hw
      have hcontent := (Finset.mem_filter.mp hw).2
      have ha : w ⟨0, by omega⟩ = a := by
        by_contra hne
        have hzero : content w a = 0 := by
          unfold content
          apply Finset.card_eq_zero.mpr
          ext p
          constructor
          · intro hp
            have hp0 : p = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim p _
            subst hp0
            exact (hne (Finset.mem_filter.mp hp).2).elim
          · intro hp
            cases hp
        have hgoal := hcontent a
        rw [hzero] at hgoal
        simp [singletonContent] at hgoal
      apply Finset.mem_singleton.mpr
      funext p
      fin_cases p
      exact ha
    · intro hw
      have hw' : w = fun _ => a := Finset.mem_singleton.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      subst w
      intro j
      by_cases hja : j = a
      · subst j
        simp [content, singletonContent]
      · unfold content singletonContent
        simp [hja, Ne.symm hja]
  unfold jointMarkedCoefficient
  rw [hword]
  simp

/-- A zero-marked one-letter tail can only be nonzero on a literal singleton
content.  This is the residual-factor zero producer used below. -/
private theorem content_word_one_eq_singleton {d : ℕ} (w : Word 1 d) :
    content w = singletonContent (w ⟨0, by omega⟩) := by
  funext j
  by_cases hja : j = w ⟨0, by omega⟩
  · subst j
    have hall : ∀ p : Fin 1, w p = w ⟨0, by omega⟩ := by
      intro p
      fin_cases p
      rfl
    simp [content, singletonContent, hall]
  · unfold content singletonContent
    rw [ite_eq_right hja]
    apply Finset.card_eq_zero.mpr
    ext p
    constructor
    · intro hp
      have hp0 : p = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim p _
      subst hp0
      exact absurd (Finset.mem_filter.mp hp).2.symm hja
    · intro hp
      cases hp

private theorem jointFailure_markedCoefficient_one_zero_marks_eq_zero
    {m d : ℕ} (B : Finset (Pattern m)) (k : Fin d → ℕ)
    (hk : ∀ a : Fin d, k ≠ singletonContent a) :
    jointMarkedCoefficient B 1 d k (fun _ => 0) = 0 := by
  classical
  unfold jointMarkedCoefficient
  apply Finset.sum_eq_zero
  intro w hw
  exfalso
  have hcontent : ∀ j, content w j = k j :=
    (Finset.mem_filter.mp hw).2
  refine hk (w ⟨0, by omega⟩) ?_
  have hsingle : singletonContent (w ⟨0, by omega⟩) = k := by
    funext j
    rw [← hcontent j, content_word_one_eq_singleton w]
  exact hsingle.symm

/-- An elementary content is squarefree, so one doubled coordinate already
rules out every elementary coefficient. -/
private theorem elementaryContentCoefficient_eq_zero_of_double
    {d n : ℕ} {k : Fin d → ℕ} (a : Fin d) (hk : k a = 2) :
    elementaryContentCoefficient n k = 0 := by
  unfold elementaryContentCoefficient
  rw [ite_eq_right]
  rintro ⟨A, -, hfun⟩
  have hval := congrFun hfun a
  rw [hk] at hval
  split at hval <;> omega

/-- The six-letter elementary fibers under the all-one seven-letter content
are exactly the seven contents obtained by omitting one coordinate. -/
private theorem jointFailure_elementary_six_eq_one_iff_missing
    (h : BoundedContent (allOneContent 7)) :
    elementaryContentCoefficient 6 h.toContent = 1 ↔
      ∃ a : Fin 7, h.toContent =
        fun j => if j = a then 0 else 1 := by
  constructor
  · intro hone
    unfold elementaryContentCoefficient at hone
    by_cases hex : ∃ A : Finset (Fin 7), A.card = 6 ∧
        h.toContent = fun j => if j ∈ A then 1 else 0
    · rcases hex with ⟨A, hcard, hfun⟩
      have hsub : A ⊆ (Finset.univ : Finset (Fin 7)) :=
        fun j hj => Finset.mem_univ j
      have hcomp : (Finset.univ \ A).card = 1 := by
        rw [Finset.card_sdiff]
        simp [Finset.inter_eq_left.mpr hsub, hcard]
      rcases Finset.card_eq_one.mp hcomp with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      funext j
      by_cases hja : j = a
      · subst j
        have hjnot : a ∉ A := by
          have hamem : a ∈ Finset.univ \ A := by
            rw [ha]
            simp
          exact (Finset.mem_sdiff.mp hamem).2
        simpa [hjnot] using congrFun hfun a
      · have hjA : j ∈ A := by
          by_contra hj
          have hjcomp : j ∈ Finset.univ \ A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          rw [ha] at hjcomp
          simp at hjcomp
          exact hja hjcomp
        simpa [hjA, hja] using congrFun hfun j
    · rw [ite_eq_right hex] at hone
      simp at hone
  · rintro ⟨a, ha⟩
    rw [ha]
    unfold elementaryContentCoefficient
    refine ite_eq_left ⟨Finset.univ.erase a, by simp, ?_⟩
    funext j
    by_cases hja : j = a
    · subst j
      simp [Finset.mem_erase]
    · have hjA : j ∈ Finset.univ.erase a := by
        exact Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩
      simp [hjA, hja]

private def jointFailureMissingBoundedContent
    (a : Fin 7) : BoundedContent (allOneContent 7) :=
  fun j => if j = a then (0 : Fin 2) else 1

private def jointFailureLower7Statistic
    (a : Fin 7) :
    LowerMixedClusterStatistics (n := 7) jointFailureFamily
      (allOneContent 7) jointFailureMarkDegree :=
  (⟨6, by omega⟩, jointFailureMissingBoundedContent a,
    fun _ => (1 : Fin 2))

private theorem jointFailureLower7Statistic_injective :
    Function.Injective jointFailureLower7Statistic := by
  intro a b hab
  have hc : jointFailureMissingBoundedContent a =
      jointFailureMissingBoundedContent b :=
    congrArg Prod.fst (congrArg Prod.snd hab)
  have hval := congrFun (congrArg BoundedContent.toContent hc) a
  by_contra hne
  simp [jointFailureMissingBoundedContent, BoundedContent.toContent, hne] at hval
  simp [allOneContent] at hval

set_option maxRecDepth 10000 in
/-- The strict-lower part at the all-one seven-letter content is the
manuscript's seven AB1-head plus singleton-residual decompositions. -/
theorem jointFailure_lowerMixedClusterConvolution_seven_allOne :
    lowerMixedClusterConvolutionCoefficient jointFailureFamily 7
      (allOneContent 7) jointFailureMarkDegree = 7 := by
  classical
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  set S : Finset (LowerMixedClusterStatistics (n := 7)
      jointFailureFamily (allOneContent 7) jointFailureMarkDegree) :=
    Finset.univ.image jointFailureLower7Statistic with hSdef
  have hzero : ∀ stats ∈ Finset.univ,
      stats ∉ S →
      mixedClusterCoefficient jointFailureFamily stats.1.val 7
          stats.2.1.toContent stats.2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
          (BoundedContent.residual (allOneContent 7) stats.2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            stats.2.2) = 0 := by
    rintro ⟨⟨N, hN⟩, h, s⟩ _ hnot
    change mixedClusterCoefficient jointFailureFamily N 7
        h.toContent s.toMultidegree *
      jointMarkedCoefficient jointFailureFamily (7 - N) 7
        (BoundedContent.residual (allOneContent 7) h)
        (BoundedMixedMultidegree.residual jointFailureMarkDegree s) = 0
    by_cases hsix : N = 6
    · have hN6 : N = 6 := hsix
      rw [hN6]
      by_cases hfull : s.toMultidegree = jointFailureMarkDegree
      · by_cases hmiss : ∃ a, h.toContent =
            fun j => if j = a then 0 else 1
        · rcases hmiss with ⟨a, ha⟩
          exfalso
          apply hnot
          rw [hSdef]
          refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
          have hh : h = jointFailureMissingBoundedContent a := by
            funext j
            apply Fin.ext
            by_cases hja : j = a
            · subst j
              have hj := congrFun ha a
              simpa [BoundedContent.toContent,
                jointFailureMissingBoundedContent] using hj
            · have hj := congrFun ha j
              simpa [BoundedContent.toContent,
                jointFailureMissingBoundedContent, hja] using! hj
          have hs : s = fun _ => (1 : Fin 2) := by
            funext τ
            apply Fin.ext
            simpa [BoundedMixedMultidegree.toMultidegree,
              jointFailureMarkDegree] using congrFun hfull τ
          have hstat : ((⟨N, hN⟩, h, s) :
              LowerMixedClusterStatistics (n := 7) jointFailureFamily
                (allOneContent 7) jointFailureMarkDegree) =
              jointFailureLower7Statistic a := by
            refine Prod.ext (Fin.ext hsix) ?_
            exact Prod.ext hh hs
          exact hstat.symm
        · rw [hfull,
            jointFailure_mixedClusterCoefficient_six_eq_elementary]
          by_cases hexA : ∃ A : Finset (Fin 7), A.card = 6 ∧
              h.toContent = fun j => if j ∈ A then 1 else 0
          · exfalso
            have hone : elementaryContentCoefficient 6 h.toContent = 1 := by
              unfold elementaryContentCoefficient
              exact ite_eq_left hexA
            exact hmiss
              ((jointFailure_elementary_six_eq_one_iff_missing h).mp hone)
          · unfold elementaryContentCoefficient
            rw [ite_eq_right hexA]
            simp
      · have hres : ∃ τ,
            BoundedMixedMultidegree.residual
              jointFailureMarkDegree s τ ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hfull
          funext τ
          have hzero := hcon τ
          simp only [BoundedMixedMultidegree.residual,
            BoundedMixedMultidegree.toMultidegree,
            jointFailureMarkDegree] at hzero
          have hbound := (s τ).isLt
          unfold jointFailureMarkDegree at hbound
          have hone : (s τ).val = 1 := by omega
          simp [BoundedMixedMultidegree.toMultidegree,
            jointFailureMarkDegree, hone]
        rw [jointFailure_markedCoefficient_below_pattern_length_zero
          (by norm_num : 1 < 5) _ _ hres]
        simp
    · have hsplit : N < 5 ∨ N = 5 := by omega
      rcases hsplit with hlt | hfive
      · rw [jointFailure_mixedClusterCoefficient_lt_five_zero hlt
          h.toContent s.toMultidegree]
        simp
      · have hN5 : N = 5 := hfive
        by_cases hfull : s.toMultidegree = jointFailureMarkDegree
        · rw [hN5, hfull,
            jointFailure_mixedClusterCoefficient_five_zero h.toContent]
          simp
        · have hres : ∃ τ,
              BoundedMixedMultidegree.residual
                jointFailureMarkDegree s τ ≠ 0 := by
            by_contra hcon
            push Not at hcon
            apply hfull
            funext τ
            have hzero := hcon τ
            simp only [BoundedMixedMultidegree.residual,
              BoundedMixedMultidegree.toMultidegree,
              jointFailureMarkDegree] at hzero
            have hbound := (s τ).isLt
            unfold jointFailureMarkDegree at hbound
            have hone : (s τ).val = 1 := by omega
            simp [BoundedMixedMultidegree.toMultidegree,
              jointFailureMarkDegree, hone]
          have hshort : 2 < 5 := by omega
          rw [hN5,
            jointFailure_markedCoefficient_below_pattern_length_zero
              hshort _ _ hres]
          simp
  have hone : ∀ stats ∈ S,
      mixedClusterCoefficient jointFailureFamily stats.1.val 7
          stats.2.1.toContent stats.2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
          (BoundedContent.residual (allOneContent 7) stats.2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            stats.2.2) = 1 := by
    intro stats hstats
    rw [hSdef] at hstats
    rcases Finset.mem_image.mp hstats with ⟨a, _, rfl⟩
    have hmiss :
        (jointFailureLower7Statistic a).2.1.toContent =
          fun j => if j = a then 0 else 1 := by
      funext j
      simp only [jointFailureLower7Statistic,
        jointFailureMissingBoundedContent, BoundedContent.toContent]
      by_cases hja : j = a
      · subst j
        simp
      · simp [allOneContent, hja]
    have hfull :
        (jointFailureLower7Statistic a).2.2.toMultidegree =
          jointFailureMarkDegree := by
      funext τ
      simp [jointFailureLower7Statistic,
        BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree]
    have hE :
        elementaryContentCoefficient 6
          (jointFailureLower7Statistic a).2.1.toContent = 1 :=
      (jointFailure_elementary_six_eq_one_iff_missing _).mpr
        ⟨a, hmiss⟩
    have hcontent :
        BoundedContent.residual (allOneContent 7)
      (jointFailureLower7Statistic a).2.1 = singletonContent a := by
      funext j
      have hj : (jointFailureLower7Statistic a).2.1.toContent j =
          (fun j => if j = a then 0 else 1) j := congrFun hmiss j
      simp only [BoundedContent.residual, allOneContent, singletonContent]
      rw [hj]
      by_cases hja : j = a
      · subst j
        simp
      · simp [hja]
    have hmarks :
        BoundedMixedMultidegree.residual jointFailureMarkDegree
      (jointFailureLower7Statistic a).2.2 = fun _ => 0 := by
      funext τ
      have hτ : (jointFailureLower7Statistic a).2.2.toMultidegree τ =
          jointFailureMarkDegree τ := congrFun hfull τ
      simp only [BoundedMixedMultidegree.residual, jointFailureMarkDegree]
      rw [hτ]
      simp [jointFailureMarkDegree]
    have hlen : (jointFailureLower7Statistic a).1.val = 6 := rfl
    rw [hlen, hfull]
    rw [jointFailure_mixedClusterCoefficient_six_eq_elementary, hE,
      hcontent, hmarks,
      jointFailure_markedCoefficient_singletonContent_zero_marks]
  calc
    (∑ stats : LowerMixedClusterStatistics (n := 7)
        jointFailureFamily (allOneContent 7) jointFailureMarkDegree,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
            (BoundedContent.residual (allOneContent 7) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2)) =
      ∑ stats ∈ S,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
            (BoundedContent.residual (allOneContent 7) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2) :=
      (Finset.sum_subset (Finset.subset_univ S)
        (fun stats _ hnot => hzero stats (Finset.mem_univ stats) hnot)).symm
    _ = 1 * S.card := by
      rw [Finset.sum_congr rfl
          (fun stats hstats => hone stats hstats), Finset.sum_const]
      simp
    _ = 7 := by
      rw [hSdef, Finset.card_image_of_injective _
        jointFailureLower7Statistic_injective]
      simp

/-- The literal seven-letter content obtained from a one-double content by
leaving one singleton coordinate unused. -/
private def jointFailureOneDoubleUnusedContent (a b : Fin 7) : Fin 7 → ℕ :=
  removeSingletonContent (singleRepeatContent a) b

private theorem jointFailureOneDoubleUnusedContent_eq
    {a b : Fin 7} (hba : b ≠ a) (j : Fin 7) :
    jointFailureOneDoubleUnusedContent a b j =
      if j = a then 2 else if j = b then 0 else 1 := by
  by_cases hja : j = a
  · subst j
    simp [jointFailureOneDoubleUnusedContent, removeSingletonContent,
      singleRepeatContent, Ne.symm hba]
  · by_cases hjb : j = b
    · subst j
      simp [jointFailureOneDoubleUnusedContent, removeSingletonContent,
        singleRepeatContent, hja]
    · simp [jointFailureOneDoubleUnusedContent, removeSingletonContent,
        singleRepeatContent, hja, hjb]

private theorem jointFailure_elementary_six_missing_eq_one
    (b : Fin 7) :
    elementaryContentCoefficient 6
      (fun j => if j = b then 0 else 1) = 1 := by
  unfold elementaryContentCoefficient
  refine ite_eq_left ⟨Finset.univ.erase b, by simp, ?_⟩
  funext j
  by_cases hjb : j = b
  · subst j; simp
  · simp [Finset.mem_erase, hjb]

private theorem jointFailure_elementary_seven_oneDoubleUnused_eq_zero
    {a b : Fin 7} (hba : b ≠ a) :
    elementaryContentCoefficient 7
      (jointFailureOneDoubleUnusedContent a b) = 0 := by
  unfold elementaryContentCoefficient
  rw [ite_eq_right]
  rintro ⟨A, hcard, hfun⟩
  have ha : jointFailureOneDoubleUnusedContent a b a = 2 := by
    simp [jointFailureOneDoubleUnusedContent_eq, hba]
  have hval := congrFun hfun a
  rw [ha] at hval
  split at hval <;> omega

private theorem jointFailure_elementary_six_oneDoubleUnused_eq_zero
    {a b : Fin 7} (hba : b ≠ a) :
    elementaryContentCoefficient 6
      (jointFailureOneDoubleUnusedContent a b) = 0 := by
  unfold elementaryContentCoefficient
  rw [ite_eq_right]
  rintro ⟨A, hcard, hfun⟩
  have ha : jointFailureOneDoubleUnusedContent a b a = 2 := by
    simp [jointFailureOneDoubleUnusedContent_eq, hba]
  have hval := congrFun hfun a
  rw [ha] at hval
  split at hval <;> omega

private def jointFailureOneDoubleMissingBoundedContent
    (a b : Fin 7) :
    BoundedContent (jointFailureOneDoubleUnusedContent a b) :=
  fun j => if j = b then 0 else 1

private def jointFailureOneDoubleLower7Statistic
    (a b : Fin 7) :
    LowerMixedClusterStatistics (n := 7) jointFailureFamily
      (jointFailureOneDoubleUnusedContent a b) jointFailureMarkDegree :=
  (⟨6, by omega⟩, jointFailureOneDoubleMissingBoundedContent a b,
    fun _ => (1 : Fin 2))

private theorem jointFailureOneDouble_residual_singleton_a_content
    {a b : Fin 7} (hba : b ≠ a)
    (h : BoundedContent (jointFailureOneDoubleUnusedContent a b))
    (hres : BoundedContent.residual
      (jointFailureOneDoubleUnusedContent a b) h = singletonContent a) :
    h.toContent = fun j => if j = b then 0 else 1 := by
  funext j
  have hle : h.toContent j ≤
      jointFailureOneDoubleUnusedContent a b j := by
    have hlt := (h j).isLt
    simpa [BoundedContent.toContent] using Nat.lt_succ_iff.mp hlt
  have hr := congrFun hres j
  simp only [BoundedContent.residual, singletonContent] at hr
  by_cases hjb : j = b
  · subst j
    have hk : jointFailureOneDoubleUnusedContent a b b = 0 := by
      simp [jointFailureOneDoubleUnusedContent_eq, hba]
    rw [hk] at hle hr
    norm_num [hk, hba] at hr hle ⊢
    omega
  · by_cases hja : j = a
    · subst j
      have hk : jointFailureOneDoubleUnusedContent a b a = 2 := by
        simp [jointFailureOneDoubleUnusedContent_eq, hba]
      rw [hk] at hr
      norm_num [hk, Ne.symm hba] at hr hle ⊢
      omega
    · have hk : jointFailureOneDoubleUnusedContent a b j = 1 := by
        simp [jointFailureOneDoubleUnusedContent_eq, hba, hja, hjb]
      rw [hk] at hr
      norm_num [hk, hja, hjb] at hr hle ⊢
      omega

private theorem jointFailure_residual_multidegree_nonzero
    (s : BoundedMixedMultidegree jointFailureMarkDegree)
    (hfull : ¬s.toMultidegree = jointFailureMarkDegree) :
    ∃ τ, BoundedMixedMultidegree.residual jointFailureMarkDegree s τ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hfull
  funext τ
  have hzero := hcon τ
  simp only [BoundedMixedMultidegree.residual,
    BoundedMixedMultidegree.toMultidegree,
    jointFailureMarkDegree] at hzero
  have hbound := (s τ).isLt
  unfold jointFailureMarkDegree at hbound
  have hone : (s τ).val = 1 := by omega
  simp [BoundedMixedMultidegree.toMultidegree,
    jointFailureMarkDegree, hone]

private theorem jointFailure_fullDegree_residual_zero
    (s : BoundedMixedMultidegree jointFailureMarkDegree)
    (hfull : s.toMultidegree = jointFailureMarkDegree) :
    BoundedMixedMultidegree.residual jointFailureMarkDegree s =
      fun _ => (0 : ℕ) := by
  funext τ
  have hs := congrFun hfull τ
  unfold BoundedMixedMultidegree.residual BoundedMixedMultidegree.toMultidegree
    jointFailureMarkDegree at hs ⊢
  omega

set_option maxRecDepth 10000 in
/-- On a one-double seven-letter content with one unused coordinate, the
strict-lower part is the unique AB1 head omitting that unused coordinate. -/
theorem jointFailure_lowerMixedClusterConvolution_seven_oneDoubleUnused
    {a b : Fin 7} (hba : b ≠ a) :
    lowerMixedClusterConvolutionCoefficient jointFailureFamily 7
      (jointFailureOneDoubleUnusedContent a b) jointFailureMarkDegree = 1 := by
  classical
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  set S : Finset (LowerMixedClusterStatistics (n := 7)
      jointFailureFamily (jointFailureOneDoubleUnusedContent a b)
      jointFailureMarkDegree) :=
    {jointFailureOneDoubleLower7Statistic a b} with hSdef
  have hzero : ∀ stats ∈ Finset.univ,
      stats ∉ S →
      mixedClusterCoefficient jointFailureFamily stats.1.val 7
          stats.2.1.toContent stats.2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
          (BoundedContent.residual
            (jointFailureOneDoubleUnusedContent a b) stats.2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            stats.2.2) = 0 := by
    rintro ⟨⟨N, hN⟩, h, s⟩ _ hnot
    change mixedClusterCoefficient jointFailureFamily N 7
        h.toContent s.toMultidegree *
      jointMarkedCoefficient jointFailureFamily (7 - N) 7
        (BoundedContent.residual
          (jointFailureOneDoubleUnusedContent a b) h)
        (BoundedMixedMultidegree.residual jointFailureMarkDegree s) = 0
    by_cases hsix : N = 6
    · rw [hsix]
      by_cases hfull : s.toMultidegree = jointFailureMarkDegree
      · have hresmarks :
            BoundedMixedMultidegree.residual jointFailureMarkDegree s =
              fun _ => (0 : ℕ) :=
          jointFailure_fullDegree_residual_zero s hfull
        rw [hresmarks]
        have htail : BoundedContent.residual
            (jointFailureOneDoubleUnusedContent a b) h ≠
              singletonContent a := by
          intro hres
          apply hnot
          rw [hSdef]
          refine Finset.mem_singleton.mpr ?_
          have hh : h =
              jointFailureOneDoubleMissingBoundedContent a b := by
            have hraw :=
              jointFailureOneDouble_residual_singleton_a_content hba h hres
            funext j
            apply Fin.ext
            have hj := congrFun hraw j
            have hm : (jointFailureOneDoubleMissingBoundedContent a b j).val =
                if j = b then 0 else 1 := by
              by_cases hjb : j = b
              · subst j
                simp [jointFailureOneDoubleMissingBoundedContent]
              · have hpos : 0 < jointFailureOneDoubleUnusedContent a b j := by
                  rw [jointFailureOneDoubleUnusedContent_eq hba]
                  split <;> norm_num
                simp [jointFailureOneDoubleMissingBoundedContent, hjb, hpos]
            rw [hm]
            have hj' : (h j).val = if j = b then 0 else 1 := by
              simpa [BoundedContent.toContent] using hj
            exact hj'
          have hs : s = fun _ => (1 : Fin 2) := by
            funext τ
            apply Fin.ext
            have hfullτ := congrFun hfull τ
            simp only [BoundedMixedMultidegree.toMultidegree,
              jointFailureMarkDegree] at hfullτ
            simpa using hfullτ
          exact Prod.ext (Fin.ext hsix) (Prod.ext hh hs)
        by_cases hsingle : ∃ c : Fin 7,
            BoundedContent.residual
              (jointFailureOneDoubleUnusedContent a b) h =
              singletonContent c
        · rcases hsingle with ⟨c, hc⟩
          by_cases hca : c = a
          · subst hca
            exact (htail hc).elim
          · rw [hfull,
              jointFailure_mixedClusterCoefficient_six_eq_elementary]
            have hdouble : h.toContent a = 2 := by
              have hle : h.toContent a ≤
                  jointFailureOneDoubleUnusedContent a b a := by
                have hlt := (h a).isLt
                simpa [BoundedContent.toContent] using
                  Nat.lt_succ_iff.mp hlt
              have hka : jointFailureOneDoubleUnusedContent a b a = 2 := by
                simp [jointFailureOneDoubleUnusedContent_eq, hba]
              have hra : BoundedContent.residual
                  (jointFailureOneDoubleUnusedContent a b) h a = 0 := by
                simpa [singletonContent, Ne.symm hca] using congrFun hc a
              simp only [BoundedContent.residual, hka] at hra
              omega
            rw [elementaryContentCoefficient_eq_zero_of_double a hdouble]
            simp
        · rw [jointFailure_markedCoefficient_one_zero_marks_eq_zero
            _ _ (fun c hc => hsingle ⟨c, hc⟩)]
          simp
      · have hres := jointFailure_residual_multidegree_nonzero s hfull
        rw [jointFailure_markedCoefficient_below_pattern_length_zero
          (by norm_num : 1 < 5) _ _ hres]
        simp
    · have hNlt : N < 6 := by omega
      by_cases hfive : N = 5
      · rw [hfive]
        by_cases hfull : s.toMultidegree = jointFailureMarkDegree
        · rw [hfull, jointFailure_mixedClusterCoefficient_five_zero]
          simp
        · have hres := jointFailure_residual_multidegree_nonzero s hfull
          have hshort : 7 - 5 < 5 := by decide
          rw [jointFailure_markedCoefficient_below_pattern_length_zero
            hshort _ _ hres]
          simp
      · have hlt : N < 5 := by omega
        rw [jointFailure_mixedClusterCoefficient_lt_five_zero hlt
          h.toContent s.toMultidegree]
        simp
  have hone :
      mixedClusterCoefficient jointFailureFamily 6 7
          (jointFailureOneDoubleMissingBoundedContent a b).toContent
          jointFailureMarkDegree *
        jointMarkedCoefficient jointFailureFamily 1 7
          (BoundedContent.residual
            (jointFailureOneDoubleUnusedContent a b)
            (jointFailureOneDoubleMissingBoundedContent a b))
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            (fun _ => (1 : Fin 2))) = 1 := by
    have hE :
        elementaryContentCoefficient 6
          (jointFailureOneDoubleMissingBoundedContent a b).toContent = 1 := by
      have hcont :
          (jointFailureOneDoubleMissingBoundedContent a b).toContent =
            fun j => if j = b then 0 else 1 := by
        funext j
        by_cases hjb : j = b
        · subst j
          simp [BoundedContent.toContent,
            jointFailureOneDoubleMissingBoundedContent]
        · have hpos : 0 < jointFailureOneDoubleUnusedContent a b j := by
            rw [jointFailureOneDoubleUnusedContent_eq hba]
            split <;> norm_num
          simp [BoundedContent.toContent,
            jointFailureOneDoubleMissingBoundedContent, hjb, hpos]
      rw [hcont]
      exact jointFailure_elementary_six_missing_eq_one b
    have hcontent :
        BoundedContent.residual
          (jointFailureOneDoubleUnusedContent a b)
          (jointFailureOneDoubleMissingBoundedContent a b) =
        singletonContent a := by
      funext j
      have hm : (jointFailureOneDoubleMissingBoundedContent a b j).val =
          if j = b then 0 else 1 := by
        by_cases hjb : j = b
        · subst j
          simp [jointFailureOneDoubleMissingBoundedContent]
        · have hpos : 0 < jointFailureOneDoubleUnusedContent a b j := by
            rw [jointFailureOneDoubleUnusedContent_eq hba]
            split <;> norm_num
          simp [jointFailureOneDoubleMissingBoundedContent, hjb, hpos]
      have hk : jointFailureOneDoubleUnusedContent a b j =
          if j = a then 2 else if j = b then 0 else 1 :=
        jointFailureOneDoubleUnusedContent_eq hba j
      simp only [BoundedContent.residual, BoundedContent.toContent,
        singletonContent]
      rw [hm, hk]
      by_cases hja : j = a
      · subst j; simp [Ne.symm hba]
      · by_cases hjb : j = b
        · subst j; simp [hja]
        · simp [hja, hjb]
    have hmarks :
        BoundedMixedMultidegree.residual jointFailureMarkDegree
          (fun _ => (1 : Fin 2)) = fun _ => 0 := by
      funext τ
      change (1 : ℕ) - (1 : Fin 2).val = 0
      rfl
    rw [jointFailure_mixedClusterCoefficient_six_eq_elementary, hE,
      hcontent, hmarks,
      jointFailure_markedCoefficient_singletonContent_zero_marks]
  calc
    (∑ stats : LowerMixedClusterStatistics (n := 7)
        jointFailureFamily (jointFailureOneDoubleUnusedContent a b)
        jointFailureMarkDegree,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
            (BoundedContent.residual
              (jointFailureOneDoubleUnusedContent a b) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2)) =
      ∑ stats ∈ S,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (7 - stats.1.val) 7
            (BoundedContent.residual
              (jointFailureOneDoubleUnusedContent a b) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2) :=
      (Finset.sum_subset (Finset.subset_univ S)
        (fun stats _ hnot => hzero stats (Finset.mem_univ stats) hnot)).symm
    _ = 1 := by
      rw [hSdef, Finset.sum_singleton]
      exact hone

/-- The manuscript's intermediate seven-letter all-one mixed moment. -/
theorem jointFailure_markedCoefficient_seven_allOne :
    jointMarkedCoefficient jointFailureFamily 7 7
      (allOneContent 7) jointFailureMarkDegree = 15 := by
  have hE : jointE1ConvolutionCoefficient jointFailureFamily 7
      (allOneContent 7) jointFailureMarkDegree = 7 := by
    rw [jointE1ConvolutionCoefficient_succ]
    have hsum : ∑ a : Fin 7,
        (if 0 < allOneContent 7 a then
          jointMarkedCoefficient jointFailureFamily 6 7
            (removeSingletonContent (allOneContent 7) a)
            jointFailureMarkDegree else 0) =
      ∑ _a : Fin 7, 1 := by
      apply Finset.sum_congr rfl
      intro a _
      have hremove : removeSingletonContent (allOneContent 7) a =
          fun j => if j = a then 0 else 1 := by
        funext j
        simp only [allOneContent, removeSingletonContent]
      simp only [allOneContent]
      rw [hremove, jointFailure_markedCoefficient_six_eq_elementary,
        jointFailure_elementary_six_missing_eq_one]
      simp
    rw [hsum, Finset.sum_const]
    simp
  rw [jointMarkedCoefficient_mixedGF_degreewise jointFailureFamily
    (by norm_num) (allOneContent 7) jointFailureMarkDegree]
  rw [hE, jointFailure_mixedClusterCoefficient_seven_eq_elementary,
    elementaryContentCoefficient_allOne,
    jointFailure_lowerMixedClusterConvolution_seven_allOne]
  simp

/-- The manuscript's intermediate seven-letter one-double moment with one
coordinate unused. -/
theorem jointFailure_markedCoefficient_seven_oneDoubleUnused
    {a b : Fin 7} (hba : b ≠ a) :
    jointMarkedCoefficient jointFailureFamily 7 7
      (jointFailureOneDoubleUnusedContent a b) jointFailureMarkDegree = 2 := by
  have hE : jointE1ConvolutionCoefficient jointFailureFamily 7
      (jointFailureOneDoubleUnusedContent a b) jointFailureMarkDegree = 1 := by
    rw [jointE1ConvolutionCoefficient_succ]
    have huniv :
        (Finset.univ : Finset (Fin 7)) =
          insert a (Finset.univ.erase a) := by
      ext x; simp
    have hapos : 0 < jointFailureOneDoubleUnusedContent a b a := by
      simp [jointFailureOneDoubleUnusedContent_eq, hba]
    rw [huniv, Finset.sum_insert (by simp)]
    rw [ite_eq_left hapos]
    have hself :
        jointMarkedCoefficient jointFailureFamily 6 7
          (removeSingletonContent (jointFailureOneDoubleUnusedContent a b) a)
          jointFailureMarkDegree = 1 := by
      have hcontent :
          removeSingletonContent (jointFailureOneDoubleUnusedContent a b) a =
        fun j => if j = b then 0 else 1 := by
        funext j
        simp only [removeSingletonContent]
        rw [jointFailureOneDoubleUnusedContent_eq hba]
        by_cases hja : j = a
        · subst j
          simp [Ne.symm hba]
        · by_cases hjb : j = b
          · subst j
            simp [hja]
          · simp [hja, hjb]
      rw [jointFailure_markedCoefficient_six_eq_elementary, hcontent,
        jointFailure_elementary_six_missing_eq_one]
    have hrest : ∑ c ∈ Finset.univ.erase a,
        (if 0 < jointFailureOneDoubleUnusedContent a b c then
          jointMarkedCoefficient jointFailureFamily 6 7
            (removeSingletonContent
              (jointFailureOneDoubleUnusedContent a b) c)
            jointFailureMarkDegree else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hca : c ≠ a := Finset.mem_erase.mp hc |>.1
      by_cases hcb : c = b
      · have hzero : ¬0 < jointFailureOneDoubleUnusedContent a b c := by
          rw [jointFailureOneDoubleUnusedContent_eq hba]
          simp [hcb, hba]
        rw [ite_eq_right hzero]
      · have hpos : 0 < jointFailureOneDoubleUnusedContent a b c := by
          rw [jointFailureOneDoubleUnusedContent_eq hba]
          simp [hcb, hca]
        rw [ite_eq_left hpos]
        rw [jointFailure_markedCoefficient_six_eq_elementary]
        unfold elementaryContentCoefficient
        rw [ite_eq_right]
        rintro ⟨A, hcard, hfun⟩
        have hcbzero : jointFailureOneDoubleUnusedContent a b c - 1 = 0 := by
          rw [jointFailureOneDoubleUnusedContent_eq hba]
          simp [hca, hcb]
        have hbzero :
            (removeSingletonContent (jointFailureOneDoubleUnusedContent a b) c) b = 0 := by
          by_cases hbc : b = c
          · exact absurd hbc (Ne.symm hcb)
          · simp only [removeSingletonContent, ite_eq_right hbc,
              jointFailureOneDoubleUnusedContent_eq hba, ite_eq_right hba]
            simp
        have hczero :
            (removeSingletonContent (jointFailureOneDoubleUnusedContent a b) c) c = 0 := by
          simp only [removeSingletonContent,
            jointFailureOneDoubleUnusedContent_eq hba,
            ite_eq_right hca, ite_eq_right hcb]
          norm_num
        have hbnot : b ∉ A := by
          intro hAb
          have hfb := congrFun hfun b
          simp only [hbzero, hAb, ite_true] at hfb
          exact absurd hfb (by decide)
        have hcnot : c ∉ A := by
          intro hAc
          have hfc := congrFun hfun c
          simp only [hczero, hAc, ite_true] at hfc
          exact absurd hfc (by decide)
        have hsub : A ⊆ (Finset.univ.erase b).erase c := by
          intro j hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
            Finset.mem_univ j⟩⟩
          · intro hjc; subst j; exact hcnot hj
          · intro hjb; subst j; exact hbnot hj
        have hle : A.card ≤ ((Finset.univ.erase b).erase c : Finset (Fin 7)).card :=
          Finset.card_le_card hsub
        have hsmall :
            ((Finset.univ.erase b).erase c : Finset (Fin 7)).card = 5 := by
          have h1 := Finset.card_erase_add_one
            (Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩)
          have h2 := Finset.card_erase_add_one (Finset.mem_univ b)
          simp at h1 h2
          omega
        omega
    rw [hself, hrest]
  rw [jointMarkedCoefficient_mixedGF_degreewise jointFailureFamily
    (by norm_num) (jointFailureOneDoubleUnusedContent a b)
    jointFailureMarkDegree]
  rw [hE, jointFailure_mixedClusterCoefficient_seven_eq_elementary,
    jointFailure_elementary_seven_oneDoubleUnused_eq_zero hba,
    jointFailure_lowerMixedClusterConvolution_seven_oneDoubleUnused hba]
  simp

/-- With no selected marks, the joint coefficient is literally the number of
words in the requested exact-content fiber. -/
private theorem jointFailure_markedCoefficient_zero_marks_eq_card
    {m n d : ℕ} (B : Finset (Pattern m)) (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (fun _ => 0) =
      (wordsWithContent n d k).card := by
  classical
  unfold jointMarkedCoefficient
  calc
    (∑ w ∈ wordsWithContent n d k,
        ∏ τ : PatternMember B,
          Nat.choose (occurrenceCount τ.1 w) ((fun _ => 0) τ)) =
      ∑ _w ∈ wordsWithContent n d k, 1 :=
      Finset.sum_congr rfl fun w _ => by simp
    _ = (wordsWithContent n d k).card := by simp

/-- The length-two content with two copies of one letter has the unique
constant word. -/
private def jointFailureDoubleSingletonContent {d : ℕ} (a : Fin d) :
    Fin d → ℕ :=
  fun j => if j = a then 2 else 0

private theorem jointFailure_content_eq_two_of_equal
    {d : ℕ} (w : Word 2 d)
    (heq : w ⟨0, by omega⟩ = w ⟨1, by omega⟩) :
    content w (w ⟨0, by omega⟩) = 2 := by
  classical
  unfold content
  have huniv :
      (Finset.univ.filter fun q : Fin 2 => w q = w ⟨0, by omega⟩) =
        (Finset.univ : Finset (Fin 2)) := by
    ext q
    fin_cases q
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq.symm]
  rw [huniv]
  simp

private theorem card_wordsWithContent_two_doubleSingleton
    {d : ℕ} (a : Fin d) :
    (wordsWithContent 2 d (jointFailureDoubleSingletonContent a)).card = 1 := by
  classical
  have hset :
      wordsWithContent 2 d (jointFailureDoubleSingletonContent a) =
        {(fun _ => a : Word 2 d)} := by
    ext w
    constructor
    · intro hw
      have hcontent := (Finset.mem_filter.mp hw).2
      have hall : ∀ p : Fin 2, w p = a := by
        intro p
        by_contra hpa
        have hc : (Finset.univ.filter fun q : Fin 2 => w q = a).card = 2 := by
          simpa [content, jointFailureDoubleSingletonContent] using hcontent a
        have hsub :
            (Finset.univ.filter fun q : Fin 2 => w q = a) ⊆
              (Finset.univ.erase p : Finset (Fin 2)) := by
          intro q hq
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ q⟩
          intro hqp
          subst q
          exact hpa (Finset.mem_filter.mp hq).2
        have hle := Finset.card_le_card hsub
        have hcard :
            ((Finset.univ.erase p : Finset (Fin 2))).card = 1 := by
          simp
        omega
      apply Finset.mem_singleton.mpr
      funext p
      exact hall p
    · intro hw
      have hw' : w = fun _ => a := Finset.mem_singleton.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      subst w
      intro j
      by_cases hja : j = a
      · subst j
        have hc :
            content ((fun _ => a : Word 2 d)) a = 2 :=
          jointFailure_content_eq_two_of_equal _ rfl
        rw [hc]
        simp [jointFailureDoubleSingletonContent]
      · have hempty :
            (Finset.univ.filter fun q : Fin 2 =>
              (fun _ => a : Word 2 d) q = j) = ∅ := by
          ext q
          fin_cases q <;> simp [Ne.symm hja]
        unfold content jointFailureDoubleSingletonContent
        rw [hempty]
        simp [hja]
  rw [hset]
  simp

/-- The two possible orderings of two distinct letters. -/
private def jointFailureTwoLetterWord {d : ℕ} (a b : Fin d) :
    Fin 2 → Fin d :=
  fun p => if p = 0 then a else b

private def jointFailureTwoLetterWordSwap {d : ℕ} (a b : Fin d) :
    Fin 2 → Fin d :=
  fun p => if p = 0 then b else a

private def jointFailureTwoDistinctContent {d : ℕ} (a b : Fin d) :
    Fin d → ℕ :=
  fun j => if j = a ∨ j = b then 1 else 0

private theorem content_jointFailureTwoLetterWord
    {d : ℕ} {a b : Fin d} (hba : b ≠ a) (j : Fin d) :
    content (jointFailureTwoLetterWord a b) j =
      jointFailureTwoDistinctContent a b j := by
  classical
  unfold content jointFailureTwoLetterWord jointFailureTwoDistinctContent
  by_cases hja : j = a
  · subst j
    have hsingle :
        (Finset.univ.filter fun q : Fin 2 =>
          (if q = 0 then a else b) = a) =
          ({⟨0, by omega⟩} : Finset (Fin 2)) := by
      ext q
      fin_cases q <;> simp [hba]
    rw [hsingle]
    simp
  · by_cases hjb : j = b
    · subst j
      have hsingle :
          (Finset.univ.filter fun q : Fin 2 =>
            (if q = 0 then a else b) = b) =
            ({⟨1, by omega⟩} : Finset (Fin 2)) := by
        ext q
        fin_cases q <;> simp [Ne.symm hba]
      rw [hsingle]
      simp
    · have hempty :
          (Finset.univ.filter fun q : Fin 2 =>
            (if q = 0 then a else b) = j) = ∅ := by
        ext q
        fin_cases q <;> simp [Ne.symm hja, Ne.symm hjb]
      rw [hempty]
      simp [hja, hjb]

private theorem content_jointFailureTwoLetterWordSwap
    {d : ℕ} {a b : Fin d} (hba : b ≠ a) (j : Fin d) :
    content (jointFailureTwoLetterWordSwap a b) j =
      jointFailureTwoDistinctContent a b j := by
  classical
  unfold content jointFailureTwoLetterWordSwap jointFailureTwoDistinctContent
  by_cases hja : j = a
  · subst j
    have hsingle :
        (Finset.univ.filter fun q : Fin 2 =>
          (if q = 0 then b else a) = a) =
          ({⟨1, by omega⟩} : Finset (Fin 2)) := by
      ext q
      fin_cases q <;> simp [hba]
    rw [hsingle]
    simp
  · by_cases hjb : j = b
    · subst j
      have hsingle :
          (Finset.univ.filter fun q : Fin 2 =>
            (if q = 0 then b else a) = b) =
            ({⟨0, by omega⟩} : Finset (Fin 2)) := by
        ext q
        fin_cases q <;> simp [Ne.symm hba]
      rw [hsingle]
      simp
    · have hempty :
          (Finset.univ.filter fun q : Fin 2 =>
            (if q = 0 then b else a) = j) = ∅ := by
        ext q
        fin_cases q <;> simp [Ne.symm hja, Ne.symm hjb]
      rw [hempty]
      simp [hja, hjb]

private theorem card_wordsWithContent_two_twoDistinct
    {d : ℕ} {a b : Fin d} (hba : b ≠ a) :
    (wordsWithContent 2 d (jointFailureTwoDistinctContent a b)).card = 2 := by
  classical
  have hset :
      wordsWithContent 2 d (jointFailureTwoDistinctContent a b) =
        {jointFailureTwoLetterWord a b,
         jointFailureTwoLetterWordSwap a b} := by
    ext w
    constructor
    · intro hw
      have hcontent := (Finset.mem_filter.mp hw).2
      have ha : content w a = 1 := by
        simpa [jointFailureTwoDistinctContent] using hcontent a
      have hb : content w b = 1 := by
        simpa [jointFailureTwoDistinctContent, hba] using hcontent b
      have hmem : ∀ p : Fin 2, w p = a ∨ w p = b := by
        intro p
        have hpos : 0 < content w (w p) := by
          unfold content
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
        have hj := hcontent (w p)
        simp only [jointFailureTwoDistinctContent] at hj
        by_cases hwa : w p = a
        · exact Or.inl hwa
        · by_cases hwb : w p = b
          · exact Or.inr hwb
          · exfalso
            have hj := hcontent (w p)
            simp only [jointFailureTwoDistinctContent] at hj
            simp [hwa, hwb] at hj
            omega
      have hne : w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ := by
        intro heq
        have htwo := jointFailure_content_eq_two_of_equal w heq
        rcases hmem ⟨0, by omega⟩ with h0 | h0
        · rw [h0] at htwo
          omega
        · rw [h0] at htwo
          omega
      rcases hmem ⟨0, by omega⟩ with h0a | h0b
      · have h1b : w ⟨1, by omega⟩ = b := by
          rcases hmem ⟨1, by omega⟩ with h1a | h1b
          · exact absurd (h0a.trans h1a.symm) hne
          · exact h1b
        refine Finset.mem_insert.mpr (Or.inl ?_)
        funext p
        fin_cases p
        · exact h0a
        · exact h1b
      · have h1a : w ⟨1, by omega⟩ = a := by
          rcases hmem ⟨1, by omega⟩ with h1a | h1b
          · exact h1a
          · exact absurd (h0b.trans h1b.symm) hne
        refine Finset.mem_insert.mpr (Or.inr ?_)
        refine Finset.mem_singleton.mpr ?_
        funext p
        fin_cases p
        · exact h0b
        · exact h1a
    · intro hw
      rcases Finset.mem_insert.mp hw with hw | hw
      · subst hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          content_jointFailureTwoLetterWord hba⟩
      · have hw' : w = jointFailureTwoLetterWordSwap a b :=
          Finset.mem_singleton.mp hw
        rw [hw']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          content_jointFailureTwoLetterWordSwap hba⟩
  rw [hset]
  have hne : jointFailureTwoLetterWord a b ≠
      jointFailureTwoLetterWordSwap a b := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [jointFailureTwoLetterWord, jointFailureTwoLetterWordSwap] at h0
    exact hba h0.symm
  have hnot : jointFailureTwoLetterWord a b ∉
      ({jointFailureTwoLetterWordSwap a b} : Finset (Word 2 d)) := by
    intro hmem
    exact hne (Finset.mem_singleton.mp hmem)
  rw [Finset.card_insert_of_notMem hnot]
  simp

/-! ### The shorter clusters contributing at length eight -/

private theorem jointFailure_elementary_six_pos_iff_missing {a : Fin 7}
    (h : BoundedContent (singleRepeatContent (a : Fin 7))) :
    0 < elementaryContentCoefficient 6 h.toContent ↔
      ∃ b : Fin 7, h.toContent =
        fun j => if j = b then 0 else 1 := by
  constructor
  · intro hpos
    unfold elementaryContentCoefficient at hpos
    by_cases hex : ∃ A : Finset (Fin 7), A.card = 6 ∧
        h.toContent = fun j => if j ∈ A then 1 else 0
    · rcases hex with ⟨A, hcard, hfun⟩
      have hsub : A ⊆ (Finset.univ : Finset (Fin 7)) :=
        fun j _ => Finset.mem_univ j
      have hcomp : ((Finset.univ : Finset (Fin 7)) \ A).card = 1 := by
        rw [Finset.card_sdiff]
        simp [Finset.inter_eq_left.mpr hsub, hcard]
      rcases Finset.card_eq_one.mp hcomp with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      funext j
      by_cases hjb : j = b
      · subst j
        have hbnot : b ∉ A := by
          have hbmem : b ∈ (Finset.univ : Finset (Fin 7)) \ A := by
            rw [hb]
            simp
          exact (Finset.mem_sdiff.mp hbmem).2
        simpa [hbnot] using congrFun hfun b
      · have hjA : j ∈ A := by
          by_contra hjnot
          have hjmem : j ∈ (Finset.univ : Finset (Fin 7)) \ A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnot⟩
          rw [hb] at hjmem
          simp at hjmem
          exact hjb hjmem
        simpa [hjA, hjb] using congrFun hfun j
    · rw [ite_eq_right hex] at hpos
      simp at hpos
  · rintro ⟨b, hb⟩
    rw [hb]
    rw [jointFailure_elementary_six_missing_eq_one b]
    norm_num

private theorem jointFailure_elementary_seven_pos_iff_allOne {a : Fin 7}
    (h : BoundedContent (singleRepeatContent (a : Fin 7))) :
    0 < elementaryContentCoefficient 7 h.toContent ↔
      h.toContent = allOneContent 7 := by
  unfold elementaryContentCoefficient
  by_cases hex : ∃ A : Finset (Fin 7), A.card = 7 ∧
      h.toContent = fun j => if j ∈ A then 1 else 0
  · rcases hex with ⟨A, hcard, hfun⟩
    have hsub : A ⊆ (Finset.univ : Finset (Fin 7)) :=
      fun j _ => Finset.mem_univ j
    have hle : A.card ≤ (Finset.univ : Finset (Fin 7)).card :=
      Finset.card_le_card hsub
    have hfull : A = (Finset.univ : Finset (Fin 7)) :=
      Finset.eq_of_subset_of_card_le hsub (by
        have huniv : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
        omega)
    rw [hfull] at hfun
    constructor
    · intro _
      funext j
      simpa [allOneContent] using congrFun hfun j
    · intro heq
      rw [heq]
      rw [ite_eq_left ⟨Finset.univ, by simp, by
        funext j; simp [allOneContent]⟩]
      norm_num
  · constructor
    · intro hpos
      rw [ite_eq_right hex] at hpos
      simp at hpos
    · intro heq
      rw [heq]
      rw [ite_eq_left ⟨Finset.univ, by simp, by
        funext j; simp [allOneContent]⟩]
      norm_num

private def jointFailureLower8Head7Content
    (a : Fin 7) : BoundedContent (singleRepeatContent a) :=
  fun _ => 1

private def jointFailureLower8Statistic7
    (a : Fin 7) :
    LowerMixedClusterStatistics (n := 8) jointFailureFamily
      (singleRepeatContent a) jointFailureMarkDegree :=
  (⟨7, by omega⟩, jointFailureLower8Head7Content a,
    fun _ => (1 : Fin 2))

private def jointFailureLower8Head6Content
    (a b : Fin 7) : BoundedContent (singleRepeatContent a) :=
  fun j => if j = b then (0 : Fin (singleRepeatContent a j + 1)) else 1

private def jointFailureLower8Statistic6
    (a b : Fin 7) :
    LowerMixedClusterStatistics (n := 8) jointFailureFamily
      (singleRepeatContent a) jointFailureMarkDegree :=
  (⟨6, by omega⟩, jointFailureLower8Head6Content a b,
    fun _ => (1 : Fin 2))

private theorem jointFailureLower8Head6Content_eq
    (a b j : Fin 7) :
    (jointFailureLower8Head6Content a b j).val =
      if j = b then 0 else 1 := by
  by_cases hjb : j = b
  · subst j
    simp [jointFailureLower8Head6Content]
  · simp [jointFailureLower8Head6Content, hjb]
    simp only [singleRepeatContent]
    by_cases hja : j = a
    · simp [hja]
    · simp [hja]

private theorem jointFailureLower8Head7Content_eq
    (a j : Fin 7) :
  (jointFailureLower8Head7Content a j).val = 1 := by
  simp [jointFailureLower8Head7Content]
  simp only [singleRepeatContent]
  by_cases hja : j = a
  · simp [hja]
  · simp [hja]

private theorem jointFailureLower8Statistic6_injective
    (a : Fin 7) :
    Function.Injective (jointFailureLower8Statistic6 a) := by
  intro b c hab
  have hc : jointFailureLower8Head6Content a b =
      jointFailureLower8Head6Content a c :=
    congrArg Prod.fst (congrArg Prod.snd hab)
  have hval := congrFun (congrArg BoundedContent.toContent hc) b
  simp only [BoundedContent.toContent] at hval
  have hleft := jointFailureLower8Head6Content_eq a b b
  have hright := jointFailureLower8Head6Content_eq a c b
  rw [hleft, hright] at hval
  by_contra hne
  simp [hne] at hval

private theorem jointFailureLower8Head6_residual
    (a b : Fin 7) :
    BoundedContent.residual (singleRepeatContent a)
      (jointFailureLower8Head6Content a b) =
    if b = a then
      jointFailureDoubleSingletonContent a
    else
      jointFailureTwoDistinctContent a b := by
  by_cases hba : b = a
  · subst b
    funext j
    have hhead := jointFailureLower8Head6Content_eq a a j
    simp only [BoundedContent.residual, BoundedContent.toContent] at hhead ⊢
    rw [hhead]
    by_cases hja : j = a
    · subst j
      simp [singleRepeatContent, jointFailureDoubleSingletonContent]
    · simp [singleRepeatContent, jointFailureDoubleSingletonContent, hja]
  · funext j
    have hhead := jointFailureLower8Head6Content_eq a b j
    simp only [BoundedContent.residual, BoundedContent.toContent] at hhead ⊢
    rw [hhead]
    by_cases hja : j = a
    · subst j
      rw [ite_eq_right hba]
      simp [singleRepeatContent, jointFailureTwoDistinctContent, Ne.symm hba]
    · by_cases hjb : j = b
      · subst j
        simp [singleRepeatContent, jointFailureTwoDistinctContent, hba]
      · simp [singleRepeatContent, jointFailureTwoDistinctContent, hba,
          hja, hjb]

private theorem jointFailureLower8Statistic6_value
    (a b : Fin 7) :
    mixedClusterCoefficient jointFailureFamily
        (jointFailureLower8Statistic6 a b).1.val 7
        (jointFailureLower8Statistic6 a b).2.1.toContent
        (jointFailureLower8Statistic6 a b).2.2.toMultidegree *
      jointMarkedCoefficient jointFailureFamily
        (8 - (jointFailureLower8Statistic6 a b).1.val) 7
        (BoundedContent.residual (singleRepeatContent a)
          (jointFailureLower8Statistic6 a b).2.1)
        (BoundedMixedMultidegree.residual jointFailureMarkDegree
          (jointFailureLower8Statistic6 a b).2.2) =
    if b = a then 1 else 2 := by
  have hfull :
      (jointFailureLower8Statistic6 a b).2.2.toMultidegree =
        jointFailureMarkDegree := by
    funext τ
    simp [jointFailureLower8Statistic6,
      BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree]
  have hmarks :
      BoundedMixedMultidegree.residual jointFailureMarkDegree
    (fun _ => (1 : Fin 2)) = fun _ => 0 := by
    funext τ
    simp [BoundedMixedMultidegree.residual,
      BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree]
  have hcontent :
      (jointFailureLower8Head6Content a b).toContent =
        fun j => if j = b then 0 else 1 := by
    funext j
    simpa [BoundedContent.toContent] using
      jointFailureLower8Head6Content_eq a b j
  have hlen :
      (jointFailureLower8Statistic6 a b).1.val = 6 := rfl
  rw [hlen]
  change mixedClusterCoefficient jointFailureFamily 6 7
      (jointFailureLower8Head6Content a b).toContent
      jointFailureMarkDegree *
    jointMarkedCoefficient jointFailureFamily 2 7
      (BoundedContent.residual (singleRepeatContent a)
        (jointFailureLower8Head6Content a b))
      (BoundedMixedMultidegree.residual jointFailureMarkDegree
        (fun _ => (1 : Fin 2))) =
    if b = a then 1 else 2
  rw [jointFailure_mixedClusterCoefficient_six_eq_elementary,
    hcontent, jointFailure_elementary_six_missing_eq_one b, hmarks,
    jointFailureLower8Head6_residual,
    jointFailure_markedCoefficient_zero_marks_eq_card]
  by_cases hba : b = a
  · subst b
    rw [ite_eq_left rfl, card_wordsWithContent_two_doubleSingleton]
    simp
  · rw [ite_eq_right hba, card_wordsWithContent_two_twoDistinct hba]
    simp [hba]

set_option maxRecDepth 10000 in
theorem jointFailure_lowerMixedClusterConvolution_eight_singleRepeat
    (a : Fin 7) :
    lowerMixedClusterConvolutionCoefficient jointFailureFamily 8
      (singleRepeatContent a) jointFailureMarkDegree = 14 := by
  classical
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics]
  set S : Finset (LowerMixedClusterStatistics (n := 8)
      jointFailureFamily (singleRepeatContent a) jointFailureMarkDegree) :=
    insert (jointFailureLower8Statistic7 a)
      (Finset.univ.image (jointFailureLower8Statistic6 a)) with hSdef
  have hzero : ∀ stats ∈ Finset.univ,
      stats ∉ S →
      mixedClusterCoefficient jointFailureFamily stats.1.val 7
          stats.2.1.toContent stats.2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily (8 - stats.1.val) 7
          (BoundedContent.residual (singleRepeatContent a) stats.2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            stats.2.2) = 0 := by
    rintro ⟨⟨N, hN⟩, h, s⟩ _ hnot
    change mixedClusterCoefficient jointFailureFamily N 7
        h.toContent s.toMultidegree *
      jointMarkedCoefficient jointFailureFamily (8 - N) 7
        (BoundedContent.residual (singleRepeatContent a) h)
        (BoundedMixedMultidegree.residual jointFailureMarkDegree s) = 0
    by_cases hsix : N = 6
    · subst hsix
      by_cases hfull : s.toMultidegree = jointFailureMarkDegree
      · rw [hfull,
          jointFailure_mixedClusterCoefficient_six_eq_elementary]
        by_cases hpos : 0 < elementaryContentCoefficient 6 h.toContent
        · rcases
            (jointFailure_elementary_six_pos_iff_missing h).mp hpos
            with ⟨b, hb⟩
          exfalso
          apply hnot
          rw [hSdef]
          refine Finset.mem_insert.mpr (Or.inr ?_)
          refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
          have hh : h = jointFailureLower8Head6Content a b := by
            funext j
            apply Fin.ext
            have hj := congrFun hb j
            exact hj.trans (jointFailureLower8Head6Content_eq a b j).symm
          have hs : s = fun _ => (1 : Fin 2) := by
            funext τ
            apply Fin.ext
            have hτ := congrFun hfull τ
            simp only [BoundedMixedMultidegree.toMultidegree,
              jointFailureMarkDegree] at hτ
            simpa using hτ
          have hstat : ((⟨6, by omega⟩, h, s) :
              LowerMixedClusterStatistics (n := 8) jointFailureFamily
                (singleRepeatContent a) jointFailureMarkDegree) =
              jointFailureLower8Statistic6 a b :=
            Prod.ext rfl (Prod.ext hh hs)
          exact hstat.symm
        · have hzeroE :
            elementaryContentCoefficient 6 h.toContent = 0 := by omega
          rw [hzeroE]
          simp
      · have hres :=
          jointFailure_residual_multidegree_nonzero s hfull
        rw [jointFailure_markedCoefficient_below_pattern_length_zero
          (by omega : 2 < 5) _ _ hres]
        simp
    · by_cases hseven : N = 7
      · subst hseven
        by_cases hfull : s.toMultidegree = jointFailureMarkDegree
        · rw [hfull,
            jointFailure_mixedClusterCoefficient_seven_eq_elementary]
          by_cases hpos : 0 < elementaryContentCoefficient 7 h.toContent
          · have hall :=
              (jointFailure_elementary_seven_pos_iff_allOne h).mp hpos
            exfalso
            apply hnot
            rw [hSdef]
            refine Finset.mem_insert.mpr (Or.inl ?_)
            have hh : h = jointFailureLower8Head7Content a := by
              funext j
              apply Fin.ext
              have hj := congrFun hall j
              simp only [allOneContent, BoundedContent.toContent] at hj
              exact hj.trans
                (jointFailureLower8Head7Content_eq a j).symm
            have hs : s = fun _ => (1 : Fin 2) := by
              funext τ
              apply Fin.ext
              have hτ := congrFun hfull τ
              simp only [BoundedMixedMultidegree.toMultidegree,
                jointFailureMarkDegree] at hτ
              exact hτ
            have hstat : ((⟨7, by omega⟩, h, s) :
                LowerMixedClusterStatistics (n := 8) jointFailureFamily
                  (singleRepeatContent a) jointFailureMarkDegree) =
                jointFailureLower8Statistic7 a :=
              Prod.ext (Fin.ext rfl) (Prod.ext hh hs)
            exact hstat
          · have hzeroE :
              elementaryContentCoefficient 7 h.toContent = 0 := by omega
            rw [hzeroE]
            simp
        · have hres :=
            jointFailure_residual_multidegree_nonzero s hfull
          rw [jointFailure_markedCoefficient_below_pattern_length_zero
            (by omega : 1 < 5) _ _ hres]
          simp
      · by_cases hfive : N = 5
        · rw [hfive]
          by_cases hfull : s.toMultidegree = jointFailureMarkDegree
          · rw [hfull, jointFailure_mixedClusterCoefficient_five_zero]
            simp
          · have hres :=
              jointFailure_residual_multidegree_nonzero s hfull
            rw [jointFailure_markedCoefficient_below_pattern_length_zero
              (by omega : 3 < 5) _ _ hres]
            simp
        · have hlt : N < 5 := by omega
          rw [jointFailure_mixedClusterCoefficient_lt_five_zero hlt
            h.toContent s.toMultidegree]
          simp
  have hval7 :
      mixedClusterCoefficient jointFailureFamily
          (jointFailureLower8Statistic7 a).1.val 7
          (jointFailureLower8Statistic7 a).2.1.toContent
          (jointFailureLower8Statistic7 a).2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily
          (8 - (jointFailureLower8Statistic7 a).1.val) 7
          (BoundedContent.residual (singleRepeatContent a)
            (jointFailureLower8Statistic7 a).2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            (jointFailureLower8Statistic7 a).2.2) = 1 := by
    have hfull :
        (jointFailureLower8Statistic7 a).2.2.toMultidegree =
          jointFailureMarkDegree := by
      funext τ
      simp [jointFailureLower8Statistic7,
        BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree]
    have hcontent :
        (jointFailureLower8Statistic7 a).2.1.toContent =
          allOneContent 7 := by
      funext j
      have hhead := jointFailureLower8Head7Content_eq a j
      simpa [BoundedContent.toContent, allOneContent] using! hhead
    have hE :
        elementaryContentCoefficient 7
          (jointFailureLower8Statistic7 a).2.1.toContent = 1 := by
      rw [hcontent, elementaryContentCoefficient_allOne]
    have hres :
        BoundedContent.residual (singleRepeatContent a)
          (jointFailureLower8Statistic7 a).2.1 = singletonContent a := by
      funext j
      have hhead := jointFailureLower8Head7Content_eq a j
      simp only [BoundedContent.residual, BoundedContent.toContent,
        singleRepeatContent, singletonContent, jointFailureLower8Statistic7]
      rw [hhead]
      by_cases hja : j = a
      · subst j
        simp
      · simp [hja]
    have hmarks :
        BoundedMixedMultidegree.residual jointFailureMarkDegree
          (jointFailureLower8Statistic7 a).2.2 = fun _ => 0 := by
      funext τ
      have hτ := congrFun hfull τ
      simp only [BoundedMixedMultidegree.residual,
        BoundedMixedMultidegree.toMultidegree, jointFailureMarkDegree]
        at hτ ⊢
      omega
    have hlen :
        (jointFailureLower8Statistic7 a).1.val = 7 := rfl
    rw [hlen]
    rw [hfull,
      jointFailure_mixedClusterCoefficient_seven_eq_elementary, hE,
      hres, hmarks,
      jointFailure_markedCoefficient_singletonContent_zero_marks]
  have hnot7 : jointFailureLower8Statistic7 a ∉
      (Finset.univ.image (jointFailureLower8Statistic6 a)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨b, _, hstat⟩
    have hlen := congrArg
      (fun q : LowerMixedClusterStatistics (n := 8) jointFailureFamily
        (singleRepeatContent a) jointFailureMarkDegree => q.1.val) hstat

    have hleft :
        (jointFailureLower8Statistic7 a).1.val = 7 := rfl
    have hright :
        (jointFailureLower8Statistic6 a b).1.val = 6 := rfl
    rw [hleft, hright] at hlen
    omega
  calc
    (∑ stats : LowerMixedClusterStatistics (n := 8)
        jointFailureFamily (singleRepeatContent a) jointFailureMarkDegree,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (8 - stats.1.val) 7
            (BoundedContent.residual (singleRepeatContent a) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2)) =
      ∑ stats ∈ S,
        mixedClusterCoefficient jointFailureFamily stats.1.val 7
            stats.2.1.toContent stats.2.2.toMultidegree *
          jointMarkedCoefficient jointFailureFamily (8 - stats.1.val) 7
            (BoundedContent.residual (singleRepeatContent a) stats.2.1)
            (BoundedMixedMultidegree.residual jointFailureMarkDegree
              stats.2.2) :=
      (Finset.sum_subset (Finset.subset_univ S)
        (fun stats _ hnot => hzero stats (Finset.mem_univ stats) hnot)).symm
    _ = mixedClusterCoefficient jointFailureFamily
          (jointFailureLower8Statistic7 a).1.val 7
          (jointFailureLower8Statistic7 a).2.1.toContent
          (jointFailureLower8Statistic7 a).2.2.toMultidegree *
        jointMarkedCoefficient jointFailureFamily
          (8 - (jointFailureLower8Statistic7 a).1.val) 7
          (BoundedContent.residual (singleRepeatContent a)
            (jointFailureLower8Statistic7 a).2.1)
          (BoundedMixedMultidegree.residual jointFailureMarkDegree
            (jointFailureLower8Statistic7 a).2.2) +
        ∑ stats ∈ (Finset.univ.image (jointFailureLower8Statistic6 a)),
          mixedClusterCoefficient jointFailureFamily stats.1.val 7
              stats.2.1.toContent stats.2.2.toMultidegree *
            jointMarkedCoefficient jointFailureFamily (8 - stats.1.val) 7
              (BoundedContent.residual (singleRepeatContent a) stats.2.1)
              (BoundedMixedMultidegree.residual jointFailureMarkDegree
                stats.2.2) := by
      rw [hSdef, Finset.sum_insert hnot7]
    _ = 1 + 13 := by
      rw [Finset.sum_image
        (jointFailureLower8Statistic6_injective a).injOn, hval7,
        Finset.sum_congr rfl
          (fun b _ => jointFailureLower8Statistic6_value a b)]
      have hvals :
          (∑ b : Fin 7,
            (if b = a then 1 else 2 : ℕ)) = 13 := by
        have hsplit :
            (Finset.univ : Finset (Fin 7)) =
              insert a (Finset.univ.erase a) := by
          ext b
          simp
        rw [hsplit, Finset.sum_insert (by simp)]
        rw [Finset.sum_congr rfl (fun x hx => by
          have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [ite_eq_right hxa]), Finset.sum_const]
        simp
      rw [hvals]
    _ = 14 := by norm_num

theorem jointFailure_e1ConvolutionCoefficient_eight_singleRepeat
    (a : Fin 7) :
    jointE1ConvolutionCoefficient jointFailureFamily 8
      (singleRepeatContent a) jointFailureMarkDegree = 27 := by
  rw [jointE1ConvolutionCoefficient_succ]
  have huniv :
      (Finset.univ : Finset (Fin 7)) =
        insert a (Finset.univ.erase a) := by
    ext c
    simp
  have hapos : 0 < singleRepeatContent a a := by
    simp
  have hremove :
      removeSingletonContent (singleRepeatContent a) a = allOneContent 7 := by
    funext j
    by_cases hja : j = a
    · subst j
      simp [removeSingletonContent, allOneContent]
    · simp only [removeSingletonContent]
      rw [singleRepeatContent_other hja]
      simp [allOneContent]
      exact hja
  have hself :
      jointMarkedCoefficient jointFailureFamily 7 7
        (removeSingletonContent (singleRepeatContent a) a)
        jointFailureMarkDegree = 15 := by
    rw [hremove, jointFailure_markedCoefficient_seven_allOne]
  have hrest :
      ∑ c ∈ (Finset.univ.erase a : Finset (Fin 7)),
        (if 0 < singleRepeatContent a c then
          jointMarkedCoefficient jointFailureFamily 7 7
            (removeSingletonContent (singleRepeatContent a) c)
            jointFailureMarkDegree else 0) = 12 := by
    have hsumtwo :
        ∑ c ∈ (Finset.univ.erase a : Finset (Fin 7)),
          (if 0 < singleRepeatContent a c then
            jointMarkedCoefficient jointFailureFamily 7 7
              (removeSingletonContent (singleRepeatContent a) c)
              jointFailureMarkDegree else 0) =
        ∑ c ∈ (Finset.univ.erase a : Finset (Fin 7)), (2 : ℕ) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hca : c ≠ a := Finset.mem_erase.mp hc |>.1
      have hpos : 0 < singleRepeatContent a c := by
        rw [singleRepeatContent_other hca]
        norm_num
      rw [ite_eq_left hpos]
      change jointMarkedCoefficient jointFailureFamily 7 7
        (jointFailureOneDoubleUnusedContent a c) jointFailureMarkDegree = _
      rw [jointFailure_markedCoefficient_seven_oneDoubleUnused hca]
    rw [hsumtwo, Finset.sum_const]
    have hcard :
        (Finset.univ.erase a : Finset (Fin 7)).card = 6 := by simp
    rw [hcard]
    norm_num
  rw [huniv, Finset.sum_insert (by simp), ite_eq_left hapos, hself, hrest]

theorem jointFailure_fourthDouble_mixedMoment :
    jointMarkedCoefficient jointFailureFamily 8 7
      jointFailureFourthDoubleContent jointFailureMarkDegree = 42 := by
  have he1 :
      jointE1ConvolutionCoefficient jointFailureFamily 8
        jointFailureFourthDoubleContent jointFailureMarkDegree = 27 :=
    jointFailure_e1ConvolutionCoefficient_eight_singleRepeat 3
  have hlower :
      lowerMixedClusterConvolutionCoefficient jointFailureFamily 8
        jointFailureFourthDoubleContent jointFailureMarkDegree = 14 :=
    jointFailure_lowerMixedClusterConvolution_eight_singleRepeat 3
  have helementary :
      elementaryContentCoefficient 8 jointFailureFourthDoubleContent = 0 :=
    elementaryContentCoefficient_eq_zero_of_double 3 rfl
  rw [jointMarkedCoefficient_mixedGF_degreewise jointFailureFamily
    (by norm_num) jointFailureFourthDoubleContent jointFailureMarkDegree]
  rw [jointFailure_mixedClusterCoefficient_eight_eq_AB3_plus_elementary,
    strictMixedWindowLabelContentCount_jointFailureAB3_fourthDouble,
    helementary, he1, hlower]
  norm_num

theorem jointFailure_firstDouble_mixedMoment :
    jointMarkedCoefficient jointFailureFamily 8 7
      jointFailureFirstDoubleContent jointFailureMarkDegree = 41 := by
  have he1 :
      jointE1ConvolutionCoefficient jointFailureFamily 8
        jointFailureFirstDoubleContent jointFailureMarkDegree = 27 :=
    jointFailure_e1ConvolutionCoefficient_eight_singleRepeat 0
  have hlower :
      lowerMixedClusterConvolutionCoefficient jointFailureFamily 8
        jointFailureFirstDoubleContent jointFailureMarkDegree = 14 :=
    jointFailure_lowerMixedClusterConvolution_eight_singleRepeat 0
  have helementary :
      elementaryContentCoefficient 8 jointFailureFirstDoubleContent = 0 :=
    elementaryContentCoefficient_eq_zero_of_double 0 rfl
  rw [jointMarkedCoefficient_mixedGF_degreewise jointFailureFamily
    (by norm_num) jointFailureFirstDoubleContent jointFailureMarkDegree]
  rw [jointFailure_mixedClusterCoefficient_eight_eq_AB3_plus_elementary,
    strictMixedWindowLabelContentCount_jointFailureAB3_firstDouble,
    helementary, he1, hlower]
  norm_num

end

section

/-! ## Lemma 6.1, the final position and extension of chain clusters -/

/-- A nonfinal position in one selected window is below that window's last
physical position when every retained pattern ends at its maximum value. -/
theorem mixedWindowInnerPosition_lt_windowLast
    {m N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hm : 2 ≤ m)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    {i : ℕ} (hiS : i ∈ mixedSelectedStarts M)
    (q : Fin N) (hiq : i ≤ q.val)
    (hqWindow : q.val < i + m)
    (hqNotLast : q.val ≠ i + m - 1) :
    MixedWindowPosetLess M q
      (⟨i + m - 1, by
        have hb := hS.2.2.2.1 i hiS
        omega⟩ : Fin N) := by
  classical
  rcases Finset.mem_image.mp hiS with ⟨z, hzM, hzi⟩
  have hzStart : z.2 = i := hzi
  let b : Fin m := ⟨q.val - i, by omega⟩
  have hbne : b ≠ patternLast hm := by
    intro hb
    have hval := congrArg Fin.val hb
    simp only [b, patternLast, Fin.val_mk] at hval
    omega
  have hσne : z.1.1 b ≠ patternLast hm := by
    intro hσ
    have hEq : z.1.1 b = z.1.1 (patternLast hm) :=
      hσ.trans (hlast z.1).symm
    exact hbne (z.1.1.injective hEq)
  have hlt : z.1.1 b < z.1.1 (patternLast hm) := by
    rw [hlast z.1]
    exact lt_patternLast_of_ne hm hσne
  exact Relation.TransGen.single
    ⟨z, hzM, b, patternLast hm,
      by
        simp only [b]
        omega,
      by
        simp only [patternLast, Fin.val_mk]
        omega,
      hlt⟩

/-- The last position of each selected window is below the final physical
position.  The auxiliary slack is only induction bookkeeping: it gives an
upper bound on the number of later selected starts. -/
theorem mixed_cluster_windowLast_to_globalLast_aux
    {m N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hm : 2 ≤ m)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (slack : ℕ) {i : ℕ} (hiS : i ∈ mixedSelectedStarts M)
    (hslack : N - m ≤ i + slack) (hine : i ≠ N - m) :
    MixedWindowPosetLess M
      (⟨i + m - 1, by
        have hb := hS.2.2.2.1 i hiS
        omega⟩ : Fin N)
      (⟨N - 1, by have hN := hS.1; omega⟩ : Fin N) := by
  classical
  induction slack generalizing i with
  | zero =>
      have hiBound := hS.2.2.2.1 i hiS
      have hiFinal : i = N - m := by omega
      exact (hine hiFinal).elim
  | succ slack ih =>
      have hiBound := hS.2.2.2.1 i hiS
      have hFinalBound : N - m ≤ i + slack + 1 := hslack
      let T := (mixedSelectedStarts M).filter fun k => i < k
      have hTNonempty : T.Nonempty := by
        refine ⟨N - m, Finset.mem_filter.mpr ?_⟩
        constructor
        · exact hS.2.2.1
        · omega
      let j := T.min' hTNonempty
      have hjT : j ∈ T := T.min'_mem hTNonempty
      have hjS : j ∈ mixedSelectedStarts M := (Finset.mem_filter.mp hjT).1
      have hij : i < j := (Finset.mem_filter.mp hjT).2
      have hadj : ∀ k ∈ mixedSelectedStarts M,
          ¬ (i < k ∧ k < j) := by
        intro k hk hbetween
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hk, hbetween.1⟩
        have hki := T.min'_le k hkT
        omega
      have hover : j < i + m :=
        hS.2.2.2.2 i hiS j hjS hij hadj
      rcases Finset.mem_image.mp hiS with ⟨z, hzM, hzi⟩
      rcases Finset.mem_image.mp hjS with ⟨y, hyM, hyj⟩
      have hzStart : z.2 = i := hzi
      have hyStart : y.2 = j := hyj
      have hqNewWindow : j ≤ i + m - 1 := by omega
      have hjBound := hS.2.2.2.1 j hjS
      have hbLt : i + m - 1 - j < m := by omega
      let b : Fin m := ⟨i + m - 1 - j, hbLt⟩
      have hbLastNe : b ≠ patternLast hm := by
        intro hb
        have hval := congrArg Fin.val hb
        simp only [b, patternLast, Fin.val_mk] at hval
        omega
      have hσLast : y.1.1 b ≠ patternLast hm := by
        intro hσ
        have hEq : y.1.1 b = y.1.1 (patternLast hm) :=
          hσ.trans (hlast y.1).symm
        exact hbLastNe (y.1.1.injective hEq)
      have hupper : y.1.1 b < y.1.1 (patternLast hm) := by
        rw [hlast y.1]
        exact lt_patternLast_of_ne hm hσLast
      have hstep : MixedWindowPosetLess M
          (⟨i + m - 1, by
            have hb := hS.2.2.2.1 i hiS
            omega⟩ : Fin N)
          (⟨j + m - 1, by
            have hb := hS.2.2.2.1 j hjS
            omega⟩ : Fin N) :=
        Relation.TransGen.single
          ⟨y, hyM, b, patternLast hm,
            by
              simp only [b]
              omega,
            by
              simp only [patternLast, Fin.val_mk]
              omega,
            hupper⟩
      by_cases hjFinal : j = N - m
      · have hfin : (⟨j + m - 1, by
            have hb := hS.2.2.2.1 j hjS
            omega⟩ : Fin N) =
            (⟨N - 1, by have hN := hS.1; omega⟩ : Fin N) := by
          apply Fin.ext
          have hN := hS.1
          simp only [hjFinal]
          omega
        rw [hfin] at hstep
        exact hstep
      · have hjslack : N - m ≤ j + slack := by omega
        exact Relation.TransGen.trans hstep
          (ih (i := j) hjS hjslack hjFinal)

/-- Manuscript lem:paircriterion, first paragraph: in an endpoint-oriented
mixed cluster, the last physical position is a global maximum. -/
theorem mixed_cluster_lastPosition_globalMaximum
    {m N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hm : 2 ≤ m)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M)) :
    ∀ p : Fin N, p.val ≠ N - 1 →
      MixedWindowPosetLess M p
        (⟨N - 1, by have hN := hS.1; omega⟩ : Fin N) := by
  intro p hpNotLast
  classical
  rcases clusterStarts_covers_positions hS p.val p.isLt with
    ⟨i, hiS, hile, hiWindow⟩
  have hiN : i < N := by
    have hb := hS.2.2.2.1 i hiS
    omega
  by_cases hWindowLast : p.val = i + m - 1
  · have hpLast : p =
        (⟨i + m - 1, by
          have hb := hS.2.2.2.1 i hiS
          omega⟩ : Fin N) := by
      apply Fin.ext
      simpa only [Fin.val_mk] using hWindowLast
    rw [hpLast]
    refine mixed_cluster_windowLast_to_globalLast_aux M hm hlast hS N
      hiS (by omega) ?_
    intro hiFinal
    have hlastVal : N - 1 = i + m - 1 := by omega
    exact hpNotLast (hWindowLast.trans hlastVal.symm)
  · have hInner := mixedWindowInnerPosition_lt_windowLast M hm hlast hS
      hiS p hile hiWindow hWindowLast
    by_cases hiFinal : i = N - m
    · have hfinalWindow :
          (⟨i + m - 1, by
            have hb := hS.2.2.2.1 i hiS
            omega⟩ : Fin N) =
          (⟨N - 1, by have hN := hS.1; omega⟩ : Fin N) := by
        apply Fin.ext
        have hN := hS.1
        simp only [hiFinal]
        omega
      rw [hfinalWindow] at hInner
      exact hInner
    · have hTail := mixed_cluster_windowLast_to_globalLast_aux
          (i := i) M hm hlast hS N hiS (by omega) hiFinal
      exact hInner.trans hTail

/-- Enlarging a mixed mark set preserves every strict comparison that was
already present.  This is the restriction direction needed when a first failed
extension is replaced by its literal predecessor cluster. -/
theorem mixedWindowPosetLess_mono
    {m n : ℕ} {B : Finset (Pattern m)} {M N : Finset (MixedMark B)}
    (hMN : M ⊆ N) {p q : Fin n}
    (hpq : MixedWindowPosetLess M p q) :
    MixedWindowPosetLess N p q := by
  have hstep : ∀ a b : Fin n,
      MixedWindowChainLess M a b → MixedWindowChainLess N a b := by
    intro a b hab
    rcases hab with ⟨z, hz, u, v, ha, hb, hlt⟩
    exact ⟨z, hMN hz, u, v, ha, hb, hlt⟩
  induction hpq with
  | single h =>
      exact Relation.TransGen.single (hstep _ _ h)
  | tail _ hchain ih =>
      exact Relation.TransGen.trans ih
        (Relation.TransGen.single (hstep _ _ hchain))

/-- Deleting the final selected start leaves the literal prefix cluster ending
at the preceding start.  The predecessor is retained explicitly for use in the
first-failed-extension induction. -/
theorem clusterStarts_erase_final
    {m N : ℕ} {S : Finset ℕ}
    (hS : ClusterStarts m N S) (hmN : m < N) :
    ∃ p : ℕ, p < N - m ∧ p ∈ S ∧
      (∀ k ∈ S, p < k → N - m ≤ k) ∧
      ClusterStarts m (p + m) (S.erase (N - m)) := by
  classical
  let T := S.filter fun k => k < N - m
  have hT : T.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ?_⟩
    exact ⟨hS.2.1, by omega⟩
  let p := T.max' hT
  have hpT : p ∈ T := T.max'_mem hT
  have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
  have hpFinal : p < N - m := (Finset.mem_filter.mp hpT).2
  have hple : ∀ k ∈ S, k < N - m → k ≤ p := by
    intro k hk hklt
    exact T.le_max' k (Finset.mem_filter.mpr ⟨hk, hklt⟩)
  have hnext : ∀ k ∈ S, p < k → N - m ≤ k := by
    intro k hk hpk
    by_contra hklt
    have hkp : k ≤ p := hple k hk (by omega)
    omega
  have hoverFinal : N - m < p + m := by
    have hadj : ∀ k ∈ S, ¬ (p < k ∧ k < N - m) := by
      intro k hk hbetween
      have hkp : k ≤ p := hple k hk hbetween.2
      omega
    exact hS.2.2.2.2 p hpS (N - m) hS.2.2.1 (by omega) hadj
  refine ⟨p, hpFinal, hpS, hnext, ?_⟩
  unfold ClusterStarts
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simpa [show (0:ℕ) ≠ N - m by omega] using hS.2.1
  · have hpm : p + m - m = p := by omega
    rw [hpm]
    exact Finset.mem_erase.mpr ⟨by omega, hpS⟩
  · intro i hi
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hiNe : i ≠ N - m := (Finset.mem_erase.mp hi).1
    have hiFinal : i ≤ N - m := by
      have hiBound := hS.2.2.2.1 i hiS
      omega
    by_contra hip
    have hpi : p < i := by omega
    have := hnext i hiS hpi
    omega
  · intro i hi j hj hij hadj
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
    have hjFinal : j < N - m := by
      have hjBound := hS.2.2.2.1 j hjS
      have hjNe : j ≠ N - m := (Finset.mem_erase.mp hj).1
      omega
    have hadjS : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
      intro k hk hbetween
      refine hadj k (Finset.mem_erase.mpr ⟨by omega, hk⟩) hbetween
    have hover := hS.2.2.2.2 i hiS j hjS hij hadjS
    omega

/-- In an acyclic bounded mixed system, one physical start determines the
complete mixed mark, not just its projected start. -/
theorem acyclic_mixed_mark_unique_start
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    {x y : MixedMark B} (hx : x ∈ M) (hy : y ∈ M)
    (hstart : x.2 = y.2) : x = y := by
  have hpattern : x.1 = y.1 :=
    acyclic_mixed_same_start_pattern_eq M hbound hirr hx hy hstart
  exact Prod.ext hpattern hstart

/-- Under same-start uniqueness, erasing one mixed mark is exactly erasing its
physical start from the projected selected-start set. -/
theorem mixedSelectedStarts_erase
    {m n : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    (hirr : ∀ p : Fin n, ¬ MixedWindowPosetLess M p p)
    (z : MixedMark B) (hzM : z ∈ M) :
    mixedSelectedStarts (M.erase z) =
      (mixedSelectedStarts M).erase z.2 := by
  have hunique : ∀ x y : MixedMark B, x ∈ M → y ∈ M →
      x.2 = y.2 → x = y :=
    fun x y hx hy hstart =>
      acyclic_mixed_mark_unique_start M hbound hirr hx hy hstart
  ext i
  constructor
  · intro hi
    simp only [mixedSelectedStarts, Finset.mem_image] at hi
    rcases hi with ⟨y, hy, rfl⟩
    have hyNe : y ≠ z := (Finset.mem_erase.mp hy).1
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hi
      exact hyNe (hunique y z (Finset.mem_erase.mp hy).2 hzM hi)
    · exact Finset.mem_image.mpr ⟨y, (Finset.mem_erase.mp hy).2, rfl⟩
  · intro hi
    simp only [mixedSelectedStarts, Finset.mem_erase, Finset.mem_image] at hi
    rcases hi with ⟨hi, hiS⟩
    rcases hiS with ⟨y, hyM, rfl⟩
    have hyz : y ≠ z := by
      intro hyz
      subst hyz
      exact hi rfl
    exact Finset.mem_image.mpr
      ⟨y, Finset.mem_erase.mpr ⟨hyz, hyM⟩, rfl⟩

/-- Acyclicity can be restricted to a shorter physical range when every mark
still fits in that range.  The proof maps positions by their literal values. -/
theorem mixedWindowPosetLess_irrefl_cast_le
    {m n N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hnN : n ≤ N) (hirr : ∀ q : Fin N, ¬ MixedWindowPosetLess M q q)
    (p : Fin n) : ¬ MixedWindowPosetLess M p p := by
  let c : Fin n → Fin N := fun a =>
    ⟨a.val, Nat.lt_of_lt_of_le a.isLt hnN⟩
  have hstep : ∀ a b : Fin n,
      MixedWindowChainLess M a b →
      MixedWindowChainLess M (c a) (c b) := by
    intro a b hab
    rcases hab with ⟨z, hz, u, v, ha, hb, hlt⟩
    exact ⟨z, hz, u, v, by simpa [c] using ha,
      by simpa [c] using hb, hlt⟩
  intro hp
  have hcast : ∀ q : Fin n, MixedWindowPosetLess M p q →
      MixedWindowPosetLess M (c p) (c q) := by
    intro q hq
    induction hq with
    | single h =>
        exact Relation.TransGen.single (hstep _ _ h)
    | tail _ hchain ih =>
        exact Relation.TransGen.trans ih
          (Relation.TransGen.single (hstep _ _ hchain))
  exact hirr _ (hcast p hp)

/-- Deleting the final mixed mark gives the literal predecessor cluster.  The
statement retains the shorter length, start-cluster condition, acyclicity, and
bounds needed by the first-failed-extension induction. -/
theorem mixed_cluster_erase_final_mark
    {m N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hmN : m < N)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess M p p)
    (hbound : ∀ z ∈ M, z.2 + m ≤ N) :
    ∃ (p : ℕ) (z : MixedMark B), z ∈ M ∧ z.2 = N - m ∧ p < N - m ∧
      (∀ k ∈ mixedSelectedStarts M, p < k → N - m ≤ k) ∧
      ClusterStarts m (p + m) (mixedSelectedStarts (M.erase z)) ∧
      (∀ q : Fin (p + m), ¬ MixedWindowPosetLess (M.erase z) q q) ∧
      ∀ y ∈ M.erase z, y.2 + m ≤ p + m := by
  classical
  rcases Finset.mem_image.mp hS.2.2.1 with ⟨z, hzM, hzstart⟩
  rcases clusterStarts_erase_final hS hmN with
    ⟨p, hpFinal, hpS, hnext, hcluster⟩
  have hstarts : mixedSelectedStarts (M.erase z) =
      (mixedSelectedStarts M).erase (N - m) := by
    rw [mixedSelectedStarts_erase M hbound hirr z hzM, hzstart]
  have hsub : M.erase z ⊆ M := Finset.erase_subset z M
  have hpBound : p + m ≤ N := hS.2.2.2.1 p hpS
  have hirrParent : ∀ q : Fin N,
      ¬ MixedWindowPosetLess (M.erase z) q q := by
    intro q hless
    exact hirr q (mixedWindowPosetLess_mono hsub hless)
  have hirrShort : ∀ q : Fin (p + m),
      ¬ MixedWindowPosetLess (M.erase z) q q :=
    mixedWindowPosetLess_irrefl_cast_le (M.erase z) hpBound hirrParent
  refine ⟨p, z, hzM, hzstart, hpFinal, hnext, ?_, hirrShort, ?_⟩
  · rw [hstarts]
    exact hcluster
  · intro y hy
    have hyM : y ∈ M := hsub hy
    have hyBound := hbound y hyM
    have hyStartM : y.2 ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨y, hyM, rfl⟩
    have hyStartErase : y.2 ∈ (mixedSelectedStarts M).erase (N - m) :=
      Finset.mem_erase.mpr ⟨by
        intro hyfinal
        exact (Finset.mem_erase.mp hy).1 (by
          have : y = z := acyclic_mixed_mark_unique_start M hbound hirr
            hyM hzM (by rw [hyfinal, hzstart])
          exact this), hyStartM⟩
    have hyNe : y.2 ≠ N - m :=
      (Finset.mem_erase.mp hyStartErase).1
    have hyLeBound : y.2 ≤ N - m := by omega
    have hyLeFinal : y.2 < N - m := by omega
    have hyp : y.2 ≤ p := by
      by_contra hypNat
      have hpy : p < y.2 := by omega
      have hfinal := hnext y.2 hyStartM hpy
      omega
    omega

end

section

/-! ### Occupied gaps of a final window -/

/-- A path that starts in the old physical interval and ends outside it must
cross through an old position from which the final window relation continues to
the new endpoint.  No replacement or predecessor-chain hypothesis is used. -/
theorem transGen_cross_from_old {α : Type*}
    (R N : α → α → Prop) (Old : α → Prop)
    (hRold : ∀ {a b}, R a b → Old a ∧ Old b)
    (hNtrans : IsTrans α N)
    {x y : α}
    (h : Relation.TransGen (fun a b => R a b ∨ N a b) x y)
    (hx : Old x) :
    ¬ Old y → ∃ s, Old s ∧
      Relation.ReflTransGen (fun a b => R a b ∨ N a b) x s ∧ N s y := by
  induction h with
  | single hxy =>
      rcases hxy with hR | hN
      · exact fun hy => (hy (hRold hR).2).elim
      · exact fun _ => ⟨x, hx, Relation.ReflTransGen.refl, hN⟩
  | @tail y z hxy hyz ih =>
      by_cases hyOld : Old y
      · intro hy
        rcases hyz with hR | hN
        · exact (hy (hRold hR).2).elim
        · exact ⟨y, hyOld, hxy.to_reflTransGen, hN⟩
      · rcases ih hyOld with ⟨s, hs, hxs, hsy⟩
        intro hy
        rcases hyz with hR | hN
        · exact (hyOld (hRold hR).1).elim
        · exact ⟨s, hs, hxs, hNtrans.trans _ _ _ hsy hN⟩

/-- A directed path that starts outside the old carrier and reaches the old
carrier must either remain in the transitive new relation, or expose an old
entry point reached from the new side plus the remaining union path.  This is
the lower-bound dual of `transGen_cross_from_old`; direction is retained. -/
theorem transGen_new_to_old {α : Type*}
    (R N : α → α → Prop) (Old : α → Prop)
    (hRold : ∀ {a b}, R a b → Old a ∧ Old b)
    {x y : α}
    (h : Relation.TransGen (fun a b => R a b ∨ N a b) x y)
    (hx : ¬ Old x) :
    (∃ s, Old s ∧ Relation.TransGen N x s ∧
        Relation.ReflTransGen (fun a b => R a b ∨ N a b) s y) ∨
      Relation.TransGen N x y := by
  induction h with
  | single hxy =>
      rcases hxy with hR | hN
      · exact absurd (hRold hR).1 hx
      · exact Or.inr (Relation.TransGen.single hN)
  | @tail y z hxy hyz ih =>
      rcases ih with ⟨s, hs, hxs, hsy⟩ | hN
      · refine Or.inl ⟨s, hs, hxs, ?_⟩
        exact hsy.tail hyz
      · rcases hyz with hR | hNStep
        · refine Or.inl ⟨y, (hRold hR).1, hN, ?_⟩
          exact Relation.ReflTransGen.single (Or.inl hR)
        · exact Or.inr (hN.tail hNStep)

/-- Mixed form of the physical crossing producer.  Every earlier mark ends by
`oldEnd`; the final window starts before that boundary.  Any strict path from
an old position to a genuinely new position must pass through a position in
the literal overlap and then continue inside the final window. -/
theorem mixedWindowPosetLess_cross_final
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (V : MixedMark B) (hV : V ∈ M)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    {p q : Fin N} (hp : p.val < oldEnd) (hq : oldEnd ≤ q.val)
    (hpath : MixedWindowPosetLess M p q) :
    ∃ s : Fin N, V.2 ≤ s.val ∧ s.val < oldEnd ∧
      Relation.ReflTransGen (MixedWindowChainLess M) p s ∧
      SingleWindowLess V.1.1 V.2 s q := by
  classical
  have hRold : ∀ {a b : Fin N},
      MixedWindowChainLess (M.erase V) a b → a.val < oldEnd ∧ b.val < oldEnd := by
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, _⟩
    have hbound := holdBound z hz
    constructor <;> omega
  have hunion : Relation.TransGen
      (fun a b => MixedWindowChainLess (M.erase V) a b ∨
        SingleWindowLess V.1.1 V.2 a b) p q := by
    apply transGen_map_edges _ hpath
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, hxy⟩
    by_cases hzV : z = V
    · right
      subst z
      exact ⟨x, y, hax, hby, hxy⟩
    · left
      exact ⟨z, Finset.mem_erase.mpr ⟨hzV, hz⟩, x, y, hax, hby, hxy⟩
  rcases transGen_cross_from_old
    (fun a b => MixedWindowChainLess (M.erase V) a b)
    (SingleWindowLess V.1.1 V.2)
    (fun a => a.val < oldEnd) hRold
    ⟨fun _ _ _ hab hcd =>
      singleWindowLess_transitive V.1.1 V.2 hab hcd⟩
    hunion hp (fun h => by omega) with
    ⟨s, hs, hxs, hsy⟩
  have hxsM : Relation.ReflTransGen (MixedWindowChainLess M) p s := by
    apply Relation.ReflTransGen.mono _ p s hxs
    intro a b hab
    rcases hab with hR | hN
    · obtain ⟨z, hz, x, y, hax, hby, hxy⟩ := hR
      exact ⟨z, (Finset.mem_erase.mp hz).2, x, y, hax, hby, hxy⟩
    · rcases hN with ⟨x, y, hax, hby, hxy⟩
      exact ⟨V, hV, x, y, hax, hby, hxy⟩
  rcases hsy with ⟨a, b, hsa, hqb, hab⟩
  exact ⟨s, by omega, hs, hxsM, ⟨a, b, hsa, hqb, hab⟩⟩

/-- Mixed form of the lower-bound crossing producer.  A strict path from a
genuinely new position to an old position must enter the old carrier through a
literal final-window overlap point; the remaining path is retained explicitly. -/
theorem mixedWindowPosetLess_cross_final_fromNew
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (V : MixedMark B) (hV : V ∈ M)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    (_hoverlap : V.2 < oldEnd)
    {u p : Fin N} (hnew : oldEnd ≤ u.val) (hpOld : p.val < oldEnd)
    (hpath : MixedWindowPosetLess M u p) :
    ∃ s : Fin N, V.2 ≤ s.val ∧ s.val < oldEnd ∧
      SingleWindowLess V.1.1 V.2 u s ∧
      Relation.ReflTransGen (MixedWindowChainLess M) s p := by
  classical
  have hRold : ∀ {a b : Fin N},
      MixedWindowChainLess (M.erase V) a b → a.val < oldEnd ∧ b.val < oldEnd := by
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, _⟩
    have hbound := holdBound z hz
    constructor <;> omega
  have hunion : Relation.TransGen
      (fun a b => MixedWindowChainLess (M.erase V) a b ∨
        SingleWindowLess V.1.1 V.2 a b) u p := by
    apply transGen_map_edges _ hpath
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, hxy⟩
    by_cases hzV : z = V
    · right
      subst z
      exact ⟨x, y, hax, hby, hxy⟩
    · left
      exact ⟨z, Finset.mem_erase.mpr ⟨hzV, hz⟩, x, y, hax, hby, hxy⟩
  rcases transGen_new_to_old
    (fun a b => MixedWindowChainLess (M.erase V) a b)
    (SingleWindowLess V.1.1 V.2)
    (fun a => a.val < oldEnd) hRold hunion (by omega) with
    ⟨s, hs, hus, hsp⟩ | hN
  · have hsingle : SingleWindowLess V.1.1 V.2 u s :=
      singleWindowLess_transGen_collapse V.1.1 V.2 hus
    have hspM : Relation.ReflTransGen (MixedWindowChainLess M) s p := by
      apply Relation.ReflTransGen.mono _ s p hsp
      intro a b hab
      rcases hab with hR | hNStep
      · obtain ⟨z, hz, x, y, hax, hby, hxy⟩ := hR
        exact ⟨z, (Finset.mem_erase.mp hz).2, x, y, hax, hby, hxy⟩
      · rcases hNStep with ⟨x, y, hax, hby, hxy⟩
        exact ⟨V, hV, x, y, hax, hby, hxy⟩
    rcases hsingle with ⟨a, b, hua, hsb, hab⟩
    exact ⟨s, by omega, hs, ⟨a, b, hua, hsb, hab⟩, hspM⟩
  · have hsingle : SingleWindowLess V.1.1 V.2 u p :=
      singleWindowLess_transGen_collapse V.1.1 V.2 hN
    rcases hsingle with ⟨a, b, hua, hpb, hab⟩
    exact ⟨p, by omega, hpOld, ⟨a, b, hua, hpb, hab⟩,
      Relation.ReflTransGen.refl⟩

/-- Two positions are consecutive values in the window represented by `z`.
The bounds retain their actual physical coordinates and pattern offsets. -/
def MixedWindowConsecutivePair {m N : ℕ} {B : Finset (Pattern m)}
    (z : MixedMark B) (u v : Fin N) : Prop :=
  ∃ a b : Fin m,
    u.val = z.2 + a.val ∧ v.val = z.2 + b.val ∧
      z.1.1 a < z.1.1 b ∧
      ∀ c : Fin m, ¬ (z.1.1 a < z.1.1 c ∧ z.1.1 c < z.1.1 b)

/-- An older physical position occupies an internal final-window gap. -/
def MixedOccupiedFinalGap {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (z : MixedMark B)
    (p u v : Fin N) : Prop :=
  p.val < z.2 ∧
    MixedWindowPosetLess M u p ∧ MixedWindowPosetLess M p v ∧
    MixedWindowConsecutivePair z u v

/-- The upper bound of an occupied gap in the final window cannot be genuinely
new: otherwise the old position reaches it through an overlap point whose
final-window rank is at most the lower bound, creating a literal cycle.  This
is the right-hand half of the manuscript's shared-bounds argument. -/
theorem mixed_occupiedFinalGap_upper_not_new
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (V : MixedMark B) (hV : V ∈ M)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    (hoverlap : V.2 < oldEnd)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {p u v : Fin N} (hgap : MixedOccupiedFinalGap M V p u v)
    (hnew : oldEnd ≤ v.val) : False := by
  rcases hgap with ⟨hpOutside, hup, hpv, a, b, hu, hv, hvu, hvnone⟩
  rcases mixedWindowPosetLess_cross_final M V hV holdBound
    (by omega) hnew hpv with
    ⟨s, hsStart, hsOld, hxs, c, d, hsc, hvd, hcd⟩
  have hbd : b = d := Fin.ext (by omega)
  subst b
  have hca : V.1.1 c ≤ V.1.1 a := by
    rcases lt_or_ge (V.1.1 a) (V.1.1 c) with hac | hac
    · exact (hvnone c ⟨hac, hcd⟩).elim
    · exact hac
  by_cases hcad : c = a
  · subst c
    have hsu : s = u := Fin.ext (by omega)
    subst s
    have hpuNe : p ≠ u := by
      intro heq
      subst heq
      exact hirr p hup
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hxs
    rcases hxs with heq | htrans
    · exact hpuNe heq.symm
    · exact hirr p (htrans.trans hup)
  · have hlt : V.1.1 c < V.1.1 a :=
      lt_of_le_of_ne hca
        (fun h => hcad (V.1.1.injective h))
    have hsu : MixedWindowPosetLess M s u :=
      Relation.TransGen.single ⟨V, hV, c, a, hsc, hu, hlt⟩
    have hsp : MixedWindowPosetLess M s p :=
      hsu.trans hup
    have hpsNe : p ≠ s := by
      intro heq
      subst heq
      exact hirr p hsp
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hxs
    rcases hxs with heq | htrans
    · exact hpsNe heq.symm
    · exact hirr p (htrans.trans hsp)

/-- The lower bound of an occupied gap in the final window also cannot be
genuinely new.  A new-to-old path enters the overlap at a position `s`; the
final-window order forces `s` outside the open neighbor gap.  If it lies below
`u`, the final edge runs both ways; if it lies at or above `v`, the old path
back to `p` closes the corresponding cycle.  This is the left-hand half of the
manuscript's shared-bounds argument. -/
theorem mixed_occupiedFinalGap_lower_not_new
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (V : MixedMark B) (hV : V ∈ M)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    (hoverlap : V.2 < oldEnd)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {p u v : Fin N} (hgap : MixedOccupiedFinalGap M V p u v)
    (hnew : oldEnd ≤ u.val) : False := by
  rcases hgap with ⟨hpOutside, hup, hpv, a, b, hu, hv, hvu, hvnone⟩
  rcases mixedWindowPosetLess_cross_final_fromNew M V hV holdBound hoverlap
    hnew (by omega) hup with
    ⟨s, hsStart, hsOld, hsc, hsp⟩
  rcases hsc with ⟨c, d, huc, hsd, hcd⟩
  have hca : c = a := Fin.ext (by omega)
  subst c
  rcases lt_trichotomy (V.1.1 d) (V.1.1 b) with hdb | hdb | hbd
  · exact hvnone d ⟨hcd, hdb⟩
  · have hdbEq : d = b := V.1.1.injective hdb
    have hsuVal : s.val = v.val := by omega
    have hsv : s = v := Fin.ext hsuVal
    subst hsv
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hsp
    rcases hsp with heq | htrans
    · exact hirr p (by subst heq; exact hpv)
    · exact hirr p (hpv.trans htrans)
  · have hvs : MixedWindowPosetLess M v s :=
        Relation.TransGen.single ⟨V, hV, b, d, hv, hsd, hbd⟩
    rw [Relation.reflTransGen_iff_eq_or_transGen] at hsp
    rcases hsp with heq | htrans
    · subst heq
      exact hirr p (hpv.trans hvs)
    · exact hirr s (htrans.trans (hpv.trans hvs))

/-- A selected mixed window physically contains a literal carrier position. -/
def MixedWindowContains {m N : ℕ} {B : Finset (Pattern m)}
    (z : MixedMark B) (q : Fin N) : Prop :=
  ∃ a : Fin m, q.val = z.2 + a.val

/-- Both bounds of an occupied final-window gap are shared with the literal
preceding window.  The upper- and lower-bound producers exclude genuinely new
bounds; the final-window coordinates and the ordered equal-length starts then
put both physical positions in the preceding window as well. -/
theorem mixed_occupiedFinalGap_bounds_shared_predecessor
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (U V : MixedMark B)
    (hV : V ∈ M) (_hU : U ∈ M.erase V)
    (holdEq : oldEnd = U.2 + m)
    (hstartOrder : U.2 ≤ V.2)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    (hoverlap : V.2 < oldEnd)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {p u v : Fin N} (hgap : MixedOccupiedFinalGap M V p u v) :
    MixedWindowContains U u ∧ MixedWindowContains U v := by
  have huOld : ¬ oldEnd ≤ u.val := fun hnew =>
    mixed_occupiedFinalGap_lower_not_new M V hV holdBound hoverlap hirr
      hgap hnew
  have hvOld : ¬ oldEnd ≤ v.val := fun hnew =>
    mixed_occupiedFinalGap_upper_not_new M V hV holdBound hoverlap hirr
      hgap hnew
  rcases hgap with ⟨-, -, -, a, b, huV, hvV, -, -⟩
  have huLt : u.val < oldEnd := by omega
  have hvLt : v.val < oldEnd := by omega
  have huOffset : u.val - U.2 < m := by omega
  have hvOffset : v.val - U.2 < m := by omega
  have huEq : u.val = U.2 + (u.val - U.2) := by omega
  have hvEq : v.val = U.2 + (v.val - U.2) := by omega
  constructor
  · exact ⟨⟨u.val - U.2, huOffset⟩, huEq⟩
  · exact ⟨⟨v.val - U.2, hvOffset⟩, hvEq⟩

/-- A comparison imposed by the final window between two positions that also
lie in the preceding equal-length window is already a generator of that
preceding window.  Acyclicity excludes the reverse orientation; no abstract
overlap quotient or relabelling is introduced. -/
theorem mixedSingleWindowLess_shared_replaced
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (U V : MixedMark B)
    (hV : V ∈ M) (hU : U ∈ M.erase V)
    (holdEq : oldEnd = U.2 + m)
    (hstartOrder : U.2 ≤ V.2)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {p q : Fin N} (hpOld : p.val < oldEnd) (hqOld : q.val < oldEnd)
    (hpq : SingleWindowLess V.1.1 V.2 p q) :
    Relation.TransGen (MixedWindowChainLess (M.erase V)) p q := by
  rcases hpq with ⟨a, b, hpV, hqV, hlt⟩
  have hpStart : U.2 ≤ p.val := by omega
  have hqStart : U.2 ≤ q.val := by omega
  have hpOffset : p.val - U.2 < m := by omega
  have hqOffset : q.val - U.2 < m := by omega
  let oldP : Fin m := ⟨p.val - U.2, hpOffset⟩
  let oldQ : Fin m := ⟨q.val - U.2, hqOffset⟩
  rcases lt_trichotomy (U.1.1 oldP) (U.1.1 oldQ) with hltU | heqU | hgtU
  · exact Relation.TransGen.single
      ⟨U, hU, oldP, oldQ,
        by simp only [oldP]; omega,
        by simp only [oldQ]; omega, hltU⟩
  · have holdPQ : oldP = oldQ := U.1.1.injective heqU
    have hvals := congrArg Fin.val holdPQ
    simp only [oldP, oldQ] at hvals
    have hpqVal : p.val = q.val := by omega
    have habVal : a.val = b.val := by omega
    have hab : a = b := Fin.ext (by omega)
    exact absurd (congrArg V.1.1 hab) (by omega)
  · have hreverse : MixedWindowPosetLess M q p :=
      have hUM : U ∈ M := (Finset.mem_erase.mp hU).2
      Relation.TransGen.single
        ⟨U, hUM, oldQ, oldP,
          by simp only [oldQ]; omega,
          by simp only [oldP]; omega, hgtU⟩
    have hforward : MixedWindowPosetLess M p q :=
      Relation.TransGen.single ⟨V, hV, a, b, hpV, hqV, hlt⟩
    exact (hirr p (hforward.trans hreverse)).elim

/-- Any strict path between two positions in the predecessor's physical range
is retained after deleting the final mark.  Maximal final-window excursions
between old positions are replaced by the preceding window's literal edges. -/
theorem mixedWindowPosetLess_old_to_old_eraseFinal
    {m N oldEnd : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (U V : MixedMark B)
    (hV : V ∈ M) (hU : U ∈ M.erase V)
    (holdEq : oldEnd = U.2 + m)
    (hstartOrder : U.2 ≤ V.2)
    (holdBound : ∀ y ∈ M.erase V, y.2 + m ≤ oldEnd)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {p q : Fin N} (hpOld : p.val < oldEnd) (hqOld : q.val < oldEnd)
    (hpath : MixedWindowPosetLess M p q) :
    MixedWindowPosetLess (M.erase V) p q := by
  classical
  have hRold : ∀ {a b : Fin N},
      MixedWindowChainLess (M.erase V) a b →
      a.val < oldEnd ∧ b.val < oldEnd := by
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, _⟩
    have hbound := holdBound z hz
    constructor <;> omega
  have hunion : Relation.TransGen
      (fun a b =>
        MixedWindowChainLess (M.erase V) a b ∨
          SingleWindowLess V.1.1 V.2 a b) p q := by
    apply transGen_map_edges _ hpath
    intro a b hab
    rcases hab with ⟨z, hz, x, y, hax, hby, hxy⟩
    by_cases hzV : z = V
    · right
      subst z
      exact ⟨x, y, hax, hby, hxy⟩
    · left
      exact ⟨z, Finset.mem_erase.mpr ⟨hzV, hz⟩, x, y, hax, hby, hxy⟩
  exact (transGen_adjoin_from_old
    (fun a b => MixedWindowChainLess (M.erase V) a b)
    (SingleWindowLess V.1.1 V.2)
    (fun a => a.val < oldEnd) hRold
    (singleWindowLess_transitive V.1.1 V.2)
    (fun {a b} ha hb hab =>
      mixedSingleWindowLess_shared_replaced M U V hV hU holdEq hstartOrder
        hirr ha hb hab)
    hunion hpOld).1 hqOld

/-- An earlier window is the manuscript's occupied-gap witness: it contains
both bounds and a position strictly between them in its own induced order. -/
def MixedWindowGapWitness {m N : ℕ} {B : Finset (Pattern m)}
    (R : MixedMark B) (u v : Fin N) : Prop :=
  ∃ a b c : Fin m,
    u.val = R.2 + a.val ∧ v.val = R.2 + b.val ∧
      R.1.1 a < R.1.1 c ∧ R.1.1 c < R.1.1 b ∧
      R.2 + c.val < N

/-- If a position physically contained in one window is between two other
contained positions in the full acyclic relation, then it is between them in
that window's own induced order.  A reverse window edge would immediately
close a cycle with the given full path. -/
theorem mixed_contained_position_between_full
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (R : MixedMark B) (hR : R ∈ M)
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    {u v p : Fin N}
    (hu : MixedWindowContains R u) (hv : MixedWindowContains R v)
    (hp : MixedWindowContains R p)
    (hup : MixedWindowPosetLess M u p)
    (hpv : MixedWindowPosetLess M p v) :
    MixedWindowGapWitness R u v := by
  rcases hu with ⟨a, hua⟩
  rcases hv with ⟨b, hvb⟩
  rcases hp with ⟨c, hpc⟩
  have haLt : a.val < m := a.isLt
  have hbLt : b.val < m := b.isLt
  have hcLt : c.val < m := c.isLt
  have hac : R.1.1 a < R.1.1 c := by
    rcases lt_trichotomy (R.1.1 a) (R.1.1 c) with hac | heq | hca
    · exact hac
    · have hcaEq : c = a := R.1.1.injective heq.symm
      have hval := congrArg Fin.val hcaEq

      have hpa : p.val = u.val := by omega
      have hpu : p = u := Fin.ext hpa
      subst hpu
      exact (hirr p hup).elim
    · have hpu : MixedWindowPosetLess M p u :=
        Relation.TransGen.single ⟨R, hR, c, a, hpc, hua, hca⟩
      exact (hirr p (hpu.trans hup)).elim
  have hcb : R.1.1 c < R.1.1 b := by
    rcases lt_trichotomy (R.1.1 c) (R.1.1 b) with hcb | heq | hbc
    · exact hcb
    · have hbcEq : b = c := R.1.1.injective heq.symm
      have hval := congrArg Fin.val hbcEq

      have hvq : v.val = p.val := by omega
      have hvp : v = p := Fin.ext hvq
      subst hvp
      exact (hirr v hpv).elim
    · have hvq : MixedWindowPosetLess M v p :=
        Relation.TransGen.single ⟨R, hR, b, c, hvb, hpc, hbc⟩
      exact (hirr p (hpv.trans hvq)).elim
  exact ⟨a, b, c, hua, hvb, hac, hcb, by omega⟩

/-- Every edge generated by marks bounded by `n` stays in the shorter literal
carrier.  This is the physical-position transport used to restrict a mixed
relation without relabelling or quotienting positions. -/
theorem mixedWindowChainLess_bounded
    {m n N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n) {p q : Fin N}
    (hedge : MixedWindowChainLess M p q) :
    p.val < n ∧ q.val < n := by
  rcases hedge with ⟨z, hz, a, b, hp, hq, _⟩
  have ha : a.val < m := a.isLt
  have hb : b.val < m := b.isLt
  have hpBound : p.val < z.2 + m := by omega
  have hqBound : q.val < z.2 + m := by omega
  have hzM := hbound z hz
  exact ⟨by omega, by omega⟩

/-- Restrict a strict mixed relation to the shorter physical carrier when all
participating marks are bounded there.  Both endpoint and intermediate edge
positions are preserved by their literal values. -/
theorem mixedWindowPosetLess_restrictCarrier
    {m n N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hbound : ∀ z ∈ M, z.2 + m ≤ n)
    {p q : Fin N} (hp : p.val < n) (hq : q.val < n)
    (hless : MixedWindowPosetLess M p q) :
    MixedWindowPosetLess M
      (⟨p.val, hp⟩ : Fin n) (⟨q.val, hq⟩ : Fin n) := by
  induction hless with
  | single hedge =>
      have hb := mixedWindowChainLess_bounded M hbound hedge
      exact Relation.TransGen.single
        (by
          rcases hedge with ⟨z, hz, a, b, hpz, hqz, hord⟩
          exact ⟨z, hz, a, b, hpz, hqz, hord⟩)
  | @tail r s hpath hstep hpathIH =>
      have hrb := mixedWindowChainLess_bounded M hbound hstep
      exact Relation.TransGen.trans
        (hpathIH hrb.1)
        (Relation.TransGen.single
          (by
            rcases hstep with ⟨z, hz, a, b, hrz, hsz, hord⟩
            exact ⟨z, hz, a, b, hrz, hsz, hord⟩))

/-- Enlarging the ambient carrier by adding only unused physical positions
preserves every literal mixed comparison. -/
theorem mixedWindowPosetLess_castCarrier_le
    {m n N : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hnN : n ≤ N) {p q : Fin n}
    (hless : MixedWindowPosetLess M p q) :
    MixedWindowPosetLess M
      (⟨p.val, Nat.lt_of_lt_of_le p.isLt hnN⟩ : Fin N)
      (⟨q.val, Nat.lt_of_lt_of_le q.isLt hnN⟩ : Fin N) := by
  induction hless with
  | single hedge =>
      exact Relation.TransGen.single
        (by
          rcases hedge with ⟨z, hz, a, b, hp, hq, hord⟩
          exact ⟨z, hz, a, b, hp, hq, hord⟩)
  | @tail r s hpath hstep hpathIH =>
      exact Relation.TransGen.trans hpathIH
        (Relation.TransGen.single
          (by
            rcases hstep with ⟨z, hz, a, b, hr, hs, hord⟩
            exact ⟨z, hz, a, b, hr, hs, hord⟩))

/-- Manuscript invariant for an occupied gap in a chain cluster.  If an older
physical position lies between consecutive values of the final window, then an
earlier selected window literally contains both bounds and an interior value.
The proof follows the paper's induction: first ask whether the immediate
predecessor window is already the witness; otherwise the bounds are consecutive
there and the predecessor cluster supplies the older witness. -/
theorem mixed_chain_occupiedGap_witness
    {m : ℕ} (N : ℕ) {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (hirr : ∀ x : Fin N, ¬ MixedWindowPosetLess M x x)
    (V : MixedMark B) (hV : V ∈ M) (hVfinal : V.2 = N - m)
    (p u v : Fin N)
    (hgap : MixedOccupiedFinalGap M V p u v) :
    ∃ R : MixedMark B,
      R ∈ M.erase V ∧ MixedWindowGapWitness R u v := by
  induction N using Nat.strong_induction_on generalizing M V with
  | h N ih =>
  rcases Nat.lt_or_ge m N with hmN | hmN
  · have hbound : ∀ z ∈ M, z.2 + m ≤ N := by
      intro z hz
      exact hS.2.2.2.1 z.2 (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    rcases mixed_cluster_erase_final_mark M hmN hS hirr hbound with
      ⟨q, z, hzM, hzstart, hqPred, hnext, hcluster, hirrErase, hboundErase⟩
    have hzV : z = V := acyclic_mixed_mark_unique_start M hbound hirr
      hzM hV (by rw [hzstart, hVfinal])
    rw [hzV] at hzM hzstart hcluster hirrErase hboundErase
    have hfinalStart : q + m - m ∈ mixedSelectedStarts (M.erase V) :=
      hcluster.2.2.1
    rcases Finset.mem_image.mp hfinalStart with ⟨U, hUerase, hUstart⟩
    have hUq : U.2 = q := by omega
    have hqPre : q < V.2 := by omega
    have hUM : U ∈ M := (Finset.mem_erase.mp hUerase).2
    have holdEq : q + m = U.2 + m := by omega
    have hstartOrder : U.2 ≤ V.2 := by
      rw [hUq]
      exact Nat.le_of_lt hqPre
    have hqStartM : q ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨U, hUM, hUq⟩
    have hVStartM : V.2 ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨V, hV, rfl⟩
    have hadjacent : ∀ k ∈ mixedSelectedStarts M, ¬ (q < k ∧ k < V.2) := by
      intro k hk hbetween
      rcases Finset.mem_image.mp hk with ⟨Y, hYM, hkY⟩
      by_cases hYV : Y = V
      · subst hYV
        rw [hVfinal] at hkY
        omega
      · have hYerase : Y ∈ M.erase V := Finset.mem_erase.mpr ⟨hYV, hYM⟩
        have hkErase : Y.2 ∈ mixedSelectedStarts (M.erase V) :=
          Finset.mem_image.mpr ⟨Y, hYerase, rfl⟩
        have hkBound := hcluster.2.2.2.1 Y.2 hkErase
        omega
    have hoverlap : V.2 < q + m :=
      hS.2.2.2.2 q hqStartM V.2 hVStartM hqPre hadjacent
    have hboundPred : ∀ y ∈ M.erase V, y.2 + m ≤ q + m := by
      intro y hy
      have hybound := hboundErase y hy
      omega
    rcases mixed_occupiedFinalGap_bounds_shared_predecessor M U V hV hUerase
      holdEq hstartOrder hboundPred hoverlap hirr hgap with
      ⟨⟨a, hua⟩, ⟨b, hvb⟩⟩
    by_cases hDirect : MixedWindowGapWitness U u v
    · exact ⟨U, hUerase, hDirect⟩
    · have hpOutsideU : p.val < U.2 := by
        by_contra hpGe
        have hpLe : U.2 ≤ p.val := by omega
        have hpV : p.val < V.2 := hgap.1
        have hpWindow : p.val < q + m := Nat.lt_trans hpV hoverlap
        have hpOffset : p.val - U.2 < m := by omega
        have hpEq : p.val = U.2 + (p.val - U.2) := by omega
        have hpU : MixedWindowContains U p := ⟨⟨p.val - U.2, hpOffset⟩, hpEq⟩
        exact hDirect (mixed_contained_position_between_full M U hUM hirr
          ⟨a, hua⟩ ⟨b, hvb⟩ hpU hgap.2.1 hgap.2.2.1)
      have huOld : u.val < q + m := by omega
      have hvOld : v.val < q + m := by omega
      have hpOld : p.val < q + m := by omega
      have hupOld : MixedWindowPosetLess (M.erase V) u p :=
        mixedWindowPosetLess_old_to_old_eraseFinal M U V hV hUerase holdEq
          hstartOrder hboundPred hirr huOld hpOld hgap.2.1
      have hpvOld : MixedWindowPosetLess (M.erase V) p v :=
        mixedWindowPosetLess_old_to_old_eraseFinal M U V hV hUerase holdEq
          hstartOrder hboundPred hirr hpOld hvOld hgap.2.2.1
      have hUab : U.1.1 a < U.1.1 b := by
        rcases lt_trichotomy (U.1.1 a) (U.1.1 b) with hab | heq | hba
        · exact hab
        · have hbaEq : b = a := U.1.1.injective heq.symm
          have hval := congrArg Fin.val hbaEq

          have huvVal : u.val = v.val := by omega
          have huv : u = v := Fin.ext huvVal
          subst huv
          exact (hirr u (hgap.2.1.trans hgap.2.2.1)).elim
        · have hvu : MixedWindowPosetLess M v u :=
            Relation.TransGen.single ⟨U, hUM, b, a, hvb, hua, hba⟩
          exact (hirr u ((hgap.2.1.trans hgap.2.2.1).trans hvu)).elim
      have hconsecutive : ∀ c : Fin m,
          ¬ (U.1.1 a < U.1.1 c ∧ U.1.1 c < U.1.1 b) := by
        intro c hmid
        exact hDirect ⟨a, b, c, hua, hvb, hmid.1, hmid.2, by omega⟩
      have hupCast : MixedWindowPosetLess (M.erase V)
          (⟨u.val, huOld⟩ : Fin (q + m)) (⟨p.val, hpOld⟩ : Fin (q + m)) :=
        mixedWindowPosetLess_restrictCarrier (M.erase V) hboundPred
          huOld hpOld hupOld
      have hpvCast : MixedWindowPosetLess (M.erase V)
          (⟨p.val, hpOld⟩ : Fin (q + m)) (⟨v.val, hvOld⟩ : Fin (q + m)) :=
        mixedWindowPosetLess_restrictCarrier (M.erase V) hboundPred
          hpOld hvOld hpvOld
      have hgapCast : MixedOccupiedFinalGap (M.erase V) U
          (⟨p.val, hpOld⟩ : Fin (q + m))
          (⟨u.val, huOld⟩ : Fin (q + m))
          (⟨v.val, hvOld⟩ : Fin (q + m)) :=
        ⟨hpOutsideU, hupCast, hpvCast, ⟨a, b, hua, hvb, hUab, hconsecutive⟩⟩
      have hsmall : q + m < N := by omega
      have hUfinal : U.2 = (q + m) - m := by omega
      rcases ih (q + m) hsmall (M.erase V) hcluster hirrErase U hUerase
        hUfinal _ _ _ hgapCast with ⟨R, hR, hWitness⟩
      refine ⟨R, (Finset.mem_erase.mp hR).2, ?_⟩
      rcases hWitness with ⟨x, y, c, hux, hvx, hxy, hyc, hbound⟩
      have hboundN : R.2 + c.val < N := by omega
      exact ⟨x, y, c, hux, hvx, hxy, hyc, hboundN⟩
  · have hmle : m ≤ N := hS.1
    have hNm : N = m := by omega
    have hstartM : V.2 ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨V, hV, rfl⟩
    rw [hNm] at hVfinal
    have hzero : V.2 = 0 := by simpa using hVfinal
    have houtside : p.val < V.2 := hgap.1
    rw [hzero] at houtside
    exact (Nat.not_lt_zero _ houtside).elim

/-- Base case of the occupied-gap induction.  A one-window cluster has no
position outside its final (indeed only) window, so no internal gap can be
occupied. -/
theorem mixed_singleWindow_no_occupiedFinalGap
    {m N : ℕ} {B : Finset (Pattern m)} {M : Finset (MixedMark B)}
    {z : MixedMark B} (hM : M = {z})
    (hS : ClusterStarts m N (mixedSelectedStarts M)) :
    ∀ p u v : Fin N, ¬ MixedOccupiedFinalGap M z p u v := by
  intro p u v hgap
  have hstarts : mixedSelectedStarts M = {z.2} := by
    rw [hM]
    simp [mixedSelectedStarts]
  have hzero : z.2 ∈ mixedSelectedStarts M := by
    rw [hstarts]
    simp
  have hzeroMember : (0:ℕ) ∈ mixedSelectedStarts M := hS.2.1
  rw [hstarts] at hzeroMember
  simp only [Finset.mem_singleton] at hzeroMember
  have houtside : p.val < z.2 := hgap.1
  omega

end

section

/-! ### The first extension that fails to be a chain -/

/-- Reduce the first failed extension to an occupied gap in the preceding
final window.  The selected bounds are literal physical positions of `V`, and
the same bounds also surround `y` in the adjacent two-window system. -/
theorem mixed_pairCriterion_firstFailedGap
    {m N L : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (T V : MixedMark B)
    (hT : T ∈ M) (hTfinal : T.2 = N - m)
    (hV : V ∈ M.erase T) (hVpred : V.2 = L - m)
    (hcluster : ClusterStarts m L (mixedSelectedStarts (M.erase T)))
    (hboundPred : ∀ z ∈ M.erase T, z.2 + m ≤ L)
    (hchainPred : ∀ p q : Fin N,
      p.val < L →
      q.val < L →
      p ≠ q →
        MixedWindowPosetLess (M.erase T) p q ∨
        MixedWindowPosetLess (M.erase T) q p)
    (x y : Fin N) (hxOld : x.val < V.2) (hyNew : L ≤ y.val)
    (hxy : ¬ MixedWindowPosetLess M x y ∧
      ¬ MixedWindowPosetLess M y x)
    (hTV : V.2 ≤ T.2 ∧ T.2 < V.2 + m)
    (hyT : T.2 ≤ y.val ∧ y.val < T.2 + m)
    (hchainTwo : ∀ q : Fin N, MixedWindowContains V q → q ≠ y →
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) q y ∨
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) y q)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (hLN : L ≤ N) :
    ∃ u v : Fin N,
      MixedOccupiedFinalGap M V x u v ∧
      MixedWindowPosetLess ({V, T} : Finset (MixedMark B)) u y ∧
      MixedWindowPosetLess ({V, T} : Finset (MixedMark B)) y v := by
  classical
  have hmL : m ≤ L := hcluster.1
  have hVL : V.2 + m = L := by omega
  have hboundV : V.2 + m ≤ N := by omega
  have hsub : M.erase T ⊆ M := Finset.erase_subset T M
  have hVM : V ∈ M := (Finset.mem_erase.mp hV).2
  have hsubTwo : ({V, T} : Finset (MixedMark B)) ⊆ M := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (Finset.mem_erase.mp hV).2
    · exact hT
  set pos : Fin m → Fin N := fun i =>
    ⟨V.2 + i.val, by have := hboundV; omega⟩ with hposdef

  have hxClass : ∀ i : Fin m,
      MixedWindowPosetLess M (pos i) x ∨
      MixedWindowPosetLess M x (pos i) := by
    intro i
    have hne : pos i ≠ x := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [hposdef] at hval
      omega
    rcases hchainPred (pos i) x
      (by
        have hi : i.val < m := i.isLt
        simp only [hposdef]
        omega) (by omega) hne with h | h
    · exact Or.inl (mixedWindowPosetLess_mono hsub h)
    · exact Or.inr (mixedWindowPosetLess_mono hsub h)

  have hyClass : ∀ i : Fin m,
      MixedWindowPosetLess M (pos i) y ∨
      MixedWindowPosetLess M y (pos i) :=
    by
      intro i
      have hne : pos i ≠ y := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [hposdef] at hval
        omega
      rcases hchainTwo (pos i) ⟨i, by simp only [hposdef]⟩ hne with h | h
      · exact Or.inl (mixedWindowPosetLess_mono hsubTwo h)
      · exact Or.inr (mixedWindowPosetLess_mono hsubTwo h)

  have hlowerY : ∀ i : Fin m,
      MixedWindowPosetLess M (pos i) x →
      MixedWindowPosetLess M (pos i) y := by
    intro i hi
    rcases hyClass i with h | h
    · exact h
    · exact (hxy.2 (h.trans hi)).elim

  have hlowerX : ∀ i : Fin m,
      MixedWindowPosetLess M (pos i) y →
      MixedWindowPosetLess M (pos i) x := by
    intro i hi
    rcases hxClass i with h | h
    · exact h
    · exact (hxy.1 (h.trans hi)).elim

  have hupperY : ∀ i : Fin m,
      MixedWindowPosetLess M x (pos i) →
      MixedWindowPosetLess M y (pos i) := by
    intro i hi
    rcases hyClass i with h | h
    · exact (hxy.1 (hi.trans h)).elim
    · exact h

  have hupperX : ∀ i : Fin m,
      MixedWindowPosetLess M y (pos i) →
      MixedWindowPosetLess M x (pos i) := by
    intro i hi
    rcases hxClass i with h | h
    · exact (hxy.2 (hi.trans h)).elim
    · exact h

  have hxLast : MixedWindowPosetLess M x (pos (patternLast hm)) := by
    have hxL : x.val < L := by omega
    have hxLastVal : x.val ≠ L - 1 := by omega
    have hxLastShort : MixedWindowPosetLess (M.erase T)
        (⟨x.val, hxL⟩ : Fin L)
        (⟨L - 1, by omega⟩ : Fin L) :=
      mixed_cluster_lastPosition_globalMaximum (M.erase T) hm
        hlast hcluster
        (⟨x.val, hxL⟩ : Fin L) (by simpa using hxLastVal)
    have hcast :=
      mixedWindowPosetLess_castCarrier_le (M.erase T) hLN hxLastShort
    have hxEq : (⟨x.val, Nat.lt_of_lt_of_le hxL hLN⟩ : Fin N) = x :=
      Fin.ext rfl
    have hLastEq : (⟨L - 1, Nat.lt_of_lt_of_le (by omega) hLN⟩ : Fin N) =
        pos (patternLast hm) := by
      apply Fin.ext
      simp only [hposdef, patternLast]
      omega
    rw [hxEq, hLastEq] at hcast
    exact mixedWindowPosetLess_mono hsub hcast

  set a0 : Fin m := ⟨T.2 - V.2, by omega⟩ with ha0def
  have hposa0 : (pos a0).val = T.2 := by
    simp only [hposdef, ha0def]
    omega
  have hyFirst : MixedWindowPosetLess M (pos a0) y := by
    set b : Fin m := ⟨y.val - T.2, by omega⟩ with hbdef
    have hbNe : b ≠ patternFirst hm := by
      intro hb
      have hval := congrArg Fin.val hb
      simp only [hbdef, patternFirst, Fin.val_mk] at hval
      omega
    have hσne : T.1.1 b ≠ T.1.1 (patternFirst hm) := by
      intro hσ
      exact hbNe (T.1.1.injective hσ)
    have hσlt : T.1.1 (patternFirst hm) < T.1.1 b := by
      rw [hfirst T.1] at hσne ⊢
      exact patternFirst_lt_of_ne hm hσne
    exact Relation.TransGen.single
      ⟨T, hT, patternFirst hm, b, hposa0, by
        simp only [hbdef]
        omega, hσlt⟩

  set Lower : Finset (Fin m) :=
    Finset.univ.filter fun i => MixedWindowPosetLess M (pos i) x with hLowerdef
  set Upper : Finset (Fin m) :=
    Finset.univ.filter fun i => MixedWindowPosetLess M x (pos i) with hUpperdef

  have hmemLower : ∀ i : Fin m,
      MixedWindowPosetLess M (pos i) x → i ∈ Lower := by
    intro i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hmemUpper : ∀ i : Fin m,
      MixedWindowPosetLess M x (pos i) → i ∈ Upper := by
    intro i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

  have hLowerNonempty : Lower.Nonempty :=
    ⟨a0, hmemLower a0 (hlowerX a0 hyFirst)⟩
  have hUpperNonempty : Upper.Nonempty :=
    ⟨patternLast hm, hmemUpper _ hxLast⟩

  set lowerVals : Finset (Fin m) := Lower.image V.1.1 with hlowerValsdef
  set upperVals : Finset (Fin m) := Upper.image V.1.1 with hupperValsdef
  have hlowerValsNonempty : lowerVals.Nonempty := by
    rcases hLowerNonempty with ⟨i, hi⟩
    exact ⟨V.1.1 i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hupperValsNonempty : upperVals.Nonempty := by
    rcases hUpperNonempty with ⟨i, hi⟩
    exact ⟨V.1.1 i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

  set q := lowerVals.max' hlowerValsNonempty with hqdef
  set r := upperVals.min' hupperValsNonempty with hrdef
  rcases Finset.mem_image.mp (lowerVals.max'_mem hlowerValsNonempty) with
    ⟨a, haLower, haq⟩
  rcases Finset.mem_image.mp (upperVals.min'_mem hupperValsNonempty) with
    ⟨b, hbUpper, hbr⟩

  have hdisjoint : ∀ i : Fin m, i ∈ Lower → i ∈ Upper → False := by
    intro i hLowerMem hUpperMem
    rw [hLowerdef] at hLowerMem
    rw [hUpperdef] at hUpperMem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hLowerMem hUpperMem
    exact hirr (pos i) (hLowerMem.trans hUpperMem)

  have hcross : ∀ i j : Fin m, i ∈ Lower → j ∈ Upper →
      V.1.1 i < V.1.1 j := by
    intro i j hLowerMem hUpperMem
    have hi := (Finset.mem_filter.mp hLowerMem).2
    have hj := (Finset.mem_filter.mp hUpperMem).2
    rcases lt_trichotomy (V.1.1 i) (V.1.1 j) with h | h | h
    · exact h
    · have hij : i = j := V.1.1.injective h
      exact (hdisjoint i hLowerMem (by rw [hij]; exact hUpperMem)).elim
    · have hreverse : MixedWindowPosetLess M (pos j) (pos i) :=
        Relation.TransGen.single ⟨V, hVM, j, i, by
          simp only [hposdef], by simp only [hposdef], h⟩
      exact (hirr (pos i) (hi.trans (hj.trans hreverse))).elim

  have hqr : q < r := by
    refine lt_of_le_of_ne ?_ ?_
    · exact lowerVals.max'_le _ r
        (by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          exact le_of_lt ((hcross i b hi hbUpper).trans_eq hbr))
    · intro heq
      have hab : a = b :=
        V.1.1.injective (haq.trans (heq.trans hbr.symm))
      rw [← hab] at hbUpper
      exact hdisjoint a haLower hbUpper

  have hnoMiddle : ∀ c : Fin m,
      ¬ (q < V.1.1 c ∧ V.1.1 c < r) := by
    intro c hc
    rcases hxClass c with h | h
    · have hmem : c ∈ Lower := hmemLower c h
      have := Finset.le_max' lowerVals (V.1.1 c)
        (Finset.mem_image.mpr ⟨c, hmem, rfl⟩)
      omega
    · have hmem : c ∈ Upper := hmemUpper c h
      have := upperVals.min'_le (V.1.1 c)
        (Finset.mem_image.mpr ⟨c, hmem, rfl⟩)
      omega

  have haLowerRel : MixedWindowPosetLess M (pos a) x := by
    rw [hLowerdef] at haLower
    simpa using haLower
  have hbUpperRel : MixedWindowPosetLess M x (pos b) := by
    rw [hUpperdef] at hbUpper
    simpa using hbUpper
  have haLowerY : MixedWindowPosetLess M (pos a) y :=
    hlowerY a haLowerRel
  have hbUpperY : MixedWindowPosetLess M y (pos b) :=
    hupperY b hbUpperRel

  have htwoUY : MixedWindowPosetLess
      ({V, T} : Finset (MixedMark B)) (pos a) y := by
    have hne : pos a ≠ y := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [hposdef] at hval
      omega
    rcases hchainTwo (pos a) ⟨a, by simp only [hposdef]⟩ hne with h | h
    · exact h
    · exact (hirr (pos a) (haLowerY.trans
        (mixedWindowPosetLess_mono hsubTwo h))).elim

  have htwoYV : MixedWindowPosetLess
      ({V, T} : Finset (MixedMark B)) y (pos b) := by
    have hne : y ≠ pos b := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [hposdef] at hval
      omega
    rcases hchainTwo (pos b) ⟨b, by simp only [hposdef]⟩ hne.symm with h | h
    · exact (hirr y (hbUpperY.trans
        (mixedWindowPosetLess_mono hsubTwo h))).elim
    · exact h

  have habLt : V.1.1 a < V.1.1 b :=
    haq.trans_lt (hqr.trans_eq hbr.symm)
  have hnoMiddleAB : ∀ c : Fin m,
      ¬ (V.1.1 a < V.1.1 c ∧ V.1.1 c < V.1.1 b) :=
    fun c hc => hnoMiddle c
      ⟨haq.symm.trans_lt hc.1, hc.2.trans_eq hbr⟩

  refine ⟨pos a, pos b, ⟨hxOld, haLowerRel, hbUpperRel, ⟨a, b, by
    simp only [hposdef], by simp only [hposdef], habLt, hnoMiddleAB⟩⟩,
    htwoUY, htwoYV⟩

end

section

/-! ### Intervals between shared positions -/

/-- A rank comparison between the same two physical positions cannot reverse
when both windows belong to the acyclic full mixed carrier. -/
theorem mixed_rank_not_reverse
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A C : MixedMark B)
    (hA : A ∈ M) (hC : C ∈ M)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (p q : Fin N) (ap aq cp cq : Fin m)
    (hpA : p.val = A.2 + ap.val) (hqA : q.val = A.2 + aq.val)
    (hpC : p.val = C.2 + cp.val) (hqC : q.val = C.2 + cq.val)
    (hAord : A.1.1 ap < A.1.1 aq)
    (hCrev : C.1.1 cq < C.1.1 cp) : False := by
  have hforward : MixedWindowPosetLess M p q :=
    Relation.TransGen.single ⟨A, hA, ap, aq, hpA, hqA, hAord⟩
  have hreverse : MixedWindowPosetLess M q p :=
    Relation.TransGen.single ⟨C, hC, cq, cp, hqC, hpC, hCrev⟩
  exact hirr p (hforward.trans hreverse)

/-- Construct literal window membership from physical interval bounds. -/
theorem mixed_windowContains_of_bounds
    {m N : ℕ} {B : Finset (Pattern m)}
    {z : MixedMark B} {q : Fin N}
    (hlower : z.2 ≤ q.val) (hupper : q.val < z.2 + m) :
    MixedWindowContains z q := by
  have hoff : q.val - z.2 < m := by omega
  have heq : q.val = z.2 + (q.val - z.2) := by omega
  exact ⟨⟨q.val - z.2, hoff⟩, heq⟩

/-- A strict path from a predicate-`P` vertex to a non-`P` vertex must pass
through a separator vertex.  The returned separator retains both literal path
halves; this is the finite path form of the manuscript's shared-position
separation argument. -/
theorem transGen_hits_separator_with_paths
    {α : Type*} (rel : α → α → Prop) (P S : α → Prop)
    (hstep : ∀ {a b : α}, rel a b → P a → ¬ S b → P b)
    {x y : α} (hpath : Relation.TransGen rel x y)
    (hx : P x) (hy : ¬ P y) :
    ∃ s : α, S s ∧ Relation.ReflTransGen rel x s ∧
      Relation.ReflTransGen rel s y := by
  induction hpath with
  | @single a hxy =>
      by_cases hs : S a
      · exact ⟨a, hs, Relation.ReflTransGen.single hxy,
          Relation.ReflTransGen.refl⟩
      · exact (hy (hstep hxy hx hs)).elim
  | @tail a b ha hb ih =>
      by_cases hs : S b
      · exact ⟨b, hs, (ha.tail hb).to_reflTransGen,
          Relation.ReflTransGen.refl⟩
      · by_cases hp : P a
        · exact (hy (hstep hb hp hs)).elim
        · rcases ih hp with ⟨s, hseparated, hprefix, hsuffix⟩
          exact ⟨s, hseparated, hprefix, hsuffix.tail hb⟩

/-- The shared-position geometry half of the manuscript's two-window
criterion.  The hypotheses retain the actual offsets in `R`, `T`, and `V`;
in particular consecutiveness is in the induced value order of `V`, not in
physical coordinate order. -/
theorem mixed_pairCriterion_sharedGap_incomparable
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (R T V : MixedMark B)
    (hR : R ∈ M.erase T) (hT : T ∈ M) (hV : V ∈ M.erase T)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (u v x y : Fin N)
    (hRgeometry : ∃ a b c : Fin m,
      u.val = R.2 + a.val ∧ v.val = R.2 + b.val ∧
        x.val = R.2 + c.val ∧
        R.1.1 a < R.1.1 c ∧ R.1.1 c < R.1.1 b)
    (hTgeometry : ∃ a b c : Fin m,
      u.val = T.2 + a.val ∧ v.val = T.2 + b.val ∧
        y.val = T.2 + c.val ∧
        T.1.1 a < T.1.1 c ∧ T.1.1 c < T.1.1 b)
    (hVconsecutive : MixedWindowConsecutivePair V u v)
    (hsharedV : ∀ z : Fin N, MixedWindowContains R z →
      MixedWindowContains T z → MixedWindowContains V z) :
    ¬ MixedWindowPosetLess ({R, T} : Finset (MixedMark B)) x y ∧
      ¬ MixedWindowPosetLess ({R, T} : Finset (MixedMark B)) y x := by
  classical
  have hRTne : R ≠ T := (Finset.mem_erase.mp hR).1
  have hRM : R ∈ M := (Finset.mem_erase.mp hR).2
  have hVM : V ∈ M := (Finset.mem_erase.mp hV).2
  have hpairSub : ({R, T} : Finset (MixedMark B)) ⊆ M := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hRM
    · exact hT
  have hRpair : R ∈ ({R, T} : Finset (MixedMark B)) := by simp
  have hTpair : T ∈ ({R, T} : Finset (MixedMark B)) := by simp

  rcases hRgeometry with ⟨ar, br, cr, huR, hvR, hxR, hux, hxb⟩
  rcases hTgeometry with ⟨ta, tb, tc, huT, hvT, hyT, huy, hyv⟩
  rcases hVconsecutive with ⟨av, bv, huV, hvV, huv, hnone⟩

  have hclassify : ∀ s : Fin N,
      MixedWindowContains R s → MixedWindowContains T s →
      ∀ rr tr vr : Fin m,
        s.val = R.2 + rr.val → s.val = T.2 + tr.val →
        s.val = V.2 + vr.val →
        (R.1.1 rr ≤ R.1.1 ar ∧ T.1.1 tr ≤ T.1.1 ta) ∨
          (R.1.1 br ≤ R.1.1 rr ∧ T.1.1 tb ≤ T.1.1 tr) := by
    intro s hRs hTs rr tr vr hsR hsT hsV
    rcases lt_trichotomy (V.1.1 vr) (V.1.1 av) with
      hlower | heqLower | hupperAv
    · exact Or.inl ⟨by
        rcases lt_trichotomy (R.1.1 rr) (R.1.1 ar) with h | heqR | hgt
        · exact le_of_lt h
        · exact le_of_eq heqR
        · exact (mixed_rank_not_reverse M V R hVM hRM hirr s u vr av
            rr ar hsV huV hsR huR hlower hgt).elim,
      by
        rcases lt_trichotomy (T.1.1 tr) (T.1.1 ta) with h | heqT | hgt
        · exact le_of_lt h
        · exact le_of_eq heqT
        · exact (mixed_rank_not_reverse M V T hVM hT hirr s u vr av
            tr ta hsV huV hsT huT hlower hgt).elim⟩
    · -- Equal to the lower bound in `V`, hence the same physical position.
      have hvr : vr = av := V.1.1.injective heqLower
      subst hvr
      have hrr : rr = ar := Fin.ext (by omega)
      have htr : tr = ta := Fin.ext (by omega)
      exact Or.inl ⟨by rw [hrr], by rw [htr]⟩
    · rcases lt_trichotomy (V.1.1 vr) (V.1.1 bv) with
        hmiddle | heqUpper | hupper
      · exact absurd ⟨hupperAv, hmiddle⟩ (hnone vr)
      · -- Equal to the upper bound in `V`.
        have hvr : vr = bv := V.1.1.injective heqUpper
        subst hvr
        have hrr : rr = br := Fin.ext (by omega)
        have htr : tr = tb := Fin.ext (by omega)
        exact Or.inr ⟨by rw [hrr], by rw [htr]⟩
      · exact Or.inr ⟨by
          rcases lt_trichotomy (R.1.1 br) (R.1.1 rr) with h | heqR | hgt
          · exact le_of_lt h
          · exact le_of_eq heqR
          · exact (mixed_rank_not_reverse M V R hVM hRM hirr v s bv vr
              br rr hvV hsV hvR hsR hupper hgt).elim,
        by
          rcases lt_trichotomy (T.1.1 tb) (T.1.1 tr) with h | heqT | hgt
          · exact le_of_lt h
          · exact le_of_eq heqT
          · exact (mixed_rank_not_reverse M V T hVM hT hirr v s bv vr
              tb tr hvV hsV hvT hsT hupper hgt).elim⟩

  have hxOnly : MixedWindowContains R x ∧ ¬ MixedWindowContains T x := by
    refine ⟨⟨cr, hxR⟩, ?_⟩
    intro hTx
    rcases hsharedV x ⟨cr, hxR⟩ hTx with ⟨vr, hxV⟩
    rcases mixed_contained_position_between_full M V hVM hirr
      ⟨av, huV⟩ ⟨bv, hvV⟩ ⟨vr, hxV⟩
      (Relation.TransGen.single ⟨R, hRM, ar, cr, huR, hxR, hux⟩)
      (Relation.TransGen.single ⟨R, hRM, cr, br, hxR, hvR, hxb⟩) with
      ⟨va, vb, vc, huw, hvw, hlo, hhi, _⟩
    have hva : va = av := Fin.ext (by omega)
    have hvb : vb = bv := Fin.ext (by omega)
    rw [hva] at hlo
    rw [hvb] at hhi
    exact hnone vc ⟨hlo, hhi⟩

  have hyOnly : MixedWindowContains T y ∧ ¬ MixedWindowContains R y := by
    refine ⟨⟨tc, hyT⟩, ?_⟩
    intro hRy
    rcases hsharedV y hRy ⟨tc, hyT⟩ with ⟨vr, hyV⟩
    rcases mixed_contained_position_between_full M V hVM hirr
      ⟨av, huV⟩ ⟨bv, hvV⟩ ⟨vr, hyV⟩
      (Relation.TransGen.single ⟨T, hT, ta, tc, huT, hyT, huy⟩)
      (Relation.TransGen.single ⟨T, hT, tc, tb, hyT, hvT, hyv⟩) with
      ⟨va, vb, vc, huw, hvw, hlo, hhi, _⟩
    have hva : va = av := Fin.ext (by omega)
    have hvb : vb = bv := Fin.ext (by omega)
    rw [hva] at hlo
    rw [hvb] at hhi
    exact hnone vc ⟨hlo, hhi⟩

  have hRonlyStep : ∀ {a b : Fin N},
      MixedWindowChainLess ({R, T} : Finset (MixedMark B)) a b →
      (MixedWindowContains R a ∧ ¬ MixedWindowContains T a) →
      ¬ (MixedWindowContains R b ∧ MixedWindowContains T b) →
      MixedWindowContains R b ∧ ¬ MixedWindowContains T b := by
    intro a b hab ha hSb
    rcases hab with ⟨W, hW, pa, pb, hpa, hpb, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact ⟨⟨pb, hpb⟩, fun hTb => hSb ⟨⟨pb, hpb⟩, hTb⟩⟩
    · exact (ha.2 ⟨pa, hpa⟩).elim

  have hTonlyStep : ∀ {a b : Fin N},
      MixedWindowChainLess ({R, T} : Finset (MixedMark B)) a b →
      (MixedWindowContains T a ∧ ¬ MixedWindowContains R a) →
      ¬ (MixedWindowContains R b ∧ MixedWindowContains T b) →
      MixedWindowContains T b ∧ ¬ MixedWindowContains R b := by
    intro a b hab ha hSb
    rcases hab with ⟨W, hW, pa, pb, hpa, hpb, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact (ha.2 ⟨pa, hpa⟩).elim
    · exact ⟨⟨pb, hpb⟩, fun hRb => hSb ⟨hRb, ⟨pb, hpb⟩⟩⟩

  constructor
  · intro hpath
    rcases transGen_hits_separator_with_paths
        (MixedWindowChainLess ({R, T} : Finset (MixedMark B)))
        (fun z => MixedWindowContains R z ∧ ¬ MixedWindowContains T z)
        (fun z => MixedWindowContains R z ∧ MixedWindowContains T z)
        hRonlyStep hpath hxOnly
        (fun hcon => hcon.2 ⟨tc, hyT⟩) with
      ⟨s, hshared, hxs, hsuffix⟩
    rcases hshared with ⟨⟨rr, hsR⟩, ⟨tr, hsToffset⟩⟩
    have hRs0 : MixedWindowContains R s := ⟨rr, hsR⟩
    have hTs0 : MixedWindowContains T s := ⟨tr, hsToffset⟩
    rcases hsharedV s hRs0 hTs0 with ⟨vr, hsV⟩
    rcases hclassify s hRs0 hTs0 rr tr vr hsR hsToffset hsV with
      hlower | hupper
    · have hxsNe : x ≠ s := by
        intro heq
        subst heq
        exact hxOnly.2 hTs0
      have hxsPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) x s := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hxs
        rcases hxs with heq | htrans
        · exact (hxsNe heq.symm).elim
        · exact htrans
      have hsxPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) s x :=
        Relation.TransGen.single ⟨R, hRpair, rr, cr, hsR, hxR,
          lt_of_le_of_lt hlower.1 hux⟩
      exact hirr x (mixedWindowPosetLess_mono hpairSub
        (hxsPair.trans hsxPair))
    · have hsyNe : s ≠ y := by
        intro heq
        subst heq
        exact hyOnly.2 hRs0
      have hysPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) y s :=
        Relation.TransGen.single ⟨T, hTpair, tc, tr, hyT, hsToffset,
          lt_of_lt_of_le hyv hupper.2⟩
      have hsyPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) s y := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hsuffix
        rcases hsuffix with heq | htrans
        · exact (hsyNe heq.symm).elim
        · exact htrans
      exact hirr y (mixedWindowPosetLess_mono hpairSub
        (hysPair.trans hsyPair))
  · intro hpath
    rcases transGen_hits_separator_with_paths
        (MixedWindowChainLess ({R, T} : Finset (MixedMark B)))
        (fun z => MixedWindowContains T z ∧ ¬ MixedWindowContains R z)
        (fun z => MixedWindowContains R z ∧ MixedWindowContains T z)
        hTonlyStep hpath hyOnly
        (fun hcon => hcon.2 ⟨cr, hxR⟩) with
      ⟨s, hshared, hprefix, hsp⟩
    rcases hshared with ⟨⟨rr, hsR⟩, ⟨tr, hsToffset⟩⟩
    have hRs0 : MixedWindowContains R s := ⟨rr, hsR⟩
    have hTs0 : MixedWindowContains T s := ⟨tr, hsToffset⟩
    rcases hsharedV s hRs0 hTs0 with ⟨vr, hsV⟩
    rcases hclassify s hRs0 hTs0 rr tr vr hsR hsToffset hsV with
      hlower | hupper
    · have hsyNe : s ≠ y := by
        intro heq
        subst heq
        exact hyOnly.2 hRs0
      have hsyPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) s y :=
        Relation.TransGen.single ⟨T, hTpair, tr, tc, hsToffset, hyT,
          lt_of_le_of_lt hlower.2 huy⟩
      have hysPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) y s :=
        by
          rw [Relation.reflTransGen_iff_eq_or_transGen] at hprefix
          rcases hprefix with heq | htrans
          · exact (hsyNe heq).elim
          · exact htrans
      exact hirr y (mixedWindowPosetLess_mono hpairSub
        (hysPair.trans hsyPair))
    · have hsxNe : s ≠ x := by
        intro heq
        subst heq
        exact hxOnly.2 hTs0
      have hsxPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) s x := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hsp
        rcases hsp with heq | htrans
        · exact (hsxNe heq.symm).elim
        · exact htrans
      have hxsPair : MixedWindowPosetLess
          ({R, T} : Finset (MixedMark B)) x s :=
        Relation.TransGen.single ⟨R, hRpair, cr, rr, hxR, hsR,
          lt_of_lt_of_le hxb hupper.1⟩
      exact hirr s (mixedWindowPosetLess_mono hpairSub
        (hsxPair.trans hxsPair))

end

section

/-! ### Consecutive shared positions -/

/-- If two equal-length windows share the bounds of an interval, and no shared
position lies strictly between those bounds, then an old-window-only interior
position and a new-window-only interior position are incomparable.  Every path
between the two sides must pass through a shared separator, which lies on one
side of both interior positions. -/
theorem mixed_twoWindow_sharedInterval_incomparable
    {m N : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (A T : MixedMark B)
    (hA : A ∈ M.erase T) (hT : T ∈ M)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (u v x y : Fin N) (au av ax bu bv ty : Fin m)
    (huA : u.val = A.2 + au.val) (hvA : v.val = A.2 + av.val)
    (hxA : x.val = A.2 + ax.val)
    (huT : u.val = T.2 + bu.val) (hvT : v.val = T.2 + bv.val)
    (hyT : y.val = T.2 + ty.val)
    (hux : A.1.1 au < A.1.1 ax) (hxb : A.1.1 ax < A.1.1 av)
    (huy : T.1.1 bu < T.1.1 ty) (hyv : T.1.1 ty < T.1.1 bv)
    (hshared : ∀ s : Fin N, MixedWindowContains A s →
      MixedWindowContains T s → ∀ as ts : Fin m,
      s.val = A.2 + as.val → s.val = T.2 + ts.val →
      ¬ (T.1.1 bu < T.1.1 ts ∧ T.1.1 ts < T.1.1 bv)) :
    ¬ MixedWindowPosetLess ({A, T} : Finset (MixedMark B)) x y ∧
      ¬ MixedWindowPosetLess ({A, T} : Finset (MixedMark B)) y x := by
  classical
  have hAM : A ∈ M := (Finset.mem_erase.mp hA).2
  have hpairSub : ({A, T} : Finset (MixedMark B)) ⊆ M := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hAM
    · exact hT
  have hApair : A ∈ ({A, T} : Finset (MixedMark B)) := by simp
  have hTpair : T ∈ ({A, T} : Finset (MixedMark B)) := by simp

  have hnoSharedA : ∀ s : Fin N, MixedWindowContains A s →
      MixedWindowContains T s → ∀ as ts : Fin m,
      s.val = A.2 + as.val → s.val = T.2 + ts.val →
      ¬ (A.1.1 au < A.1.1 as ∧ A.1.1 as < A.1.1 av) := by
    intro s hAs hTs as ts hsA hsT hmiddle
    rcases lt_trichotomy (T.1.1 ts) (T.1.1 bu) with h | heq | h
    · exact (mixed_rank_not_reverse M A T hAM hT hirr u s au as bu ts
        huA hsA huT hsT hmiddle.1 h).elim
    · have hts : ts = bu := T.1.1.injective heq
      have hau : as = au := Fin.ext (by omega)
      rw [hau] at hmiddle
      exact absurd hmiddle.1 (by omega)
    · rcases lt_trichotomy (T.1.1 ts) (T.1.1 bv) with h' | heq' | hupper
      · exact hshared s hAs hTs as ts hsA hsT ⟨h, h'⟩
      · have hts : ts = bv := T.1.1.injective heq'
        have hav : as = av := Fin.ext (by omega)
        rw [hav] at hmiddle
        exact absurd hmiddle.2 (by omega)
      · exact (mixed_rank_not_reverse M A T hAM hT hirr s v as av ts bv
          hsA hvA hsT hvT hmiddle.2 hupper).elim

  have hxTinterval : ∀ tx : Fin m, x.val = T.2 + tx.val →
      T.1.1 bu < T.1.1 tx ∧ T.1.1 tx < T.1.1 bv := by
    intro tx hxT
    constructor
    · rcases lt_trichotomy (T.1.1 tx) (T.1.1 bu) with h | heq | hgt
      · exact (mixed_rank_not_reverse M A T hAM hT hirr u x au ax bu tx
          huA hxA huT hxT hux h).elim
      · have htx : tx = bu := T.1.1.injective heq
        have huxPhysical : u = x := Fin.ext (by omega)
        have hau : au = ax := by
          apply Fin.ext
          omega
        exact absurd (hau ▸ hux) (by omega)
      · exact hgt
    · rcases lt_trichotomy (T.1.1 tx) (T.1.1 bv) with h | heq | hgt
      · exact h
      · have htx : tx = bv := T.1.1.injective heq
        have hvxPhysical : v = x := Fin.ext (by omega)
        have hav : av = ax := by
          apply Fin.ext
          omega
        exact absurd (hav ▸ hxb) (by omega)
      · exact (mixed_rank_not_reverse M A T hAM hT hirr x v ax av tx bv
          hxA hvA hxT hvT hxb hgt).elim

  have hxOnly : MixedWindowContains A x ∧ ¬ MixedWindowContains T x := by
    refine ⟨⟨ax, hxA⟩, ?_⟩
    rintro ⟨tx, hxT⟩
    exact hshared x ⟨ax, hxA⟩ ⟨tx, hxT⟩ ax tx hxA hxT
      (hxTinterval tx hxT)

  have hyOnly : MixedWindowContains T y ∧ ¬ MixedWindowContains A y := by
    refine ⟨⟨ty, hyT⟩, ?_⟩
    rintro ⟨ay, hyA⟩
    exact hshared y ⟨ay, hyA⟩ ⟨ty, hyT⟩ ay ty hyA hyT ⟨huy, hyv⟩

  have hclassify : ∀ s : Fin N, MixedWindowContains A s →
      MixedWindowContains T s → ∀ as ts : Fin m,
      s.val = A.2 + as.val → s.val = T.2 + ts.val →
      (A.1.1 as ≤ A.1.1 au ∧ T.1.1 ts ≤ T.1.1 bu) ∨
        (A.1.1 av ≤ A.1.1 as ∧ T.1.1 bv ≤ T.1.1 ts) := by
    intro s hAs hTs as ts hsA hsT
    rcases lt_trichotomy (T.1.1 ts) (T.1.1 bu) with hlower | heq | hupper
    · refine Or.inl ⟨?_, le_of_lt hlower⟩
      rcases lt_trichotomy (A.1.1 as) (A.1.1 au) with h | heqA | hgt
      · exact le_of_lt h
      · exact le_of_eq heqA
      · exact (mixed_rank_not_reverse M A T hAM hT hirr u s au as bu ts
          huA hsA huT hsT hgt hlower).elim
    · refine Or.inl ⟨?_, le_of_eq heq⟩
      rcases lt_trichotomy (A.1.1 as) (A.1.1 au) with h | heqA | hgt
      · exact le_of_lt h
      · exact le_of_eq heqA
      · have hts : ts = bu := T.1.1.injective heq
        have hau : as = au := Fin.ext (by omega)
        exact absurd (hau ▸ hgt) (by omega)
    · have hright : T.1.1 bv ≤ T.1.1 ts := by
        rcases lt_trichotomy (T.1.1 ts) (T.1.1 bv) with h | heqT | hgt
        · exact (hshared s hAs hTs as ts hsA hsT ⟨hupper, h⟩).elim
        · exact le_of_eq heqT.symm
        · exact le_of_lt hgt
      refine Or.inr ⟨?_, hright⟩
      rcases lt_trichotomy (A.1.1 as) (A.1.1 av) with h | heqA | hgt
      · rcases lt_trichotomy (T.1.1 bv) (T.1.1 ts) with hlt | heqT | hgtT
        · exact (mixed_rank_not_reverse M A T hAM hT hirr s v as av ts bv
            hsA hvA hsT hvT h hlt).elim
        · have hts : ts = bv := T.1.1.injective heqT.symm
          have hav : as = av := Fin.ext (by omega)
          exact absurd (hav ▸ h) (by omega)
        · exact absurd hgtT (Nat.not_lt.mpr hright)
      · exact le_of_eq heqA.symm
      · exact le_of_lt hgt

  have hAonlyStep : ∀ {a b : Fin N},
      MixedWindowChainLess ({A, T} : Finset (MixedMark B)) a b →
      (MixedWindowContains A a ∧ ¬ MixedWindowContains T a) →
      ¬ (MixedWindowContains A b ∧ MixedWindowContains T b) →
      MixedWindowContains A b ∧ ¬ MixedWindowContains T b := by
    intro a b hab ha hSb
    rcases hab with ⟨W, hW, pa, pb, hpa, hpb, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact ⟨⟨pb, hpb⟩, fun hTb => hSb ⟨⟨pb, hpb⟩, hTb⟩⟩
    · exact (ha.2 ⟨pa, hpa⟩).elim

  have hTonlyStep : ∀ {a b : Fin N},
      MixedWindowChainLess ({A, T} : Finset (MixedMark B)) a b →
      (MixedWindowContains T a ∧ ¬ MixedWindowContains A a) →
      ¬ (MixedWindowContains A b ∧ MixedWindowContains T b) →
      MixedWindowContains T b ∧ ¬ MixedWindowContains A b := by
    intro a b hab ha hSb
    rcases hab with ⟨W, hW, pa, pb, hpa, hpb, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact (ha.2 ⟨pa, hpa⟩).elim
    · exact ⟨⟨pb, hpb⟩, fun hAb => hSb ⟨hAb, ⟨pb, hpb⟩⟩⟩

  constructor
  · intro hpath
    rcases transGen_hits_separator_with_paths
        (MixedWindowChainLess ({A, T} : Finset (MixedMark B)))
        (fun z => MixedWindowContains A z ∧ ¬ MixedWindowContains T z)
        (fun z => MixedWindowContains A z ∧ MixedWindowContains T z)
        hAonlyStep hpath hxOnly
        (fun hcon => hcon.2 ⟨ty, hyT⟩) with
      ⟨s, hsharedS, hprefix, hsuffix⟩
    rcases hsharedS with ⟨⟨as, hsA⟩, ⟨ts, hsT⟩⟩
    rcases hclassify s ⟨as, hsA⟩ ⟨ts, hsT⟩ as ts hsA hsT with hlower | hupper
    · have hxsNe : x ≠ s := by
        intro heq
        subst heq
        exact hxOnly.2 ⟨ts, hsT⟩
      have hxsPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) x s := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hprefix
        rcases hprefix with heq | htrans
        · exact (hxsNe heq.symm).elim
        · exact htrans
      have hsxPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) s x :=
        Relation.TransGen.single ⟨A, hApair, as, ax, hsA, hxA,
          lt_of_le_of_lt hlower.1 hux⟩
      exact hirr x (mixedWindowPosetLess_mono hpairSub
        (hxsPair.trans hsxPair))
    · have hsyNe : s ≠ y := by
        intro heq
        subst heq
        exact hyOnly.2 ⟨as, hsA⟩
      have hysPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) y s :=
        Relation.TransGen.single ⟨T, hTpair, ty, ts, hyT, hsT,
          lt_of_lt_of_le hyv hupper.2⟩
      have hsyPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) s y := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hsuffix
        rcases hsuffix with heq | htrans
        · exact (hsyNe heq.symm).elim
        · exact htrans
      exact hirr y (mixedWindowPosetLess_mono hpairSub
        (hysPair.trans hsyPair))
  · intro hpath
    rcases transGen_hits_separator_with_paths
        (MixedWindowChainLess ({A, T} : Finset (MixedMark B)))
        (fun z => MixedWindowContains T z ∧ ¬ MixedWindowContains A z)
        (fun z => MixedWindowContains A z ∧ MixedWindowContains T z)
        hTonlyStep hpath hyOnly
        (fun hcon => hcon.2 ⟨ax, hxA⟩) with
      ⟨s, hsharedS, hprefix, hsuffix⟩
    rcases hsharedS with ⟨⟨as, hsA⟩, ⟨ts, hsT⟩⟩
    rcases hclassify s ⟨as, hsA⟩ ⟨ts, hsT⟩ as ts hsA hsT with hlower | hupper
    · have hsyNe : s ≠ y := by
        intro heq
        subst heq
        exact hyOnly.2 ⟨as, hsA⟩
      have hsyPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) s y :=
        Relation.TransGen.single ⟨T, hTpair, ts, ty, hsT, hyT,
          lt_of_le_of_lt hlower.2 huy⟩
      have hysPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) y s := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hprefix
        rcases hprefix with heq | htrans
        · exact (hsyNe heq).elim
        · exact htrans
      exact hirr y (mixedWindowPosetLess_mono hpairSub
        (hysPair.trans hsyPair))
    · have hsxNe : s ≠ x := by
        intro heq
        subst heq
        exact hxOnly.2 ⟨ts, hsT⟩
      have hsxPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) s x := by
        rw [Relation.reflTransGen_iff_eq_or_transGen] at hsuffix
        rcases hsuffix with heq | htrans
        · exact (hsxNe heq.symm).elim
        · exact htrans
      have hxsPair : MixedWindowPosetLess
          ({A, T} : Finset (MixedMark B)) x s :=
        Relation.TransGen.single ⟨A, hApair, ax, as, hxA, hsA,
          lt_of_lt_of_le hxb hupper.1⟩
      exact hirr s (mixedWindowPosetLess_mono hpairSub
        (hsxPair.trans hxsPair))

end

section

/-! ## The shared-rank gap test -/

/-- Values of the old window whose physical positions are shared with the new
window. -/
def mixedSharedOldValues {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) : Finset (Fin m) :=
  Finset.univ.filter fun v =>
    C.2 ≤ A.2 + (A.1.1.symm v).val ∧
      A.2 + (A.1.1.symm v).val < A.2 + m

/-- The new-window value at the physical shared position represented by an
old-window value. -/
def mixedSharedNewValue {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (hoverlap : A.2 < C.2) (v : Fin m) : Fin m :=
  if hC : C.2 ≤ A.2 + (A.1.1.symm v).val then
    C.1.1 ⟨(A.2 + (A.1.1.symm v).val) - C.2, by omega⟩
  else v

/-- Adjacent elements of the shared-value set.  The no-middle predicate is
the literal finite meaning of consecutive shared positions. -/
def MixedSharedConsecutive {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (x y : Fin m) : Prop :=
  x ∈ mixedSharedOldValues A C ∧ y ∈ mixedSharedOldValues A C ∧
    x.val < y.val ∧
    ∀ z ∈ mixedSharedOldValues A C, ¬ (x.val < z.val ∧ z.val < y.val)

/-- The manuscript equation `eq:gaptest`: every consecutive shared pair has
an empty old-side or empty new-side interval. -/
def SatisfiesMixedSharedGapTest {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (hoverlap : A.2 < C.2) : Prop :=
  ∀ x y : Fin m, MixedSharedConsecutive A C x y →
    x.val + 1 = y.val ∨
      (mixedSharedNewValue A C hoverlap x).val + 1 =
        (mixedSharedNewValue A C hoverlap y).val

/-- Literal order compatibility on the physical positions shared by two
windows.  This is the consistency hypothesis of the manuscript's available
overlap; it is not inferred from pattern equality. -/
def MixedTwoWindowSharedCompatible {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (hoverlap : A.2 < C.2) : Prop :=
  ∀ a b : Fin m,
    C.2 ≤ A.2 + a.val → C.2 ≤ A.2 + b.val →
      (A.1.1 a < A.1.1 b ↔
        C.1.1 ⟨(A.2 + a.val) - C.2, by have := a.isLt; omega⟩ <
        C.1.1 ⟨(A.2 + b.val) - C.2, by have := b.isLt; omega⟩)

/-- The pair-chain condition used by `eq:gaptest`: totality is required only
on physical positions covered by one of the two available windows. -/
def MixedTwoWindowLocalizedChain {m N : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) : Prop :=
  ∀ p q : Fin N,
    (MixedWindowContains A p ∨ MixedWindowContains C p) →
    (MixedWindowContains A q ∨ MixedWindowContains C q) →
    p ≠ q →
      MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) p q ∨
      MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) q p

/-- Necessary direction of `eq:gaptest`: if a chain pair had a consecutive
shared interval with nonshared elements on both sides, the already proved
shared-bound separation theorem would make those two interior positions
incomparable. -/
theorem mixed_gapTest_of_localizedTwoWindow_chain
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hAN : A.2 + m ≤ N) (hCN : C.2 + m ≤ N)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap)
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) p p)
    (hchain : MixedTwoWindowLocalizedChain (N := N) A C) :
    SatisfiesMixedSharedGapTest A C hoverlap := by
  intro x y ⟨hx, hy, hxy, hmiddle⟩
  by_contra hnot
  simp only [not_or] at hnot
  obtain ⟨holdGap, hnewGap⟩ := hnot
  set ax : Fin m := A.1.1.symm x with haxdef
  set ay : Fin m := A.1.1.symm y with haydef
  set bx : Fin m := ⟨(A.2 + ax.val) - C.2, by omega⟩ with hbxdef
  set bz : Fin m := ⟨(A.2 + ay.val) - C.2, by omega⟩ with hbzdef
  set ar : Fin m := A.1.1.symm ⟨x.val + 1, by omega⟩ with hardef
  obtain ⟨-, haxShared⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hayShared⟩ := Finset.mem_filter.mp hy
  have hxval : A.1.1 ax = x := by simp [haxdef]
  have hyval : A.1.1 ay = y := by simp [haydef]
  have haxLower : C.2 ≤ A.2 + ax.val := by omega
  have hayLower : C.2 ≤ A.2 + ay.val := by omega
  have hxnew : mixedSharedNewValue A C hoverlap x =
      C.1.1 ⟨(A.2 + ax.val) - C.2, by omega⟩ := by
    simp only [mixedSharedNewValue, dite_eq_left haxShared.1]
    rfl
  have hynew : mixedSharedNewValue A C hoverlap y =
      C.1.1 ⟨(A.2 + ay.val) - C.2, by omega⟩ := by
    simp only [mixedSharedNewValue, dite_eq_left hayShared.1]
    rfl
  have hbxNew : C.1.1 bx = mixedSharedNewValue A C hoverlap x := by
    rw [hbxdef, ← hxnew]
  have hbzNew : C.1.1 bz = mixedSharedNewValue A C hoverlap y := by
    rw [hbzdef, ← hynew]
  have hnewMono :
      (mixedSharedNewValue A C hoverlap x).val <
        (mixedSharedNewValue A C hoverlap y).val := by
    rw [← hbxNew, ← hbzNew]
    have holdMono : A.1.1 ax < A.1.1 ay := by
      rw [hxval, hyval]
      exact hxy
    exact (hcompat ax ay haxLower hayLower).mp holdMono
  have hnewStrict :
      (mixedSharedNewValue A C hoverlap x).val + 1 <
        (mixedSharedNewValue A C hoverlap y).val := by omega
  set cs : Fin m := C.1.1.symm
    ⟨(mixedSharedNewValue A C hoverlap x).val + 1, by omega⟩ with hcsdef
  have hcsNew : C.1.1 cs =
      ⟨(mixedSharedNewValue A C hoverlap x).val + 1, by omega⟩ :=
    C.1.1.apply_symm_apply _
  have harNotShared : ¬ (C.2 ≤ A.2 + ar.val ∧ A.2 + ar.val < A.2 + m) := by
    intro hshared
    have hmem : ⟨x.val + 1, by omega⟩ ∈ mixedSharedOldValues A C := by
      simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
        true_and]
      simpa [hardef, A.1.1.symm_apply_apply] using hshared
    exact hmiddle _ hmem ⟨by
        show x.val < x.val + 1
        omega,
      by
        show x.val + 1 < y.val
        omega⟩
  have hcsPhysicalNotShared :
      ¬ (C.2 ≤ C.2 + cs.val ∧ C.2 + cs.val < A.2 + m) := by
    intro hshared
    have hcsUpper : C.2 + cs.val < A.2 + m := hshared.2
    set as : Fin m := ⟨C.2 + cs.val - A.2, by omega⟩ with hasdef
    have hasval : as.val = C.2 + cs.val - A.2 := rfl
    have hasPhysical : A.2 + as.val = C.2 + cs.val := by omega
    have hAsShared : C.2 ≤ A.2 + as.val := by omega
    have hAsUpper : A.2 + as.val < A.2 + m := by omega
    have hCleft : C.1.1 bx < C.1.1 cs := by
      rw [hbxNew, hcsNew]
      show (mixedSharedNewValue A C hoverlap x).val <
        (mixedSharedNewValue A C hoverlap x).val + 1
      omega
    have hCright : C.1.1 cs < C.1.1 bz := by
      rw [hcsNew, hbzNew]
      show (mixedSharedNewValue A C hoverlap x).val + 1 <
        (mixedSharedNewValue A C hoverlap y).val
      omega
    have hCoffsetCs :
        C.1.1 ⟨(A.2 + as.val) - C.2, by omega⟩ = C.1.1 cs := by
      have hoffset : (⟨(A.2 + as.val) - C.2, by omega⟩ : Fin m) = cs := by
        apply Fin.ext
        show (A.2 + as.val) - C.2 = cs.val
        omega
      rw [hoffset]
    have hOldLeft : A.1.1 ax < A.1.1 as :=
      (hcompat ax as haxLower hAsShared).mpr (by
        rw [hCoffsetCs]
        exact hCleft)
    have hOldRight : A.1.1 as < A.1.1 ay :=
      (hcompat as ay hAsShared hayLower).mpr (by
        rw [hCoffsetCs]
        exact hCright)
    have hmem : A.1.1 as ∈ mixedSharedOldValues A C := by
      simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
        true_and, A.1.1.symm_apply_apply]
      exact ⟨hAsShared, hAsUpper⟩
    have hleft : x.val < (A.1.1 as).val := by
      rw [← hxval]
      exact hOldLeft
    have hright : (A.1.1 as).val < y.val := by
      rw [← hyval]
      exact hOldRight
    exact hmiddle _ hmem ⟨hleft, hright⟩

  have hACne : A ≠ C := by
    intro heq
    subst heq
    exact absurd hoverlap (by omega)

  have harval : A.1.1 ar = ⟨x.val + 1, by omega⟩ :=
    A.1.1.apply_symm_apply _
  have hCbxcs : C.1.1 bx < C.1.1 cs := by
    rw [hbxNew, hcsNew]
    show (mixedSharedNewValue A C hoverlap x).val <
      (mixedSharedNewValue A C hoverlap x).val + 1
    omega
  have hCcsbz : C.1.1 cs < C.1.1 bz := by
    rw [hcsNew, hbzNew]
    show (mixedSharedNewValue A C hoverlap x).val + 1 <
      (mixedSharedNewValue A C hoverlap y).val
    omega

  set u : Fin N := ⟨A.2 + ax.val, by
    have := ax.isLt
    omega⟩ with hudef
  set v : Fin N := ⟨A.2 + ay.val, by
    have := ay.isLt
    omega⟩ with hvdef
  set xold : Fin N := ⟨A.2 + ar.val, by
    have := ar.isLt
    omega⟩ with xolddef
  set ynew : Fin N := ⟨C.2 + cs.val, by
    have := cs.isLt
    omega⟩ with ynewdef

  have huA : u.val = A.2 + ax.val := rfl
  have hvA : v.val = A.2 + ay.val := rfl
  have hxoldA : xold.val = A.2 + ar.val := rfl
  have hynewC : ynew.val = C.2 + cs.val := rfl
  have huC : u.val = C.2 + bx.val := by
    show A.2 + ax.val = C.2 + (A.2 + ax.val - C.2)
    omega
  have hvC : v.val = C.2 + bz.val := by
    show A.2 + ay.val = C.2 + (A.2 + ay.val - C.2)
    omega

  have hsharedNoMiddle : ∀ s : Fin N, MixedWindowContains A s →
      MixedWindowContains C s → ∀ as ts : Fin m,
      s.val = A.2 + as.val → s.val = C.2 + ts.val →
      ¬ (C.1.1 bx < C.1.1 ts ∧ C.1.1 ts < C.1.1 bz) := by
    intro s hAs hCs as ts hsA hsC hmiddleNew
    have hasLower : C.2 ≤ A.2 + as.val := by omega
    have hasPhysical : A.2 + as.val = C.2 + ts.val := by omega
    have hCoffsetTs :
        C.1.1 ⟨(A.2 + as.val) - C.2, by omega⟩ = C.1.1 ts := by
      have hoffset : (⟨(A.2 + as.val) - C.2, by omega⟩ : Fin m) = ts := by
        apply Fin.ext
        show (A.2 + as.val) - C.2 = ts.val
        omega
      rw [hoffset]
    have hOldLeft : A.1.1 ax < A.1.1 as :=
      (hcompat ax as haxLower hasLower).mpr (by
        rw [hCoffsetTs]
        exact hmiddleNew.1)
    have hOldRight : A.1.1 as < A.1.1 ay :=
      (hcompat as ay hasLower hayLower).mpr (by
        rw [hCoffsetTs]
        exact hmiddleNew.2)
    rcases hCs with ⟨ct, hsCoffset⟩
    have hmem : A.1.1 as ∈ mixedSharedOldValues A C := by
      simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
        true_and, A.1.1.symm_apply_apply]
      exact ⟨hasLower, by omega⟩
    have hleft : x.val < (A.1.1 as).val := by
      rw [← hxval]
      exact hOldLeft
    have hright : (A.1.1 as).val < y.val := by
      rw [← hyval]
      exact hOldRight
    exact hmiddle _ hmem ⟨hleft, hright⟩

  have hboth : ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) xold ynew ∧
      ¬ MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) ynew xold :=
    mixed_twoWindow_sharedInterval_incomparable
      ({A, C} : Finset (MixedMark B)) A C
      (Finset.mem_erase.mpr ⟨hACne, by simp⟩) (by simp) hirr
      u v xold ynew ax ay ar bx bz cs
      huA hvA hxoldA huC hvC hynewC
      (by rw [hxval, harval]
          show x.val < x.val + 1
          omega)
      (by rw [harval, hyval]
          show x.val + 1 < y.val
          omega)
      hCbxcs hCcsbz hsharedNoMiddle

  rcases hchain xold ynew
    (Or.inl ⟨ar, hxoldA⟩) (Or.inr ⟨cs, hynewC⟩) (by
    intro heq
    have hphysical := hxoldA
    rw [heq] at hphysical
    exact hcsPhysicalNotShared ⟨by omega, by omega⟩) with hpath | hpath
  · exact hboth.1 hpath
  · exact hboth.2 hpath

/-- The original global-chain formulation follows immediately by restricting
the ambient chain to positions in the physical two-window union. -/
theorem mixed_gapTest_of_twoWindow_chain
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hAN : A.2 + m ≤ N) (hCN : C.2 + m ≤ N)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap)
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) p p)
    (hchain : MixedWindowPosetIsChain (n := N)
      ({A, C} : Finset (MixedMark B))) :
    SatisfiesMixedSharedGapTest A C hoverlap :=
  mixed_gapTest_of_localizedTwoWindow_chain A C hoverlap hoverlapEnd hAN hCN hcompat hirr
    (fun p q _ _ hpq => hchain p q hpq)

end

section

/-! ### Sufficiency of the gap test for one overlap -/

/-- Compare an old-window-only position with a new-window-only position.
The endpoint hypotheses are the manuscript finite-test orientation: the old
window contributes the global maximum and the new window contributes the
global minimum.  The proof finds a shared position separating the two private
positions; if no such position existed, an adjacent shared interval would have
private elements on both sides, contrary to `eq:gaptest`. -/
theorem mixed_gapTest_cross_compare
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hm : 2 ≤ m)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (_hcompat : MixedTwoWindowSharedCompatible A C hoverlap)
    (hgap : SatisfiesMixedSharedGapTest A C hoverlap)
    (x y : Fin N) (ax cy : Fin m)
    (hxA : x.val = A.2 + ax.val) (hxOnly : x.val < C.2)
    (hyC : y.val = C.2 + cy.val) (hyOnly : A.2 + m ≤ y.val) :
    MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) x y ∨
      MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) y x := by
  classical
  set xv : Fin m := A.1.1 ax with hxvdef
  set yv : Fin m := C.1.1 cy with hyvdef
  set S : Finset (Fin m) := mixedSharedOldValues A C with hSdef

  have hmemShared : ∀ a : Fin m,
      C.2 ≤ A.2 + a.val → A.2 + a.val < A.2 + m →
        A.1.1 a ∈ S := by
    intro a hlower hupper
    simp only [hSdef, mixedSharedOldValues, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩ <;> rw [A.1.1.symm_apply_apply]
    · exact hlower
    · exact hupper

  have hxvNotS : xv ∉ S := by
    intro hmem
    rw [hSdef] at hmem
    simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    have hshared := hmem
    have haxv : A.1.1.symm xv = ax := by
      rw [hxvdef]
      exact A.1.1.symm_apply_apply ax
    rw [haxv] at hshared
    omega

  have hnewOfShared : ∀ s ∈ S,
      mixedSharedNewValue A C hoverlap s =
        C.1.1 ⟨A.2 + (A.1.1.symm s).val - C.2, by
          have hlt := (A.1.1.symm s).isLt
          omega⟩ := by
    intro s hs
    have hsRaw : s ∈ mixedSharedOldValues A C := by
      rw [← hSdef]
      exact hs
    simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
      true_and] at hsRaw
    have hshared := hsRaw
    simp only [mixedSharedNewValue, dite_eq_left hshared.1]

  have hnewsNeY : ∀ s ∈ S,
      mixedSharedNewValue A C hoverlap s ≠ yv := by
    intro s hs heq
    have hsRaw : s ∈ mixedSharedOldValues A C := by
      rw [← hSdef]
      exact hs
    simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
      true_and] at hsRaw
    obtain ⟨hlower, hupper⟩ := hsRaw
    set a : Fin m := A.1.1.symm s with hadef
    have haVal : A.1.1 a = s := A.1.1.apply_symm_apply _
    set b : Fin m := ⟨A.2 + a.val - C.2, by
      have hlt := a.isLt
      omega⟩ with hbdef
    have hnews : mixedSharedNewValue A C hoverlap s = C.1.1 b := by
      rw [hnewOfShared s hs]
    have hbc : b = cy := C.1.1.injective (by
      rw [hnews] at heq
      exact heq)
    have hbval : b.val = A.2 + a.val - C.2 := rfl
    have hbcval := congrArg Fin.val hbc
    omega

  have hsep : ∃ s ∈ S,
      (s < xv ∧ yv < mixedSharedNewValue A C hoverlap s) ∨
      (xv < s ∧ mixedSharedNewValue A C hoverlap s < yv) := by
    by_contra hnoSepRaw
    push Not at hnoSepRaw

    have hlowerNew : ∀ s ∈ S, s < xv →
        mixedSharedNewValue A C hoverlap s < yv := by
      intro s hs hlt
      rcases lt_trichotomy
        (mixedSharedNewValue A C hoverlap s) yv with h | heq | h
      · exact h
      · exact (hnewsNeY s hs heq).elim
      · have hbound := (hnoSepRaw s hs).1 hlt
        omega
    have hupperNew : ∀ s ∈ S, xv < s →
        yv < mixedSharedNewValue A C hoverlap s := by
      intro s hs hlt
      rcases lt_trichotomy
        (mixedSharedNewValue A C hoverlap s) yv with h | heq | h
      · have hbound := (hnoSepRaw s hs).2 hlt
        omega
      · exact (hnewsNeY s hs heq).elim
      · exact h

    set a0 : Fin m := ⟨C.2 - A.2, by omega⟩ with ha0def
    have ha0val : a0.val = C.2 - A.2 := rfl
    have ha0Shared : C.2 ≤ A.2 + a0.val ∧ A.2 + a0.val < A.2 + m := by
      constructor <;> omega
    have hs0Mem : A.1.1 a0 ∈ S := hmemShared a0 ha0Shared.1 ha0Shared.2
    have hs0New : mixedSharedNewValue A C hoverlap (A.1.1 a0) =
        C.1.1 ⟨0, by omega⟩ := by
      rw [hnewOfShared _ hs0Mem]
      have hsymm : A.1.1.symm (A.1.1 a0) = a0 :=
        A.1.1.symm_apply_apply a0
      have hoffset : (⟨A.2 + (A.1.1.symm (A.1.1 a0)).val - C.2, by omega⟩ : Fin m) =
          (⟨0, by omega⟩ : Fin m) := by
        apply Fin.ext
        simp only [hsymm, ha0val]
        omega
      rw [hoffset]
    have hyvNeFirst : C.1.1 cy ≠ patternFirst hm := by
      intro heq
      have hcy : cy = patternFirst hm := C.1.1.injective (by
        rw [heq]
        exact (hfirst C.1).symm)
      have hcyval := congrArg Fin.val hcy
      simp only [patternFirst] at hcyval
      omega
    have hs0NewLt : mixedSharedNewValue A C hoverlap (A.1.1 a0) < yv := by
      have hzeroPattern : (⟨0, by omega⟩ : Fin m) = patternFirst hm := rfl
      rw [hs0New, hyvdef, hzeroPattern, hfirst C.1]
      exact patternFirst_lt_of_ne hm hyvNeFirst
    have hLne : (S.filter fun s => s < xv).Nonempty := by
      refine ⟨A.1.1 a0, Finset.mem_filter.mpr ⟨hs0Mem, ?_⟩⟩
      rcases lt_trichotomy xv (A.1.1 a0) with h | heq | h
      · exact absurd (hupperNew _ hs0Mem h) (by omega)
      · exact absurd (by rw [heq]; exact hs0Mem) hxvNotS
      · exact h

    have haxNeLast : ax ≠ patternLast hm := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [patternLast] at hval
      omega
    have hxvNeLast : xv ≠ patternLast hm := by
      intro heq
      exact haxNeLast (A.1.1.injective
        (by rw [← hxvdef, heq, hlast A.1]))
    have hxvLast : xv < A.1.1 (patternLast hm) := by
      rw [hlast A.1]
      exact lt_patternLast_of_ne hm hxvNeLast
    have hlastShared : C.2 ≤ A.2 + (patternLast hm).val ∧
        A.2 + (patternLast hm).val < A.2 + m := by
      have hval := (patternLast hm).val
      have hlastval : (patternLast hm).val = m - 1 := rfl
      constructor <;> omega
    have hlastMem : A.1.1 (patternLast hm) ∈ S :=
      hmemShared _ hlastShared.1 hlastShared.2
    have hUne : (S.filter fun s => xv < s).Nonempty := by
      refine ⟨A.1.1 (patternLast hm), Finset.mem_filter.mpr
        ⟨hlastMem, hxvLast⟩⟩

    set L : Finset (Fin m) := S.filter fun s => s < xv with hLdef
    set U : Finset (Fin m) := S.filter fun s => xv < s with hUdef
    set l : Fin m := L.max' hLne with hldef
    set u : Fin m := U.min' hUne with hudef
    have hlL : l ∈ L := L.max'_mem hLne
    have huU : u ∈ U := U.min'_mem hUne
    have hlS : l ∈ S := (Finset.mem_filter.mp hlL).1
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    have hlxv : l < xv := (Finset.mem_filter.mp hlL).2
    have hxvu : xv < u := (Finset.mem_filter.mp huU).2
    have hlu : l < u := lt_trans hlxv hxvu
    have hconsecutive : MixedSharedConsecutive A C l u := by
      refine ⟨hlS, huS, hlu, ?_⟩
      intro z hz ⟨hlz, hzu⟩
      rcases lt_trichotomy z xv with h | heq | h
      · have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hz, h⟩
        have hzl : z ≤ l := L.le_max' z hzL
        omega
      · exact hxvNotS (by rw [hSdef, ← heq]; exact hz)
      · have hzU : z ∈ U := Finset.mem_filter.mpr ⟨hz, h⟩
        have huz : u ≤ z := U.min'_le z hzU
        omega

    obtain holdAdjacent | hnewAdjacent := hgap l u hconsecutive
    · have hlv : l.val < xv.val := by omega
      have hvu : xv.val < u.val := by omega
      omega
    · have hnewsL : mixedSharedNewValue A C hoverlap l < yv :=
        hlowerNew l hlS hlxv
      have hnewsU : yv < mixedSharedNewValue A C hoverlap u :=
        hupperNew u huS hxvu
      have hvL : (mixedSharedNewValue A C hoverlap l).val < yv.val := by
        omega
      have hvU : yv.val < (mixedSharedNewValue A C hoverlap u).val := by
        omega
      omega

  obtain ⟨s, hsS, hcase⟩ := hsep
  set a : Fin m := A.1.1.symm s with hadef
  have haVal : A.1.1 a = s := A.1.1.apply_symm_apply _
  have hsRaw : s ∈ mixedSharedOldValues A C := hsS
  simp only [mixedSharedOldValues, Finset.mem_filter, Finset.mem_univ,
    true_and] at hsRaw
  obtain ⟨hlower, hupper⟩ := hsRaw
  set b : Fin m := ⟨A.2 + a.val - C.2, by
    have hlt := a.isLt
    omega⟩ with hbdef
  set r : Fin N := ⟨A.2 + a.val, by
    have hlt := a.isLt
    omega⟩ with hrdef
  have hrA : r.val = A.2 + a.val := rfl
  have hrC : r.val = C.2 + b.val := by
    show A.2 + a.val = C.2 + (A.2 + a.val - C.2)
    omega
  have hnews : mixedSharedNewValue A C hoverlap s = C.1.1 b := by
    rw [hnewOfShared s hsS]

  rcases hcase with ⟨hsx, hys⟩ | ⟨hxs, hsy⟩
  · have hyr : MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) y r := by
      rw [hyvdef] at hys
      rw [hnews] at hys
      exact Relation.TransGen.single
        ⟨C, by simp, cy, b, hyC, hrC, hys⟩
    have hrx : MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) r x := by
      rw [hxvdef] at hsx
      rw [← haVal] at hsx
      exact Relation.TransGen.single
        ⟨A, by simp, a, ax, hrA, hxA, hsx⟩
    exact Or.inr (hyr.trans hrx)
  · have hxr : MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) x r := by
      rw [hxvdef] at hxs
      rw [← haVal] at hxs
      exact Relation.TransGen.single
        ⟨A, by simp, ax, a, hxA, hrA, hxs⟩
    have hry : MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) r y := by
      rw [hyvdef] at hsy
      rw [hnews] at hsy
      exact Relation.TransGen.single
        ⟨C, by simp, b, cy, hrC, hyC, hsy⟩
    exact Or.inl (hxr.trans hry)

/-- The converse direction of `eq:gaptest`: endpoint-oriented shared-order
compatibility plus the adjacent-rank gap test makes one available overlap
total on the physical union of its two windows. -/
theorem mixed_twoWindow_localizedChain_of_gapTest
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hm : 2 ≤ m)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap)
    (hgap : SatisfiesMixedSharedGapTest A C hoverlap)
    (p q : Fin N)
    (hpA : MixedWindowContains A p ∨ MixedWindowContains C p)
    (hqA : MixedWindowContains A q ∨ MixedWindowContains C q)
    (hpq : p ≠ q) :
    MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) p q ∨
      MixedWindowPosetLess ({A, C} : Finset (MixedMark B)) q p := by
  classical
  rcases hpA with hpA | hpC
  · rcases hqA with hqA | hqC
    · obtain ⟨ap, hpPhys⟩ := hpA
      obtain ⟨aq, hqPhys⟩ := hqA
      rcases lt_trichotomy (A.1.1 ap) (A.1.1 aq) with h | heq | h
      · exact Or.inl (Relation.TransGen.single
          ⟨A, by simp, ap, aq, hpPhys, hqPhys, h⟩)
      · exact absurd hpq (by
          have hap : ap = aq := A.1.1.injective heq
          have hval := congrArg Fin.val hap
          exact absurd (Fin.ext (by omega)) hpq)
      · exact Or.inr (Relation.TransGen.single
          ⟨A, by simp, aq, ap, hqPhys, hpPhys, h⟩)
    · by_cases hqA : MixedWindowContains A q
      · obtain ⟨ap, hpPhys⟩ := hpA
        obtain ⟨aq, hqPhys⟩ := hqA
        rcases lt_trichotomy (A.1.1 ap) (A.1.1 aq) with h | heq | h
        · exact Or.inl (Relation.TransGen.single
            ⟨A, by simp, ap, aq, hpPhys, hqPhys, h⟩)
        · exact absurd hpq (by
            have hap : ap = aq := A.1.1.injective heq
            have hval := congrArg Fin.val hap
            exact absurd (Fin.ext (by omega)) hpq)
        · exact Or.inr (Relation.TransGen.single
            ⟨A, by simp, aq, ap, hqPhys, hpPhys, h⟩)
      · obtain ⟨ap, hpPhys⟩ := hpA
        by_cases hpC : MixedWindowContains C p
        · obtain ⟨cp, hpPhys⟩ := hpC
          obtain ⟨cq, hqPhys⟩ := hqC
          rcases lt_trichotomy (C.1.1 cp) (C.1.1 cq) with h | heq | h
          · exact Or.inl (Relation.TransGen.single
              ⟨C, by simp, cp, cq, hpPhys, hqPhys, h⟩)
          · exact absurd hpq (by
              have hcp : cp = cq := C.1.1.injective heq
              have hval := congrArg Fin.val hcp
              exact absurd (Fin.ext (by omega)) hpq)
          · exact Or.inr (Relation.TransGen.single
              ⟨C, by simp, cq, cp, hqPhys, hpPhys, h⟩)
        · obtain ⟨cq, hqPhys⟩ := hqC
          have hpOnly : p.val < C.2 := by
            by_contra hnot
            have haplt := ap.isLt
            have hpval : p.val = C.2 + (p.val - C.2) := by omega
            exact hpC ⟨⟨p.val - C.2, by omega⟩, hpval⟩
          have hqOnly : A.2 + m ≤ q.val := by
            by_contra hnot
            have hcqlt := cq.isLt
            have hqval : q.val = A.2 + (q.val - A.2) := by omega
            exact hqA ⟨⟨q.val - A.2, by omega⟩, hqval⟩
          exact mixed_gapTest_cross_compare A C hm hoverlap hoverlapEnd
            hfirst hlast hcompat hgap p q ap cq hpPhys hpOnly hqPhys hqOnly
  · rcases hqA with hqA | hqC
    · by_cases hpA : MixedWindowContains A p
      · obtain ⟨ap, hpPhys⟩ := hpA
        obtain ⟨aq, hqPhys⟩ := hqA
        rcases lt_trichotomy (A.1.1 ap) (A.1.1 aq) with h | heq | h
        · exact Or.inl (Relation.TransGen.single
            ⟨A, by simp, ap, aq, hpPhys, hqPhys, h⟩)
        · exact absurd hpq (by
            have hap : ap = aq := A.1.1.injective heq
            have hval := congrArg Fin.val hap
            exact absurd (Fin.ext (by omega)) hpq)
        · exact Or.inr (Relation.TransGen.single
            ⟨A, by simp, aq, ap, hqPhys, hpPhys, h⟩)
      · obtain ⟨cp, hpPhys⟩ := hpC
        by_cases hqC : MixedWindowContains C q
        · obtain ⟨cq, hqPhys⟩ := hqC
          rcases lt_trichotomy (C.1.1 cp) (C.1.1 cq) with h | heq | h
          · exact Or.inl (Relation.TransGen.single
              ⟨C, by simp, cp, cq, hpPhys, hqPhys, h⟩)
          · exact absurd hpq (by
              have hcp : cp = cq := C.1.1.injective heq
              have hval := congrArg Fin.val hcp
              exact absurd (Fin.ext (by omega)) hpq)
          · exact Or.inr (Relation.TransGen.single
              ⟨C, by simp, cq, cp, hqPhys, hpPhys, h⟩)
        · obtain ⟨aq, hqPhys⟩ := hqA
          have hqOnly : q.val < C.2 := by
            by_contra hnot
            have hqval : q.val = C.2 + (q.val - C.2) := by omega
            exact hqC ⟨⟨q.val - C.2, by omega⟩, hqval⟩
          have hpOnly : A.2 + m ≤ p.val := by
            by_contra hnot
            have hpval : p.val = A.2 + (p.val - A.2) := by omega
            exact hpA ⟨⟨p.val - A.2, by omega⟩, hpval⟩
          rcases mixed_gapTest_cross_compare A C hm hoverlap hoverlapEnd
            hfirst hlast hcompat hgap q p aq cp hqPhys hqOnly hpPhys hpOnly with
            h | h
          · exact Or.inr h
          · exact Or.inl h
    · obtain ⟨cp, hpPhys⟩ := hpC
      obtain ⟨cq, hqPhys⟩ := hqC
      rcases lt_trichotomy (C.1.1 cp) (C.1.1 cq) with h | heq | h
      · exact Or.inl (Relation.TransGen.single
          ⟨C, by simp, cp, cq, hpPhys, hqPhys, h⟩)
      · exact absurd hpq (by
          have hcp : cp = cq := C.1.1.injective heq
          have hval := congrArg Fin.val hcp
          exact absurd (Fin.ext (by omega)) hpq)
      · exact Or.inr (Relation.TransGen.single
          ⟨C, by simp, cq, cp, hqPhys, hpPhys, h⟩)

end

section

/-! ### Acyclicity of a compatible pair -/

/-- A standalone compatible two-window mixed relation is acyclic.  No global
ambient chain condition is assumed. -/
theorem mixedTwoWindowSharedCompatible_irrefl
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap) :
    ∀ p : Fin N, ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) p p := by
  set oldLess : Fin N → Fin N → Prop := fun p q =>
    ∃ a b : Fin m,
      p.val = A.2 + a.val ∧ q.val = A.2 + b.val ∧ A.1.1 a < A.1.1 b with holdDef
  set newLess : Fin N → Fin N → Prop := fun p q =>
    ∃ a b : Fin m,
      p.val = C.2 + a.val ∧ q.val = C.2 + b.val ∧ C.1.1 a < C.1.1 b with hnewDef

  have hOldCarrier : ∀ {p q : Fin N}, oldLess p q →
      p.val < A.2 + m ∧ q.val < A.2 + m := by
    rintro p q ⟨a, b, hpa, hqb, _⟩
    have ha := a.isLt
    have hb := b.isLt
    omega

  have hreplace : ∀ {p q : Fin N},
      p.val < A.2 + m → q.val < A.2 + m → newLess p q →
      Relation.TransGen oldLess p q := by
    rintro p q hpqOld hpqOld' ⟨c, d, hpc, hqd, hcd⟩
    have hc := c.isLt
    have hd := d.isLt
    have hcShared : C.2 ≤ A.2 + (C.2 + c.val - A.2) := by
      show C.2 ≤ A.2 + (C.2 + c.val - A.2)
      omega
    have hdShared : C.2 ≤ A.2 + (C.2 + d.val - A.2) := by
      show C.2 ≤ A.2 + (C.2 + d.val - A.2)
      omega
    have hcConv :
        (⟨A.2 + (C.2 + c.val - A.2) - C.2, by omega⟩ : Fin m) = c := by
      apply Fin.ext
      show A.2 + (C.2 + c.val - A.2) - C.2 = c.val
      omega
    have hdConv :
        (⟨A.2 + (C.2 + d.val - A.2) - C.2, by omega⟩ : Fin m) = d := by
      apply Fin.ext
      show A.2 + (C.2 + d.val - A.2) - C.2 = d.val
      omega
    have hAc : A.1.1 ⟨C.2 + c.val - A.2, by omega⟩ <
        A.1.1 ⟨C.2 + d.val - A.2, by omega⟩ := by
      refine (hcompat ⟨C.2 + c.val - A.2, by omega⟩
        ⟨C.2 + d.val - A.2, by omega⟩ hcShared hdShared).mpr ?_
      rw [hcConv, hdConv]
      exact hcd
    exact Relation.TransGen.single
      ⟨_, _, by
          show p.val = A.2 + (C.2 + c.val - A.2)
          omega,
        by
          show q.val = A.2 + (C.2 + d.val - A.2)
          omega,
        hAc⟩

  have hunionLess : ∀ p q : Fin N,
      MixedWindowChainLess ({A, C} : Finset (MixedMark B)) p q ↔
      oldLess p q ∨ newLess p q := by
    intro p q
    constructor
    · rintro ⟨z, hz, a, b, hpa, hqb, hab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨a, b, hpa, hqb, hab⟩
      · exact Or.inr ⟨a, b, hpa, hqb, hab⟩
    · rintro (h | h)
      · obtain ⟨a, b, hpa, hqb, hab⟩ := h
        exact ⟨A, by simp, a, b, hpa, hqb, hab⟩
      · obtain ⟨a, b, hpa, hqb, hab⟩ := h
        exact ⟨C, by simp, a, b, hpa, hqb, hab⟩

  intro p hcycle
  have hunionCycle : Relation.TransGen
      (fun p q => oldLess p q ∨ newLess p q) p p :=
    transGen_map_edges (fun _ _ hgen => (hunionLess _ _).mp hgen) hcycle

  have hOldCycle : ∀ p : Fin N, ¬ Relation.TransGen oldLess p p := by
    intro p hp
    exact singleWindowLess_transGen_irrefl A.1.1 A.2 p hp

  have hNewCycle : ∀ p : Fin N, ¬ Relation.TransGen newLess p p := by
    intro p hp
    exact singleWindowLess_transGen_irrefl C.1.1 C.2 p hp

  exact transGen_adjoin_irrefl oldLess newLess
    (fun p => p.val < A.2 + m) hOldCarrier
    (singleWindowLess_transitive C.1.1 C.2) hNewCycle
    hreplace hOldCycle p hunionCycle

end

section

/-! ### Equivalence for a single ordered pair -/

/-- Manuscript equation `eq:gaptest` for one consistent available overlap.
Acyclicity is the explicit consistency hypothesis; endpoint orientation is
retained exactly for the finite structural test. -/
theorem mixed_gapTest_twoWindow_localized_iff
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hm : 2 ≤ m)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hAN : A.2 + m ≤ N) (hCN : C.2 + m ≤ N)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap)
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) p p) :
    MixedTwoWindowLocalizedChain (N := N) A C ↔
      SatisfiesMixedSharedGapTest A C hoverlap := by
  constructor
  · exact mixed_gapTest_of_localizedTwoWindow_chain A C hoverlap hoverlapEnd
      hAN hCN hcompat hirr
  · intro hgap p q hp hq hpq
    exact mixed_twoWindow_localizedChain_of_gapTest A C hm hoverlap hoverlapEnd
      hfirst hlast hcompat hgap p q hp hq hpq

/-- Manuscript equation `eq:gaptest` in its standalone available-overlap form.
Acyclicity is no longer a hidden premise: compatibility of the two literal
mixed windows proves it by the paper's path-replacement argument. -/
theorem mixed_gapTest_twoWindow_localized_compatible_iff
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hm : 2 ≤ m)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hAN : A.2 + m ≤ N) (hCN : C.2 + m ≤ N)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hcompat : MixedTwoWindowSharedCompatible A C hoverlap) :
    MixedTwoWindowLocalizedChain (N := N) A C ↔
      SatisfiesMixedSharedGapTest A C hoverlap :=
  mixed_gapTest_twoWindow_localized_iff A C hm hoverlap hoverlapEnd hAN hCN
    hfirst hlast hcompat
    (mixedTwoWindowSharedCompatible_irrefl A C hoverlap hoverlapEnd hcompat)

end

section

/-! ### All ordered pairs and proper shifts -/

/-- The finite family test: every compatible available ordered overlap passes
the literal adjacent shared-rank gap test. -/
def SatisfiesMixedSharedGapTestFamily {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ (A C : MixedMark B) (d : ℕ),
    A.2 = 0 → C.2 = d → 0 < d → d < m →
    ∀ hoverlap : A.2 < C.2,
      MixedTwoWindowSharedCompatible A C hoverlap →
      SatisfiesMixedSharedGapTest A C hoverlap

/-- Every compatible available ordered overlap is a chain on the physical
union of its two windows. -/
def MixedAvailableTwoWindowLocalizedChainFamily
    {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ (A C : MixedMark B) (d : ℕ),
    A.2 = 0 → C.2 = d → 0 < d → d < m →
    ∀ hoverlap : A.2 < C.2,
      MixedTwoWindowSharedCompatible A C hoverlap →
    MixedTwoWindowLocalizedChain (N := m + d) A C

/-- The all-ordered-pairs/all-shifts form of manuscript `eq:gaptest`.  The
equivalence is proved one available overlap at a time on its standalone
two-window carrier. -/
theorem mixed_familyGapTest_allPairs_iff
    {m : ℕ} {B : Finset (Pattern m)} (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    SatisfiesMixedSharedGapTestFamily B ↔
      MixedAvailableTwoWindowLocalizedChainFamily B := by
  constructor
  · intro hgap A C d hA hC hdpos hdproper hoverlap hcompat
    have hoverlap : A.2 < C.2 := by omega
    have hoverlapEnd : C.2 < A.2 + m := by omega
    exact (mixed_gapTest_twoWindow_localized_compatible_iff
      A C hm hoverlap hoverlapEnd (by omega) (by omega) hfirst hlast
      hcompat).mpr (hgap A C d hA hC hdpos hdproper hoverlap hcompat)
  · intro hchain A C d hA hC hdpos hdproper hoverlap hcompat
    have hoverlap : A.2 < C.2 := by omega
    have hoverlapEnd : C.2 < A.2 + m := by omega
    exact (mixed_gapTest_twoWindow_localized_compatible_iff
      A C hm hoverlap hoverlapEnd (by omega) (by omega) hfirst hlast
      hcompat).mp (hchain A C d hA hC hdpos hdproper hoverlap hcompat)

end

section

/-! ### The earlier window witnessing an occupied gap -/

/-- Select the adjacent shared-position interval around the genuinely new
position supplied by the first failed extension.  The returned bounds are
actual positions of both windows, and the old position occupies this exact
consecutive gap of the preceding window. -/
theorem mixed_pairCriterion_adjacentSharedOccupiedGap
    {m N L : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (T V : MixedMark B)
    (hT : T ∈ M) (hTfinal : T.2 = N - m)
    (hV : V ∈ M.erase T) (hVpred : V.2 = L - m)
    (hcluster : ClusterStarts m L (mixedSelectedStarts (M.erase T)))
    (hboundPred : ∀ z ∈ M.erase T, z.2 + m ≤ L)
    (hchainPred : ∀ p q : Fin N,
      p.val < L →
      q.val < L →
      p ≠ q →
        MixedWindowPosetLess (M.erase T) p q ∨
        MixedWindowPosetLess (M.erase T) q p)
    (x y : Fin N) (hxOld : x.val < V.2) (hyNew : L ≤ y.val)
    (hxy : ¬ MixedWindowPosetLess M x y ∧
      ¬ MixedWindowPosetLess M y x)
    (hTV : V.2 ≤ T.2 ∧ T.2 < V.2 + m)
    (hyT : T.2 ≤ y.val ∧ y.val < T.2 + m)
    (hchainTwo : ∀ q : Fin N, MixedWindowContains V q → q ≠ y →
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) q y ∨
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) y q)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (hLN : L ≤ N) :
    ∃ a b : Fin N,
      (MixedWindowContains V a ∧ MixedWindowContains T a) ∧
      (MixedWindowContains V b ∧ MixedWindowContains T b) ∧
      MixedOccupiedFinalGap M V x a b ∧
      MixedWindowPosetLess ({V, T} : Finset (MixedMark B)) a y ∧
      MixedWindowPosetLess ({V, T} : Finset (MixedMark B)) y b ∧
      ∃ ta tb ty : Fin m,
        a.val = T.2 + ta.val ∧ b.val = T.2 + tb.val ∧
        y.val = T.2 + ty.val ∧
        T.1.1 ta < T.1.1 ty ∧ T.1.1 ty < T.1.1 tb := by
  classical
  have hVL : V.2 + m = L := by omega
  have hsubPred : M.erase T ⊆ M := Finset.erase_subset T M
  have hstartLt : V.2 < T.2 := by omega
  have hdm : T.2 - V.2 < m := by omega
  have hVM : V ∈ M := (Finset.mem_erase.mp hV).2
  have hsubTwo : ({V, T} : Finset (MixedMark B)) ⊆ M := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hVM
    · exact hT

  rcases mixed_pairCriterion_firstFailedGap M hm hfirst hlast T V hT hTfinal
      hV hVpred hcluster hboundPred hchainPred x y hxOld hyNew hxy hTV hyT
      hchainTwo hirr hLN with ⟨u, v, hgap0, huy, hyv⟩

  have hxVlast : MixedWindowPosetLess M x
      (⟨L - 1, by omega⟩ : Fin N) := by
    rcases hgap0 with ⟨-, -, hxv, bu, bv, huV, hvV, huv, hnone⟩
    have hlastVal : (patternLast hm).val = m - 1 := by
      simp [patternLast]
    have hphysical :
        (⟨V.2 + (patternLast hm).val, by omega⟩ : Fin N) =
        (⟨L - 1, by omega⟩ : Fin N) := by
      apply Fin.ext
      simp only [hlastVal]
      omega
    by_cases hbLast : bv = patternLast hm
    · have hvLastPhys : v = (⟨L - 1, by omega⟩ : Fin N) := by
        have hvLastVal : v.val = V.2 + bv.val := hvV
        rw [hbLast, hlastVal] at hvLastVal
        apply Fin.ext
        show v.val = L - 1
        omega
      rw [← hvLastPhys]
      exact hxv
    · have hrank : V.1.1 bv < V.1.1 (patternLast hm) := by
        rw [hlast V.1]
        exact lt_patternLast_of_ne hm (fun h =>
          hbLast (V.1.1.injective (h.trans (hlast V.1).symm)))
      have hvLast : MixedWindowPosetLess M v
          (⟨V.2 + (patternLast hm).val, by omega⟩ : Fin N) :=
        Relation.TransGen.single ⟨V, hVM, bv, patternLast hm,
          hvV, by simp [hlastVal], hrank⟩
      rw [hphysical] at hvLast
      exact hxv.trans hvLast

  have hyVlast : MixedWindowPosetLess M y
      (⟨L - 1, by omega⟩ : Fin N) := by
    have hne : (⟨L - 1, by omega⟩ : Fin N) ≠ y := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    have hmem : MixedWindowContains V (⟨L - 1, by omega⟩ : Fin N) := by
      refine ⟨patternLast hm, ?_⟩
      simp only [patternLast, Fin.val_mk]
      omega
    rcases hchainTwo _ hmem hne with h | h
    · exact (hxy.1 (hxVlast.trans
        (mixedWindowPosetLess_mono hsubTwo h))).elim
    · exact mixedWindowPosetLess_mono hsubTwo h

  set ty : Fin m := ⟨y.val - T.2, by omega⟩ with htydef
  have htyVal : ty.val = y.val - T.2 := by simp [htydef]
  have hyTyPos : y.val = T.2 + ty.val := by
    have hyfirst : y.val = T.2 + (y.val - T.2) := by omega
    rw [htyVal]
    exact hyfirst
  set Shared : Finset (Fin m) :=
    Finset.univ.filter fun c => c.val < m - (T.2 - V.2) with hShareddef
  set Lower : Finset (Fin m) :=
    Shared.filter fun c => T.1.1 c < T.1.1 ty with hLowerdef
  set Upper : Finset (Fin m) :=
    Shared.filter fun c => T.1.1 ty < T.1.1 c with hUpperdef

  have hfirstMem : patternFirst hm ∈ Lower := by
    have hshared : patternFirst hm ∈ Shared := by
      simp only [hShareddef, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [patternFirst]
      omega
    simp only [hLowerdef, Finset.mem_filter, hshared, true_and]
    have hne : ty ≠ patternFirst hm := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [htydef, patternFirst, Fin.val_mk] at hval
      omega
    have hσne : T.1.1 ty ≠ T.1.1 (patternFirst hm) := by
      intro hσ
      exact hne (T.1.1.injective hσ)
    rw [hfirst T.1] at hσne ⊢
    exact patternFirst_lt_of_ne hm hσne

  set co : Fin m := ⟨m - (T.2 - V.2) - 1, by omega⟩ with hcodef
  have hcoVal : co.val = m - (T.2 - V.2) - 1 := by simp [hcodef]
  have hlastSharedMem : co ∈ Upper := by
    have hshared : co ∈ Shared := by
      simp only [hShareddef, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    simp only [hUpperdef, Finset.mem_filter, hshared, true_and]
    have hpos : T.2 + (m - (T.2 - V.2) - 1) = L - 1 := by omega
    have hypos : y.val = T.2 + ty.val := by
      have hyfirst : y.val = T.2 + (y.val - T.2) := by omega
      rw [htyVal]
      exact hyfirst
    rcases lt_trichotomy (T.1.1 ty)
        (T.1.1 co) with h | heq | h
    · exact h
    · have htyNe : ty ≠ co := by
        intro htyco
        have hval := congrArg Fin.val htyco
        simp only [htydef, hcodef, Fin.val_mk] at hval
        omega
      exact (htyNe (T.1.1.injective heq)).elim
    · exact (hirr y (hyVlast.trans
        (Relation.TransGen.single ⟨T, hT, co, ty,
          by simp only [hcodef]; omega, hyTyPos, h⟩))).elim

  set lowerVals : Finset (Fin m) := Lower.image T.1.1 with hlowerValsdef
  set upperVals : Finset (Fin m) := Upper.image T.1.1 with hupperValsdef
  have hlowerNonempty : lowerVals.Nonempty :=
    ⟨T.1.1 (patternFirst hm),
      Finset.mem_image.mpr ⟨_, hfirstMem, rfl⟩⟩
  have hupperNonempty : upperVals.Nonempty :=
    ⟨T.1.1 co,
      Finset.mem_image.mpr ⟨_, hlastSharedMem, rfl⟩⟩
  set q := lowerVals.max' hlowerNonempty with hqdef
  set r := upperVals.min' hupperNonempty with hrdef
  rcases Finset.mem_image.mp (lowerVals.max'_mem hlowerNonempty) with
    ⟨ao, haoLower, haoq⟩
  rcases Finset.mem_image.mp (upperVals.min'_mem hupperNonempty) with
    ⟨bo, hboUpper, hbor⟩
  have haoShared : ao ∈ Shared := (Finset.mem_filter.mp haoLower).1
  have hboShared : bo ∈ Shared := (Finset.mem_filter.mp hboUpper).1
  have haoTy : T.1.1 ao < T.1.1 ty := (Finset.mem_filter.mp haoLower).2
  have hTybo : T.1.1 ty < T.1.1 bo := (Finset.mem_filter.mp hboUpper).2
  have haoSharedLt : ao.val < m - (T.2 - V.2) := by
    have := (Finset.mem_filter.mp haoShared).2
    simpa using this
  have hboSharedLt : bo.val < m - (T.2 - V.2) := by
    have := (Finset.mem_filter.mp hboShared).2
    simpa using this

  have hnoSharedMiddle : ∀ c : Fin m, c ∈ Shared →
      ¬ (T.1.1 ao < T.1.1 c ∧ T.1.1 c < T.1.1 bo) := by
    intro c hc hmiddle
    have hcShared : c ∈ Shared := hc
    rcases lt_trichotomy (T.1.1 c) (T.1.1 ty) with h | heq | h
    · have hcLower : c ∈ Lower :=
        Finset.mem_filter.mpr ⟨hcShared, h⟩
      have hle := Finset.le_max' lowerVals (T.1.1 c)
        (Finset.mem_image.mpr ⟨c, hcLower, rfl⟩)
      omega
    · have hcty : c = ty := T.1.1.injective heq
      have htyShared : ty ∈ Shared := by
        rw [← hcty]; exact hcShared
      have htyValMem := (Finset.mem_filter.mp htyShared).2
      simp only [htydef, Fin.val_mk] at htyValMem
      omega
    · have hcUpper : c ∈ Upper :=
        Finset.mem_filter.mpr ⟨hcShared, h⟩
      have hle := upperVals.min'_le (T.1.1 c)
        (Finset.mem_image.mpr ⟨c, hcUpper, rfl⟩)
      omega

  set a : Fin N := ⟨T.2 + ao.val, by omega⟩ with hadef
  set b : Fin N := ⟨T.2 + bo.val, by omega⟩ with hbdef
  have haVal : a.val = T.2 + ao.val := by simp [hadef]
  have hbVal : b.val = T.2 + bo.val := by simp [hbdef]
  have haSharedV : MixedWindowContains V a := by
    refine ⟨⟨T.2 - V.2 + ao.val, by omega⟩, ?_⟩
    simp only [hadef, Fin.val_mk]
    omega
  have hbSharedV : MixedWindowContains V b := by
    refine ⟨⟨T.2 - V.2 + bo.val, by omega⟩, ?_⟩
    simp only [hbdef, Fin.val_mk]
    omega
  have haT : MixedWindowContains T a := ⟨ao, haVal⟩
  have hbT : MixedWindowContains T b := ⟨bo, hbVal⟩

  set av : Fin m := ⟨T.2 - V.2 + ao.val, by omega⟩ with havdef
  set bv : Fin m := ⟨T.2 - V.2 + bo.val, by omega⟩ with hbvdef
  have havVal : av.val = T.2 - V.2 + ao.val := by simp [havdef]
  have hbvVal : bv.val = T.2 - V.2 + bo.val := by simp [hbvdef]
  have haA : a.val = V.2 + av.val := by
    simp only [hadef, havVal]
    omega
  have hbA : b.val = V.2 + bv.val := by
    simp only [hbdef, hbvVal]
    omega

  have hVaVb : V.1.1 av < V.1.1 bv := by
    rcases lt_trichotomy (V.1.1 av) (V.1.1 bv) with h | heq | h
    · exact h
    · have hab : av = bv := V.1.1.injective heq
      have hval := congrArg Fin.val hab
      simp only [havVal, hbvVal] at hval
      have haoNe : ao ≠ bo := by
        intro habo
        subst habo
        omega
      exact (haoNe (by
        apply Fin.ext
        omega)).elim
    · exact (mixed_rank_not_reverse M T V hT hVM hirr a b
        ao bo av bv haVal hbVal haA hbA
        (haoTy.trans hTybo) h).elim

  have hnoVOnlyMiddle : ∀ c : Fin m,
      ¬ (V.1.1 av < V.1.1 c ∧ V.1.1 c < V.1.1 bv) := by
    intro c hmiddle
    have hcLt : c.val < m := c.isLt
    set z : Fin N := ⟨V.2 + c.val, by omega⟩ with hzdef
    have hzVal : z.val = V.2 + c.val := by simp [hzdef]
    have hzV : MixedWindowContains V z := ⟨c, hzVal⟩
    have hsharedAll : ∀ s : Fin N, MixedWindowContains V s →
        MixedWindowContains T s → ∀ as ts : Fin m,
        s.val = V.2 + as.val → s.val = T.2 + ts.val →
        ¬ (T.1.1 ao < T.1.1 ts ∧ T.1.1 ts < T.1.1 bo) := by
      intro s hsV hsT as ts hsA hsT hmiddleT
      have hsLt : s.val < N := s.isLt
      have htsShared : ts ∈ Shared := by
        simp only [hShareddef, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      exact hnoSharedMiddle ts htsShared hmiddleT
    by_cases hcShared : T.2 - V.2 ≤ c.val
    · set tc : Fin m := ⟨c.val - (T.2 - V.2), by omega⟩ with htcdef
      have htcVal : tc.val = c.val - (T.2 - V.2) := by simp [htcdef]
      have htcShared : tc ∈ Shared := by
        simp only [hShareddef, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      have hzT : MixedWindowContains T z := ⟨tc, by
        simp only [hzVal, htcVal]
        omega⟩
      have hTa : T.1.1 ao < T.1.1 tc := by
        rcases lt_trichotomy (T.1.1 ao) (T.1.1 tc) with h | heq | h
        · exact h
        · have haoTc : ao = tc := T.1.1.injective heq
          have havc : av = c := by
            have hvals := congrArg Fin.val haoTc
            simp only [htcVal] at hvals
            apply Fin.ext
            simp only [havVal]
            omega
          rw [havc] at hmiddle
          omega
        · exact (mixed_rank_not_reverse M V T hVM hT hirr a z
            av c ao tc haA hzVal haVal
            (by simp only [hzVal, htcVal]; omega)
            hmiddle.1 h).elim
      have hcTb : T.1.1 tc < T.1.1 bo := by
        rcases lt_trichotomy (T.1.1 tc) (T.1.1 bo) with h | heq | h
        · exact h
        · have hboTc : bo = tc := T.1.1.injective heq.symm
          have hbvc : bv = c := by
            have hvals := congrArg Fin.val hboTc
            simp only [htcVal] at hvals
            apply Fin.ext
            simp only [hbvVal]
            omega
          rw [hbvc] at hmiddle
          omega
        · exact (mixed_rank_not_reverse M V T hVM hT hirr z b
            c bv tc bo hzVal hbA
            (by simp only [hzVal, htcVal]; omega)
            hbVal hmiddle.2 h).elim
      exact hnoSharedMiddle tc htcShared ⟨hTa, hcTb⟩
    · have hzne : z ≠ y := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [hzVal] at hval
        omega
      have hyTpos : y.val = T.2 + ty.val := by
        have hyfirst : y.val = T.2 + (y.val - T.2) := by omega
        rw [htyVal]
        exact hyfirst
      have hinc := mixed_twoWindow_sharedInterval_incomparable
          M V T hV hT hirr a b z y av bv c ao bo ty
          haA hbA hzVal haVal hbVal hyTpos
          hmiddle.1 hmiddle.2 haoTy hTybo hsharedAll
      rcases hchainTwo z hzV hzne with hzy | hyz
      · exact hinc.1 hzy
      · exact hinc.2 hyz

  have hconsecutive : MixedWindowConsecutivePair V a b :=
    ⟨⟨T.2 - V.2 + ao.val, by omega⟩,
     ⟨T.2 - V.2 + bo.val, by omega⟩,
     by simp only [hadef, Fin.val_mk]; omega,
     by simp only [hbdef, Fin.val_mk]; omega,
     hVaVb, hnoVOnlyMiddle⟩
  have hTpair : T ∈ ({V, T} : Finset (MixedMark B)) := by simp
  have haPairY : MixedWindowPosetLess
      ({V, T} : Finset (MixedMark B)) a y :=
    Relation.TransGen.single
      ⟨T, hTpair, ao, ty, haVal, hyTyPos, haoTy⟩
  have hyPairB : MixedWindowPosetLess
      ({V, T} : Finset (MixedMark B)) y b :=
    Relation.TransGen.single
      ⟨T, hTpair, ty, bo, hyTyPos, hbVal, hTybo⟩
  have haOld : a.val < L := by
    simp only [hadef]
    omega
  have hbOld : b.val < L := by
    simp only [hbdef]
    omega
  have haxNe : a ≠ x := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [hadef] at hval
    omega
  have hxbNe : x ≠ b := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [hbdef] at hval
    omega
  have hxOldL : x.val < L := by omega
  have hax : MixedWindowPosetLess M a x := by
    rcases hchainPred a x haOld hxOldL haxNe with h | h
    · exact mixedWindowPosetLess_mono hsubPred h
    · exact (hxy.1
        ((mixedWindowPosetLess_mono hsubPred h).trans
          (mixedWindowPosetLess_mono hsubTwo haPairY))).elim
  have hxb : MixedWindowPosetLess M x b := by
    rcases hchainPred x b hxOldL hbOld hxbNe with h | h
    · exact mixedWindowPosetLess_mono hsubPred h
    · exact (hxy.2
        ((mixedWindowPosetLess_mono hsubTwo hyPairB).trans
          (mixedWindowPosetLess_mono hsubPred h))).elim
  exact ⟨a, b, ⟨haSharedV, haT⟩, ⟨hbSharedV, hbT⟩,
    ⟨hxOld, hax, hxb, hconsecutive⟩, haPairY, hyPairB,
    ⟨ao, bo, ty, haVal, hbVal, hyTyPos, haoTy, hTybo⟩⟩

/-- The manuscript's first failed extension reaches a literal contradiction
with the assumed two-window chain condition.  The adjacent shared bounds are
first transported to the predecessor cluster; its occupied-gap induction then
supplies an earlier window and interior position, and the shared-position
geometry leaves that interior position incomparable with the genuinely new
position. -/
theorem mixed_pairCriterion_firstFailedGap_twoWindow_contradiction
    {m N L : ℕ} {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (T V : MixedMark B)
    (hT : T ∈ M) (hTfinal : T.2 = N - m)
    (hV : V ∈ M.erase T) (hVpred : V.2 = L - m)
    (hcluster : ClusterStarts m L (mixedSelectedStarts (M.erase T)))
    (hboundPred : ∀ z ∈ M.erase T, z.2 + m ≤ L)
    (hchainPred : ∀ p q : Fin N,
      p.val < L →
      q.val < L →
      p ≠ q →
        MixedWindowPosetLess (M.erase T) p q ∨
        MixedWindowPosetLess (M.erase T) q p)
    (x y : Fin N) (hxOld : x.val < V.2) (hyNew : L ≤ y.val)
    (hxy : ¬ MixedWindowPosetLess M x y ∧
      ¬ MixedWindowPosetLess M y x)
    (hTV : V.2 ≤ T.2 ∧ T.2 < V.2 + m)
    (hyT : T.2 ≤ y.val ∧ y.val < T.2 + m)
    (hchainTwo : ∀ q : Fin N, MixedWindowContains V q → q ≠ y →
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) q y ∨
      MixedWindowPosetLess (n := N) ({V, T} : Finset (MixedMark B)) y q)
    (hirr : ∀ z : Fin N, ¬ MixedWindowPosetLess M z z)
    (hLN : L ≤ N)
    (hchainTwoWindows : ∀ R : MixedMark B, R ∈ M.erase T →
      R.2 < T.2 → T.2 < R.2 + m →
      ∀ p q : Fin N,
        (MixedWindowContains R p ∨ MixedWindowContains T p) →
        (MixedWindowContains R q ∨ MixedWindowContains T q) →
        p ≠ q →
          MixedWindowPosetLess (n := N)
            ({R, T} : Finset (MixedMark B)) p q ∨
          MixedWindowPosetLess (n := N)
            ({R, T} : Finset (MixedMark B)) q p) :
    False := by
  classical
  have hVL : V.2 + m = L := by omega
  have hsubPred : M.erase T ⊆ M := Finset.erase_subset T M
  rcases mixed_pairCriterion_adjacentSharedOccupiedGap M hm hfirst hlast
      T V hT hTfinal hV hVpred hcluster hboundPred hchainPred x y hxOld hyNew
      hxy hTV hyT hchainTwo hirr hLN with
    ⟨u, v, hA, hB, hgap, huyPair, hyvPair, hgeom⟩
  rcases hA with ⟨huV, huT⟩
  rcases hB with ⟨hvV, hvT⟩
  rcases hgap with
    ⟨hxOutside, hux, hxv, cv, dv, huVvalGap, hvVvalGap, huv, hnone⟩
  rcases hgeom with
    ⟨ta, tb, ty, huTval, hvTval, hyTval, huaTy, hTyvb⟩
  have htaLt : ta.val < m := ta.isLt
  have htbLt : tb.val < m := tb.isLt
  have hxL : x.val < L := by omega
  have huL : u.val < L := by omega
  have hvL : v.val < L := by omega
  have hirrPred : ∀ p : Fin L,
      ¬ MixedWindowPosetLess (M.erase T) p p := by
    intro p hp
    exact hirr
      (⟨p.val, Nat.lt_of_lt_of_le p.isLt hLN⟩ : Fin N)
      (mixedWindowPosetLess_mono hsubPred
        (mixedWindowPosetLess_castCarrier_le (M.erase T) hLN hp))
  have huxPred : MixedWindowPosetLess (M.erase T) u x :=
    mixedWindowPosetLess_old_to_old_eraseFinal M V T hT hV hVL.symm
      hTV.1 hboundPred hirr huL hxL hux
  have hxvPred : MixedWindowPosetLess (M.erase T) x v :=
    mixedWindowPosetLess_old_to_old_eraseFinal M V T hT hV hVL.symm
      hTV.1 hboundPred hirr hxL hvL hxv
  have huxL : MixedWindowPosetLess (M.erase T)
      (⟨u.val, huL⟩ : Fin L) (⟨x.val, hxL⟩ : Fin L) :=
    mixedWindowPosetLess_restrictCarrier (M.erase T) hboundPred
      huL hxL huxPred
  have hxvL : MixedWindowPosetLess (M.erase T)
      (⟨x.val, hxL⟩ : Fin L) (⟨v.val, hvL⟩ : Fin L) :=
    mixedWindowPosetLess_restrictCarrier (M.erase T) hboundPred
      hxL hvL hxvPred
  have hgapL : MixedOccupiedFinalGap (M.erase T) V
      (⟨x.val, hxL⟩ : Fin L) (⟨u.val, huL⟩ : Fin L)
      (⟨v.val, hvL⟩ : Fin L) :=
    ⟨hxOutside, huxL, hxvL, cv, dv, by
      simpa only [Fin.val_mk] using huVvalGap, by
      simpa only [Fin.val_mk] using hvVvalGap, huv, hnone⟩
  rcases mixed_chain_occupiedGap_witness L (M.erase T) hm hcluster
      hirrPred V hV hVpred (⟨x.val, hxL⟩ : Fin L)
      (⟨u.val, huL⟩ : Fin L) (⟨v.val, hvL⟩ : Fin L) hgapL with
    ⟨R, hRerase, ar, br, cr, huR, hvR, harc, hcrb, hcrBound⟩
  have hRmem : R ∈ M.erase T := (Finset.mem_erase.mp hRerase).2
  have hRbound := hboundPred R hRmem
  have huRN : u.val = R.2 + ar.val := by
    simpa only [Fin.val_mk] using huR
  have hvRN : v.val = R.2 + br.val := by
    simpa only [Fin.val_mk] using hvR
  set z : Fin N := ⟨R.2 + cr.val, by omega⟩ with hzdef
  have hzRN : z.val = R.2 + cr.val := by simp [hzdef]
  have hRgeometry : ∃ a b c : Fin m,
      u.val = R.2 + a.val ∧ v.val = R.2 + b.val ∧
      z.val = R.2 + c.val ∧
      R.1.1 a < R.1.1 c ∧ R.1.1 c < R.1.1 b :=
    ⟨ar, br, cr, huRN, hvRN, hzRN, harc, hcrb⟩
  have hTgeometry : ∃ a b c : Fin m,
      u.val = T.2 + a.val ∧ v.val = T.2 + b.val ∧
      y.val = T.2 + c.val ∧
      T.1.1 a < T.1.1 c ∧ T.1.1 c < T.1.1 b :=
    ⟨ta, tb, ty, huTval, hvTval, hyTval, huaTy, hTyvb⟩
  have hsharedV : ∀ s : Fin N, MixedWindowContains R s →
      MixedWindowContains T s → MixedWindowContains V s := by
    intro s hsR hsT
    rcases hsR with ⟨rr, hr⟩
    rcases hsT with ⟨tt, ht⟩
    have hrrLt : rr.val < m := rr.isLt
    have hlower : V.2 ≤ s.val := by omega
    have hupper : s.val < V.2 + m := by
      have hsRend : s.val < R.2 + m := by omega
      exact Nat.lt_of_lt_of_le hsRend (hRbound.trans_eq hVL.symm)
    have hoffLt : s.val - V.2 < m := by omega
    have hoffEq : V.2 + (s.val - V.2) = s.val :=
      (Nat.add_comm V.2 (s.val - V.2)).trans (Nat.sub_add_cancel hlower)
    exact ⟨⟨s.val - V.2, hoffLt⟩, hoffEq.symm⟩
  have hinc := mixed_pairCriterion_sharedGap_incomparable M R T V
    hRmem hT hV hirr u v z y hRgeometry hTgeometry
    ⟨cv, dv, huVvalGap, hvVvalGap, huv, hnone⟩ hsharedV
  have hzne : z ≠ y := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [hzRN] at hval
    omega
  have hzR : MixedWindowContains R z := ⟨cr, hzRN.symm⟩
  have hyTmem : MixedWindowContains T y := ⟨ty, hyTval⟩
  have hRstart : R.2 < T.2 := by omega
  have hoverlap : T.2 < R.2 + m := by omega
  rcases hchainTwoWindows R hRmem hRstart hoverlap z y
    (Or.inl hzR) (Or.inr hyTmem) hzne with h | h
  · exact hinc.1 h
  · exact hinc.2 h

end

section

/-! ### Strong induction on the number of windows -/

/-- The manuscript's right-hand side for `lem:paircriterion`: every consistent
overlapping pair is total on the physical positions actually covered by the two
windows.  This is deliberately weaker than asking `{A,C}` to be a chain on all
ambient positions. -/
def SatisfiesMixedLocalizedTwoWindowChain
    {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ {N : ℕ} (M : Finset (MixedMark B)),
    ClusterStarts m N (mixedSelectedStarts M) →
    (∀ p : Fin N, ¬ MixedWindowPosetLess M p p) →
      ∀ A C : MixedMark B, A ∈ M → C ∈ M →
        A.2 < C.2 → C.2 < A.2 + m →
        ∀ p q : Fin N,
          (MixedWindowContains A p ∨ MixedWindowContains C p) →
          (MixedWindowContains A q ∨ MixedWindowContains C q) →
          p ≠ q →
            MixedWindowPosetLess (n := N)
              ({A, C} : Finset (MixedMark B)) p q ∨
            MixedWindowPosetLess (n := N)
              ({A, C} : Finset (MixedMark B)) q p

/-- The base case has one selected physical window.  Distinct positions are
compared by the total order of that literal permutation. -/
theorem mixed_pairCriterion_singleWindow_chain
    {m : ℕ} {B : Finset (Pattern m)} (M : Finset (MixedMark B))
    (hS : ClusterStarts m m (mixedSelectedStarts M)) :
    MixedWindowPosetIsChain (n := m) M := by
  intro p q hpq
  classical
  have hzero : 0 ∈ mixedSelectedStarts M := hS.2.1
  rcases Finset.mem_image.mp hzero with ⟨z, hzM, hzstart⟩
  have hstart : z.2 = 0 := hzstart
  set a : Fin m := ⟨p.val, p.isLt⟩ with hadef
  set b : Fin m := ⟨q.val, q.isLt⟩ with hbdef
  have hpz : p.val = z.2 + a.val := by
    simp [hadef, hstart]
  have hqz : q.val = z.2 + b.val := by
    simp [hbdef, hstart]
  rcases lt_trichotomy (z.1.1 a) (z.1.1 b) with hlt | heq | hgt
  · exact Or.inl (Relation.TransGen.single
      ⟨z, hzM, a, b, hpz, hqz, hlt⟩)
  · exfalso
    have hab : a = b := z.1.1.injective heq
    have hval := congrArg Fin.val hab
    simp only [hadef, hbdef, Fin.val_mk] at hval
    exact hpq (Fin.ext hval)
  · exact Or.inr (Relation.TransGen.single
      ⟨z, hzM, b, a, hqz, hpz, hgt⟩)

/-- The full manuscript two-window criterion.  Every overlapping pair is only
required to be a chain on positions physically covered by those two windows;
the conclusion is totality on the complete mixed-cluster carrier. -/
theorem mixed_pairCriterion_twoWindow_chain
    {m : ℕ} (N : ℕ) {B : Finset (Pattern m)}
    (M : Finset (MixedMark B)) (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm)
    (hS : ClusterStarts m N (mixedSelectedStarts M))
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess M p p)
    (htwo : ∀ A C : MixedMark B, A ∈ M → C ∈ M →
      A.2 < C.2 → C.2 < A.2 + m →
      ∀ p q : Fin N,
        (MixedWindowContains A p ∨ MixedWindowContains C p) →
        (MixedWindowContains A q ∨ MixedWindowContains C q) →
        p ≠ q →
          MixedWindowPosetLess (n := N)
            ({A, C} : Finset (MixedMark B)) p q ∨
          MixedWindowPosetLess (n := N)
            ({A, C} : Finset (MixedMark B)) q p) :
    MixedWindowPosetIsChain (n := N) M := by
  induction N using Nat.strong_induction_on generalizing M with
  | h N ih =>
  classical
  rcases Nat.lt_or_ge m N with hmN | hmN
  · have hbound : ∀ z ∈ M, z.2 + m ≤ N := by
      intro z hz
      exact hS.2.2.2.1 z.2 (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    rcases mixed_cluster_erase_final_mark M hmN hS hirr hbound with
      ⟨p, T, hT, hTstart, hpPred, hnext, hcluster, hirrErase, hboundErase⟩
    have hL : p + m < N := by omega
    have hLN : p + m ≤ N := by omega

    have hVstartRaw : p + m - m ∈
        mixedSelectedStarts (M.erase T) := hcluster.2.2.1
    have hVstart : p ∈ mixedSelectedStarts (M.erase T) := by
      simpa using hVstartRaw
    rcases Finset.mem_image.mp hVstart with ⟨V, hVerase, hVstartEq⟩
    have hVp : V.2 = p := hVstartEq
    have hVpred : V.2 = (p + m) - m := by omega
    have hVM : V ∈ M := (Finset.mem_erase.mp hVerase).2

    have hpStartM : p ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨V, hVM, hVp⟩
    have hTStartM : T.2 ∈ mixedSelectedStarts M :=
      Finset.mem_image.mpr ⟨T, hT, rfl⟩
    have hnoBetween : ∀ k ∈ mixedSelectedStarts M,
        ¬ (p < k ∧ k < T.2) := by
      intro k hk hbetween
      have hle := hnext k hk hbetween.1
      omega
    have hoverlapFinal : T.2 < p + m :=
      hS.2.2.2.2 p hpStartM T.2 hTStartM (by omega) hnoBetween
    have hTV : V.2 ≤ T.2 ∧ T.2 < V.2 + m := by omega
    have hVTstrict : V.2 < T.2 := by
      by_contra hle
      have hstartEq : V.2 = T.2 := by omega
      have hmarkEq : V = T :=
        acyclic_mixed_mark_unique_start M hbound hirr hVM hT hstartEq
      exact (Finset.mem_erase.mp hVerase).1 hmarkEq

    have htwoPred : ∀ A C : MixedMark B,
        A ∈ M.erase T → C ∈ M.erase T → A.2 < C.2 → C.2 < A.2 + m →
        ∀ r s : Fin (p + m),
          (MixedWindowContains A r ∨ MixedWindowContains C r) →
          (MixedWindowContains A s ∨ MixedWindowContains C s) →
          r ≠ s →
            MixedWindowPosetLess (n := p + m)
              ({A, C} : Finset (MixedMark B)) r s ∨
            MixedWindowPosetLess (n := p + m)
              ({A, C} : Finset (MixedMark B)) s r := by
      intro A C hA hC hAC hoverlap r s hr hs hne
      have hAM : A ∈ M := (Finset.mem_erase.mp hA).2
      have hCM : C ∈ M := (Finset.mem_erase.mp hC).2
      set rN : Fin N := ⟨r.val, Nat.lt_of_lt_of_le r.isLt hLN⟩ with hrNdef
      set sN : Fin N := ⟨s.val, Nat.lt_of_lt_of_le s.isLt hLN⟩ with hsNdef
      have hrN : MixedWindowContains A rN ∨
          MixedWindowContains C rN := by
        rcases hr with h | h
        · rcases h with ⟨a, ha⟩
          exact Or.inl ⟨a, by simp only [hrNdef]; exact ha⟩
        · rcases h with ⟨a, ha⟩
          exact Or.inr ⟨a, by simp only [hrNdef]; exact ha⟩
      have hsN : MixedWindowContains A sN ∨
          MixedWindowContains C sN := by
        rcases hs with h | h
        · rcases h with ⟨a, ha⟩
          exact Or.inl ⟨a, by simp only [hsNdef]; exact ha⟩
        · rcases h with ⟨a, ha⟩
          exact Or.inr ⟨a, by simp only [hsNdef]; exact ha⟩
      have hneN : rN ≠ sN := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [hrNdef, hsNdef, Fin.val_mk] at hval
        exact hne (Fin.ext hval)
      have hpairBound : ∀ W ∈ ({A, C} : Finset (MixedMark B)),
          W.2 + m ≤ p + m := by
        intro W hW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with hWA | hWC
        · rw [hWA]
          exact hboundErase A hA
        · rw [hWC]
          exact hboundErase C hC
      rcases htwo A C hAM hCM hAC hoverlap rN sN hrN hsN hneN with h | h
      · exact Or.inl (mixedWindowPosetLess_restrictCarrier
          (n := p + m) (N := N)
          ({A, C} : Finset (MixedMark B)) hpairBound
          (by show r.val < p + m; exact r.isLt)
          (by show s.val < p + m; exact s.isLt) h)
      · exact Or.inr (mixedWindowPosetLess_restrictCarrier
          (n := p + m) (N := N)
          ({A, C} : Finset (MixedMark B)) hpairBound
          (by show s.val < p + m; exact s.isLt)
          (by show r.val < p + m; exact r.isLt) h)

    have hchainL := ih (p + m) hL (M.erase T) hcluster hirrErase htwoPred
    have hchainPredN : ∀ r s : Fin N,
        r.val < p + m → s.val < p + m → r ≠ s →
          MixedWindowPosetLess (M.erase T) r s ∨
          MixedWindowPosetLess (M.erase T) s r := by
      intro r s hr hs hne
      have hneL : (⟨r.val, hr⟩ : Fin (p + m)) ≠
          (⟨s.val, hs⟩ : Fin (p + m)) := by
        intro heq
        have hval := congrArg Fin.val heq
        exact hne (Fin.ext hval)
      rcases hchainL ⟨r.val, hr⟩ ⟨s.val, hs⟩ hneL with h | h
      · exact Or.inl (mixedWindowPosetLess_castCarrier_le
          (M.erase T) hLN h)
      · exact Or.inr (mixedWindowPosetLess_castCarrier_le
          (M.erase T) hLN h)

    have hchainTwoV : ∀ y : Fin N,
        T.2 ≤ y.val → y.val < T.2 + m →
        ∀ q : Fin N, MixedWindowContains V q → q ≠ y →
          MixedWindowPosetLess (n := N)
            ({V, T} : Finset (MixedMark B)) q y ∨
          MixedWindowPosetLess (n := N)
            ({V, T} : Finset (MixedMark B)) y q := by
      intro y hyTlower hyTupper q hqV hqy
      have hyOffset : y.val - T.2 < m := by omega
      exact htwo V T hVM hT hVTstrict hTV.2 q y
        (Or.inl hqV)
        (Or.inr ⟨⟨y.val - T.2, hyOffset⟩,
          by show y.val = T.2 + (y.val - T.2); omega⟩) hqy

    have hcross : ∀ x y : Fin N,
        x.val < p + m → p + m ≤ y.val →
        x ≠ y →
        ¬ MixedWindowPosetLess M x y ∧
        ¬ MixedWindowPosetLess M y x → False := by
      intro x y hxOld hyNew hne hxy
      have hyT : T.2 ≤ y.val ∧ y.val < T.2 + m := by
        have hyN := y.isLt
        omega
      by_cases hxBefore : x.val < V.2
      · exact mixed_pairCriterion_firstFailedGap_twoWindow_contradiction
          M hm hfirst hlast T V hT hTstart hVerase hVpred hcluster
          hboundErase hchainPredN x y hxBefore hyNew hxy hTV hyT
          (hchainTwoV y hyT.1 hyT.2) hirr hLN
          (fun R hR hRstart hoverlap q r hq hr hrq =>
            htwo R T ((Finset.mem_erase.mp hR).2) hT hRstart hoverlap
              q r hq hr hrq)
      · have hxVge : V.2 ≤ x.val := by omega
        have hxOffset : x.val - V.2 < m := by omega
        have hxV : MixedWindowContains V x :=
          ⟨⟨x.val - V.2, hxOffset⟩,
            by show x.val = V.2 + (x.val - V.2); omega⟩
        have hsubTwo : ({V, T} : Finset (MixedMark B)) ⊆ M := by
          intro W hW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hW
          rcases hW with rfl | rfl
          · exact hVM
          · exact hT
        rcases hchainTwoV y hyT.1 hyT.2 x hxV hne with h | h
        · exact hxy.1 (mixedWindowPosetLess_mono hsubTwo h)
        · exact hxy.2 (mixedWindowPosetLess_mono hsubTwo h)

    intro x y hxy
    by_contra hnot
    have hpxy : ¬ MixedWindowPosetLess M x y := fun h => hnot (Or.inl h)
    have hypx : ¬ MixedWindowPosetLess M y x := fun h => hnot (Or.inr h)
    rcases Nat.lt_or_ge x.val (p + m) with hxOld | hxNew
    · rcases Nat.lt_or_ge y.val (p + m) with hyOld | hyNew
      · rcases hchainPredN x y hxOld hyOld hxy with h | h
        · exact hnot (Or.inl (mixedWindowPosetLess_mono
            (Finset.erase_subset T M) h))
        · exact hnot (Or.inr (mixedWindowPosetLess_mono
            (Finset.erase_subset T M) h))
      · exact hcross x y hxOld hyNew
          hxy
          ⟨hpxy, hypx⟩
    · rcases Nat.lt_or_ge y.val (p + m) with hyOld | hyNew
      · exact hcross y x hyOld hxNew
          hxy.symm
          ⟨hypx, hpxy⟩
      · have hxN := x.isLt
        have hyN := y.isLt
        have hTend : T.2 + m = N := by
          rw [hTstart]
          omega
        have hxLower : T.2 ≤ x.val := by omega
        have hyLower : T.2 ≤ y.val := by omega
        have hxOffset : x.val - T.2 < m := by omega
        have hyOffset : y.val - T.2 < m := by omega
        set a : Fin m := ⟨x.val - T.2, hxOffset⟩ with hadef
        set b : Fin m := ⟨y.val - T.2, hyOffset⟩ with hbdef
        have hpT : x.val = T.2 + a.val := by
          simp only [hadef, Fin.val_mk]
          have hxsub := Nat.sub_add_cancel hxLower
          omega
        have hqT : y.val = T.2 + b.val := by
          simp only [hbdef, Fin.val_mk]
          have hysub := Nat.sub_add_cancel hyLower
          omega
        rcases lt_trichotomy (T.1.1 a) (T.1.1 b) with hlt | heq | hgt
        · exact hpxy (Relation.TransGen.single
            ⟨T, hT, a, b, hpT, hqT, hlt⟩)
        · exfalso
          have hab : a = b := T.1.1.injective heq
          have hval := congrArg Fin.val hab
          simp only [hadef, hbdef, Fin.val_mk] at hval
          have hxyval : x.val = y.val := by omega
          exact hxy (Fin.ext hxyval)
        · exact hypx (Relation.TransGen.single
            ⟨T, hT, b, a, hqT, hpT, hgt⟩)

  · have hmle : m ≤ N := hS.1
    have hNm : N = m := by omega
    rw [hNm] at hS ⊢
    exact mixed_pairCriterion_singleWindow_chain M hS

/-- Exact family-level packaging of manuscript `lem:paircriterion`.  The
forward implication is restriction of a chain cluster to any two of its marks;
the reverse implication is the strong-induction producer above. -/
theorem mixed_pairCriterion_twoWindow_iff
    {m : ℕ} {B : Finset (Pattern m)} (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    IsMixedChainFamily B ↔
      SatisfiesMixedLocalizedTwoWindowChain B := by
  constructor
  · intro hchain N M hS hirr A C hA hC hAC hoverlap p q hp hq hne
    set d : ℕ := C.2 - A.2 with hddef
    have hdpos : 0 < d := by omega
    have hdm : d < m := by omega
    have hCd : C.2 = A.2 + d := by omega
    have hCN : C.2 + m ≤ N := by
      exact hS.2.2.2.1 C.2
        (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    set A0 : MixedMark B := (A.1, 0) with hA0def
    set C0 : MixedMark B := (C.1, d) with hC0def
    set P : Finset (MixedMark B) := {A0, C0} with hPdef
    have hPstarts : mixedSelectedStarts P = {0, d} := by
      simp [hPdef, mixedSelectedStarts, hA0def, hC0def]
    have hPcluster : ClusterStarts m (d + m) (mixedSelectedStarts P) := by
      rw [hPstarts]
      refine ⟨Nat.le_add_left m d, by simp, by simp, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · omega
        · omega
      · intro i j hi hj _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with hi0 | hid
        · rcases hj with hj0 | hjd
          · omega
          · omega
        · rcases hj with hj0 | hjd
          · omega
          · omega
    have hPairSubM : ({A, C} : Finset (MixedMark B)) ⊆ M := by
      intro W hW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl
      · exact hA
      · exact hC
    have hstepTranslate : ∀ x y : Fin (d + m),
        MixedWindowChainLess P x y →
        MixedWindowChainLess (n := N)
          ({A, C} : Finset (MixedMark B))
          (⟨A.2 + x.val, by
            have hxlt : x.val < d + m := x.isLt
            have := hCN
            omega⟩ : Fin N)
          (⟨A.2 + y.val, by
            have hylt : y.val < d + m := y.isLt
            have := hCN
            omega⟩ : Fin N) := by
      intro x y hxy
      rcases hxy with ⟨z, hz, u, v, hx, hy, hlt⟩
      simp only [hPdef, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzA | hzC
      · subst hzA
        simp only [hA0def] at hx hy hlt
        refine ⟨A, by simp, u, v, ?_, ?_, hlt⟩
        · show A.2 + x.val = A.2 + u.val
          omega
        · show A.2 + y.val = A.2 + v.val
          omega
      · subst hzC
        simp only [hC0def] at hx hy hlt
        refine ⟨C, by simp, u, v, ?_, ?_, hlt⟩
        · show A.2 + x.val = C.2 + u.val
          omega
        · show A.2 + y.val = C.2 + v.val
          omega
    have hrelTranslate : ∀ x y : Fin (d + m),
        MixedWindowPosetLess P x y →
        MixedWindowPosetLess (n := N)
          ({A, C} : Finset (MixedMark B))
          (⟨A.2 + x.val, by
            have hxlt : x.val < d + m := x.isLt
            have := hCN
            omega⟩ : Fin N)
          (⟨A.2 + y.val, by
            have hylt : y.val < d + m := y.isLt
            have := hCN
            omega⟩ : Fin N) := by
      intro x y hxy
      induction hxy with
      | single h =>
          exact Relation.TransGen.single (hstepTranslate _ _ h)
      | tail _ hchain ih =>
          exact Relation.TransGen.trans ih
            (Relation.TransGen.single (hstepTranslate _ _ hchain))
    have hPirr : ∀ x : Fin (d + m), ¬ MixedWindowPosetLess P x x := by
      intro x hx
      refine hirr ⟨A.2 + x.val, by
        have hxlt : x.val < d + m := x.isLt
        have := hCN
        omega⟩
        (mixedWindowPosetLess_mono hPairSubM ?_)
      exact hrelTranslate x x hx
    have hpcontained : A.2 ≤ p.val ∧ p.val < A.2 + (d + m) := by
      rcases hp with hAwin | hCwin
      · rcases hAwin with ⟨a, ha⟩
        have := a.isLt
        constructor <;> omega
      · rcases hCwin with ⟨a, ha⟩
        have := a.isLt
        omega
    have hqcontained : A.2 ≤ q.val ∧ q.val < A.2 + (d + m) := by
      rcases hq with hAwin | hCwin
      · rcases hAwin with ⟨a, ha⟩
        have := a.isLt
        constructor <;> omega
      · rcases hCwin with ⟨a, ha⟩
        have := a.isLt
        omega
    have hp0ne : (⟨p.val - A.2, by omega⟩ : Fin (d + m)) ≠
        (⟨q.val - A.2, by omega⟩ : Fin (d + m)) := by
      intro heq
      have hval : p.val - A.2 = q.val - A.2 := by
        simpa using congrArg Fin.val heq
      exact hne (Fin.ext (by omega))
    have hpq0 := hchain (N := d + m) P hPcluster hPirr _ _ hp0ne
    have hpeq : p = ⟨A.2 + (p.val - A.2), by
      have := hpcontained
      omega⟩ := by
      apply Fin.ext
      simp
      omega
    have hqeq : q = ⟨A.2 + (q.val - A.2), by
      have := hqcontained
      omega⟩ := by
      apply Fin.ext
      simp
      omega
    rw [hpeq, hqeq]
    rcases hpq0 with h | h
    · exact Or.inl (hrelTranslate _ _ h)
    · exact Or.inr (hrelTranslate _ _ h)
  · intro h N M hS hirr
    exact mixed_pairCriterion_twoWindow_chain N M hm hfirst hlast hS hirr
      (h M hS hirr)

end

section

/-! ### Translation to two windows starting at zero and the given shift -/

/-- Acyclicity of a two-mark mixed system forces the two actual patterns to
agree on the physical overlap.  A disagreement would immediately give a strict
two-edge cycle through the same two physical positions. -/
theorem mixedWindowPosetLess_irrefl_twoWindow_sharedCompatible
    {m N : ℕ} {B : Finset (Pattern m)} (A C : MixedMark B)
    (hoverlap : A.2 < C.2) (hoverlapEnd : C.2 < A.2 + m)
    (hAN : A.2 + m ≤ N) (hCN : C.2 + m ≤ N)
    (hirr : ∀ p : Fin N, ¬ MixedWindowPosetLess
      ({A, C} : Finset (MixedMark B)) p p) :
    MixedTwoWindowSharedCompatible A C hoverlap := by
  classical
  have _hCNUsed := hCN
  clear hCN
  by_contra hnotCompat
  have hex : ∃ a b : Fin m,
      C.2 ≤ A.2 + a.val ∧ C.2 ≤ A.2 + b.val ∧
      ¬ (A.1.1 a < A.1.1 b ↔
        C.1.1 ⟨A.2 + a.val - C.2, by omega⟩ <
        C.1.1 ⟨A.2 + b.val - C.2, by omega⟩) := by
    by_contra hall
    refine hnotCompat ?_
    intro a b ha hb
    by_contra hiff
    exact hall ⟨a, b, ha, hb, hiff⟩
  obtain ⟨a, b, haLower, hbLower, hiff⟩ := hex
  let toOld : Fin m → Fin N := fun x =>
    ⟨A.2 + x.val, by have := x.isLt; omega⟩
  have holdPos : ∀ x : Fin m,
      (toOld x).val = A.2 + x.val := by
    intro x
    change (Fin.mk (A.2 + x.val) _ : Fin N).val = A.2 + x.val
    rfl
  have holdEdge : ∀ x y : Fin m, A.1.1 x < A.1.1 y →
      MixedWindowChainLess ({A, C} : Finset (MixedMark B))
        (toOld x) (toOld y) := by
    intro x y hxy
    exact ⟨A, by simp, x, y, holdPos x, holdPos y, hxy⟩
  have hnewEdgeShared : ∀ x y : Fin m,
      C.2 ≤ A.2 + x.val → C.2 ≤ A.2 + y.val →
      C.1.1 ⟨A.2 + x.val - C.2, by omega⟩ <
      C.1.1 ⟨A.2 + y.val - C.2, by omega⟩ →
      MixedWindowChainLess ({A, C} : Finset (MixedMark B))
        (toOld x) (toOld y) := by
    intro x y hx hy hxy
    refine ⟨C, by simp,
      ⟨A.2 + x.val - C.2, by omega⟩,
      ⟨A.2 + y.val - C.2, by omega⟩, ?_, ?_, hxy⟩
    · rw [holdPos x]
      rw [Nat.add_comm C.2 (A.2 + x.val - C.2), Nat.sub_add_cancel hx]
    · rw [holdPos y]
      rw [Nat.add_comm C.2 (A.2 + y.val - C.2), Nat.sub_add_cancel hy]
  rcases lt_trichotomy (A.1.1 a) (A.1.1 b) with hA | hAeq | hB
  · rcases lt_trichotomy
        (C.1.1 ⟨A.2 + a.val - C.2, by omega⟩)
        (C.1.1 ⟨A.2 + b.val - C.2, by omega⟩) with hC | hCeq | hCrev
    · exact hiff ⟨fun _ => hC, fun _ => hA⟩
    · have hidx :
        (⟨A.2 + a.val - C.2, by omega⟩ : Fin m) =
        ⟨A.2 + b.val - C.2, by omega⟩ := C.1.1.injective hCeq
      have hval := congrArg Fin.val hidx
      have hval : A.2 + a.val - C.2 =
          A.2 + b.val - C.2 := by
        simpa using hval
      have hcancelA : A.2 + a.val - C.2 + C.2 =
          A.2 + a.val := Nat.sub_add_cancel haLower
      have hcancelB : A.2 + b.val - C.2 + C.2 =
          A.2 + b.val := Nat.sub_add_cancel hbLower
      have hab : a = b := by omega
      subst hab
      exact absurd hA (lt_irrefl _)
    · exact hirr (toOld a)
          (Relation.TransGen.trans
            (Relation.TransGen.single
              (holdEdge a b hA))
            (Relation.TransGen.single
              (hnewEdgeShared b a hbLower haLower hCrev)))
  · have hab : a = b := A.1.1.injective hAeq
    subst hab
    exact hiff ⟨fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _)⟩
  · rcases lt_trichotomy
        (C.1.1 ⟨A.2 + a.val - C.2, by omega⟩)
        (C.1.1 ⟨A.2 + b.val - C.2, by omega⟩) with hC | hCeq | hCrev
    · exact hirr (toOld a)
        (Relation.TransGen.trans
          (Relation.TransGen.single
            (hnewEdgeShared a b haLower hbLower hC))
          (Relation.TransGen.single
            (holdEdge b a hB)))
    · exact hiff ⟨
        fun h => absurd (lt_trans h hB) (lt_irrefl _),
        fun h => by
          rw [← hCeq] at h
          exact absurd h (lt_irrefl _)⟩
    · exact hiff ⟨
        fun h => absurd (lt_trans h hB) (lt_irrefl _),
        fun h => absurd (lt_trans h hCrev) (lt_irrefl _)⟩

/-- The standalone two-start set `{0,d}` is the literal cluster carrier of
length `m+d`. -/
theorem clusterStarts_twoWindowZeroShift
    {m d : ℕ} (hdpos : 0 < d) (hdproper : d < m) :
    ClusterStarts m (m + d) ({0, d} : Finset ℕ) := by
  refine ⟨by omega, by simp, by simp, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · omega
    · omega
  · intro i j hi hj hij hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi0 | hid
    · rcases hj with hj0 | hjd
      · omega
      · omega
    · rcases hj with hj0 | hjd
      · omega
      · omega

/-- The manuscript two-window condition is exactly the standalone family
condition over all ordered pattern pairs and all positive proper shifts. -/
theorem mixed_localizedTwoWindow_iff_gapTestFamily
    {m : ℕ} {B : Finset (Pattern m)} (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    SatisfiesMixedLocalizedTwoWindowChain B ↔
      MixedAvailableTwoWindowLocalizedChainFamily B := by
  have _hfirstUsed := hfirst
  have _hlastUsed := hlast
  constructor
  · intro hlocalized A C d hA hC hdpos hdproper hoverlap hcompat
    set P : Finset (MixedMark B) := {A, C} with hP
    have hstarts : mixedSelectedStarts P = {0, d} := by
      rw [hP]
      simp [mixedSelectedStarts, hA, hC]
    have hcluster : ClusterStarts m (m + d) (mixedSelectedStarts P) := by
      rw [hstarts]
      exact clusterStarts_twoWindowZeroShift hdpos hdproper
    exact hlocalized P hcluster
      (mixedTwoWindowSharedCompatible_irrefl A C hoverlap (by omega) hcompat)
      A C (by rw [hP]; simp) (by rw [hP]; simp) hoverlap (by omega)
  · intro hstandalone N M hS hirr A C hA hC hoverlap hoverlapEnd p q hp hq hpq
    have hAN : A.2 + m ≤ N := by
      exact hS.2.2.2.1 A.2 (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
    have hCN : C.2 + m ≤ N := by
      exact hS.2.2.2.1 C.2 (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    have hpairSubM : ({A, C} : Finset (MixedMark B)) ⊆ M := by
      intro W hW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl
      · exact hA
      · exact hC
    have hpairAcyclic : ∀ r : Fin N, ¬ MixedWindowPosetLess
        ({A, C} : Finset (MixedMark B)) r r := by
      intro r hr
      exact hirr r (mixedWindowPosetLess_mono hpairSubM hr)
    have hcompat : MixedTwoWindowSharedCompatible A C hoverlap :=
      mixedWindowPosetLess_irrefl_twoWindow_sharedCompatible
        A C hoverlap hoverlapEnd hAN hCN
        hpairAcyclic
    set d : ℕ := C.2 - A.2 with hd
    have hdpos : 0 < d := by omega
    have hdproper : d < m := by omega
    have hCd : C.2 = A.2 + d := by omega
    have hcompat0 : MixedTwoWindowSharedCompatible
        ((A.1, 0) : MixedMark B) ((C.1, d) : MixedMark B) hdpos := by
      intro a b ha hb
      have hnumA : A.2 + a.val - C.2 = a.val - d := by omega
      have hnumB : A.2 + b.val - C.2 = b.val - d := by omega
      have hconvA :
          (⟨A.2 + a.val - C.2, by omega⟩ : Fin m) =
          ⟨a.val - d, by omega⟩ := Fin.ext hnumA
      have hconvB :
          (⟨A.2 + b.val - C.2, by omega⟩ : Fin m) =
          ⟨b.val - d, by omega⟩ := Fin.ext hnumB
      have hha : C.2 ≤ A.2 + a.val := by rw [hCd]; omega
      have hhb : C.2 ≤ A.2 + b.val := by rw [hCd]; omega
      have horig := hcompat a b hha hhb
      rw [hconvA, hconvB] at horig
      dsimp only at horig ⊢
      simp only [Nat.zero_add]
      exact horig
    set P : Finset (MixedMark B) :=
      {(A.1, 0), (C.1, d)} with hP
    have hchain : MixedTwoWindowLocalizedChain (N := m + d)
        ((A.1, 0) : MixedMark B) ((C.1, d) : MixedMark B) :=
      hstandalone ((A.1, 0) : MixedMark B) ((C.1, d) : MixedMark B) d
        rfl rfl hdpos hdproper hdpos hcompat0
    have hxmem : MixedWindowContains ((A.1, 0) : MixedMark B)
        (⟨p.val - A.2, by
          have hpWindow : p.val < C.2 + m := by
            rcases hp with ⟨a, ha⟩ | ⟨c, hc⟩
            · have haLt := a.isLt
              omega
            · have hcLt := c.isLt
              omega
          omega⟩ : Fin (m + d)) ∨
        MixedWindowContains ((C.1, d) : MixedMark B)
          (⟨p.val - A.2, by
            have hpWindow : p.val < C.2 + m := by
              rcases hp with ⟨a, ha⟩ | ⟨c, hc⟩
              · have haLt := a.isLt
                omega
              · have hcLt := c.isLt
                omega
            omega⟩ : Fin (m + d)) := by
      rcases hp with ⟨a, ha⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨a, ?_⟩
        show p.val - A.2 = 0 + a.val
        omega
      · refine Or.inr ⟨c, ?_⟩
        show p.val - A.2 = d + c.val
        omega
    have hymem : MixedWindowContains ((A.1, 0) : MixedMark B)
        (⟨q.val - A.2, by
          have hqWindow : q.val < C.2 + m := by
            rcases hq with ⟨a, ha⟩ | ⟨c, hc⟩
            · have haLt := a.isLt
              omega
            · have hcLt := c.isLt
              omega
          omega⟩ : Fin (m + d)) ∨
        MixedWindowContains ((C.1, d) : MixedMark B)
          (⟨q.val - A.2, by
            have hqWindow : q.val < C.2 + m := by
              rcases hq with ⟨a, ha⟩ | ⟨c, hc⟩
              · have haLt := a.isLt
                omega
              · have hcLt := c.isLt
                omega
            omega⟩ : Fin (m + d)) := by
      rcases hq with ⟨a, ha⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨a, ?_⟩
        show q.val - A.2 = 0 + a.val
        omega
      · refine Or.inr ⟨c, ?_⟩
        show q.val - A.2 = d + c.val
        omega
    have hpLower : A.2 ≤ p.val := by
      rcases hp with ⟨a, ha⟩ | ⟨c, hc⟩
      · have := a.isLt
        omega
      · have := c.isLt
        omega
    have hqLower : A.2 ≤ q.val := by
      rcases hq with ⟨a, ha⟩ | ⟨c, hc⟩
      · have := a.isLt
        omega
      · have := c.isLt
        omega
    have hstep : ∀ x y : Fin (m + d),
        MixedWindowChainLess P x y →
        MixedWindowChainLess (n := N) ({A, C} : Finset (MixedMark B))
          (⟨A.2 + x.val, by
            have hxLt := x.isLt
            omega⟩ : Fin N)
          (⟨A.2 + y.val, by
            have hyLt := y.isLt
            omega⟩ : Fin N) := by
      intro x y hxy
      obtain ⟨z, hz, u, v, hxz, hyv, hlt⟩ := hxy
      simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · refine ⟨A, by simp, u, v, ?_, ?_, hlt⟩
        · show A.2 + x.val = A.2 + u.val
          rw [hxz]
          simp
        · show A.2 + y.val = A.2 + v.val
          rw [hyv]
          simp
      · refine ⟨C, by simp, u, v, ?_, ?_, hlt⟩
        · show A.2 + x.val = C.2 + u.val
          rw [hCd, hxz]
          omega
        · show A.2 + y.val = C.2 + v.val
          rw [hCd, hyv]
          omega
    have htranslate : ∀ x y : Fin (m + d),
        MixedWindowPosetLess P x y →
        MixedWindowPosetLess (n := N) ({A, C} : Finset (MixedMark B))
          (⟨A.2 + x.val, by
            have hxLt := x.isLt
            omega⟩ : Fin N)
          (⟨A.2 + y.val, by
            have hyLt := y.isLt
            omega⟩ : Fin N) := by
      intro x y hxy
      induction hxy with
      | single h =>
          exact Relation.TransGen.single (hstep _ _ h)
      | tail _ hchain ih =>
          exact Relation.TransGen.trans ih
            (Relation.TransGen.single (hstep _ _ hchain))
    have hpeq : (⟨A.2 + (p.val - A.2), by omega⟩ : Fin N) = p := by
      refine Fin.ext ?_
      show A.2 + (p.val - A.2) = p.val
      omega
    have hqeq : (⟨A.2 + (q.val - A.2), by omega⟩ : Fin N) = q := by
      refine Fin.ext ?_
      show A.2 + (q.val - A.2) = q.val
      omega
    rcases hchain _ _ hxmem hymem (by
      intro heq
      apply hpq
      apply Fin.ext
      have hval : p.val - A.2 = q.val - A.2 := by
        simpa using congrArg Fin.val heq
      omega) with hxy | hyx
    · have htrans := htranslate _ _ hxy
      rw [hpeq, hqeq] at htrans
      exact Or.inl htrans
    · have htrans := htranslate _ _ hyx
      rw [hqeq, hpeq] at htrans
      exact Or.inr htrans

/-- Manuscript `thm:finite`'s finite structural test: with the literal family
endpoint orientation, arbitrary mixed chain families are equivalent to the
all-ordered-pairs/all-positive-proper-shifts shared-rank gap test. -/
theorem mixed_chainFamily_iff_sharedGapTestFamily
    {m : ℕ} {B : Finset (Pattern m)} (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    IsMixedChainFamily B ↔ SatisfiesMixedSharedGapTestFamily B :=
  Iff.trans
    (mixed_pairCriterion_twoWindow_iff hm hfirst hlast)
    (Iff.trans
      (mixed_localizedTwoWindow_iff_gapTestFamily hm hfirst hlast)
      (mixed_familyGapTest_allPairs_iff hm hfirst hlast).symm)

end

section

/-! ## Theorem 6.2, bounded tests for families -/

/-- A selected set containing occurrences of one family member has the same
strict window relation as the corresponding single-pattern carrier. -/
theorem singletonMember_mixedWindowChainLess_iff
    {m n : ℕ} {B : Finset (Pattern m)} (τ : PatternMember B)
    (M : Finset (MixedMark B))
    (hM : ∀ z ∈ M, z.1 = τ) (p q : Fin n) :
    MixedWindowChainLess M p q ↔
      WindowChainLess τ.1 (mixedSelectedStarts M) p q := by
  constructor
  · rintro ⟨z, hz, a, b, hp, hq, hlt⟩
    have hpattern : (z.1 : Pattern m) = τ.1 := by
      have := hM z hz
      exact congrArg Subtype.val this
    refine ⟨z.2, Finset.mem_image.mpr ⟨z, hz, rfl⟩, a, b, hp, hq, ?_⟩
    rw [← hpattern]
    exact hlt
  · rintro ⟨i, hi, a, b, hp, hq, hlt⟩
    obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hi
    rw [← hzi] at hp hq
    have hpattern : (z.1 : Pattern m) = τ.1 := by
      have := hM z hz
      exact congrArg Subtype.val this
    refine ⟨z, hz, a, b, hp, hq, ?_⟩
    rw [hpattern]
    exact hlt

/-- Transitive closure preserves the one-member carrier identity. -/
theorem singletonMember_mixedWindowPosetLess_iff
    {m n : ℕ} {B : Finset (Pattern m)} (τ : PatternMember B)
    (M : Finset (MixedMark B))
    (hM : ∀ z ∈ M, z.1 = τ) (p q : Fin n) :
    MixedWindowPosetLess M p q ↔
      WindowPosetLess τ.1 (mixedSelectedStarts M) p q := by
  constructor
  · intro h
    induction h with
    | single h =>
        exact Relation.TransGen.single
          ((singletonMember_mixedWindowChainLess_iff τ M hM _ _).mp h)
    | tail _ h ih =>
        exact Relation.TransGen.trans ih
          (Relation.TransGen.single
            ((singletonMember_mixedWindowChainLess_iff τ M hM _ _).mp h))
  · intro h
    induction h with
    | single h =>
        exact Relation.TransGen.single
          ((singletonMember_mixedWindowChainLess_iff τ M hM _ _).mpr h)
    | tail _ h ih =>
        exact Relation.TransGen.trans ih
          (Relation.TransGen.single
            ((singletonMember_mixedWindowChainLess_iff τ M hM _ _).mpr h))

/-- The degree-bounded family analogue of the finite structural coefficient
argument: through the manuscript length bound, every consistent oriented
mixed cluster is a chain. -/
theorem mixed_windowPosetIsChain_of_jointSingleRepeatTestThrough
    {m N : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    (hm : 2 ≤ m) (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hNL : N ≤ L) (r : PatternMember B → ℕ)
    {M : Finset (MixedMark B)}
    (hM : M ∈ mixedClusterMarkSets B N r) :
    MixedWindowPosetIsChain (n := N) M := by
  rcases Nat.lt_or_ge N 2 with hNlt | hN
  · intro p q hpq
    exact absurd (fun h => hpq (Fin.ext h)) (by
      have hp := p.isLt
      have hq := q.isLt
      omega)
  · by_contra hnot
    rcases mixedClusterCoefficient_pos_of_nonchain_markSet
        B hm hfirst r hM hnot with ⟨c, _hc0, hcpos⟩
    let zero : Fin (N - 1) := ⟨0, by omega⟩
    have hsymm :=
      jointSingleRepeatTestThrough_mixedClusterCoefficient_singleRepeat
        htest (by omega) hNL r c zero
    have hzero :=
      mixedClusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
        (N := N) B hm hN hfirst r
    change mixedClusterCoefficient B N (N - 1)
        (singleRepeatContent zero) r = 0 at hzero
    rw [hzero] at hsymm
    omega

/-- The bounded family tests plus the common first-value orientation force
the manuscript's common last-value orientation.  The witness is the literal
endpoint overlap `{0,m-1}`, not a reindexed carrier. -/
theorem patternLast_of_jointSingleRepeatTestThrough
    {m : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (htest : SatisfiesJointSingleRepeatTestThrough B L)
    (hm : 2 ≤ m)
    (hNL : 2 * m - 1 ≤ L)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (τ : PatternMember B) :
    τ.1 (patternLast hm) = patternLast hm := by
  classical
  set M : Finset (MixedMark B) :=
    {(τ, 0), (τ, m - 1)} with hMdef
  have hMsingle : ∀ z ∈ M, z.1 = τ := by
    intro z hz
    simp only [hMdef, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · simp
  have hMstarts : mixedSelectedStarts M = twoWindowStarts m := by
    rw [hMdef, mixedSelectedStarts]
    simp [twoWindowStarts]
  have hMcluster : ClusterStarts m (twoWindowLength m)
      (mixedSelectedStarts M) := by
    rw [hMstarts]
    exact twoWindowStarts_clusterStarts τ.1 hm
  have hoverlap : (0 : ℕ) < m - 1 := by omega
  have hoverlapEnd : m - 1 < 0 + m := by omega
  have hcompat : MixedTwoWindowSharedCompatible
      ((τ, 0) : MixedMark B) ((τ, m - 1) : MixedMark B) hoverlap := by
    intro a b ha hb
    have haval : a.val = m - 1 := by
      have := a.isLt
      omega
    have hbval : b.val = m - 1 := by
      have := b.isLt
      omega
    have hab : a = b := by
      apply Fin.ext
      omega
    subst b
    constructor
    · intro h
      exact absurd h (lt_irrefl _)
    · intro h
      exact absurd h (lt_irrefl _)
  have hirr : ∀ p : Fin (twoWindowLength m), ¬ MixedWindowPosetLess M p p := by
    intro p hp
    refine mixedTwoWindowSharedCompatible_irrefl
      ((τ, 0) : MixedMark B) ((τ, m - 1) : MixedMark B)
      hoverlap hoverlapEnd hcompat p ?_
    have hsub : M ⊆ ({(τ, 0), (τ, m - 1)} : Finset (MixedMark B)) := by
      rw [hMdef]
    exact mixedWindowPosetLess_mono hsub hp
  have hMmem : M ∈ mixedClusterMarkSets B (twoWindowLength m)
      (mixedMarkCounts M) := by
    refine (mem_mixedClusterMarkSets_iff B (twoWindowLength m)
      (mixedMarkCounts M) M).mpr
      ⟨?_, hMcluster, rfl, hirr⟩
    intro z hz
    rw [mem_mixedAvailableMarks_iff]
    rw [mem_availableStarts_iff]
    simp only [hMdef, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · show 0 + m ≤ twoWindowLength m
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega
    · show (m - 1) + m ≤ twoWindowLength m
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega
  have hMchain :=
    mixed_windowPosetIsChain_of_jointSingleRepeatTestThrough
      htest hm hfirst hNL (mixedMarkCounts M) hMmem
  have hchain : WindowPosetIsChain (n := twoWindowLength m)
      τ.1 (twoWindowStarts m) := by
    intro p q hpq
    have hpqM := hMchain p q hpq
    rcases hpqM with h | h
    · have hpqW :=
        (singletonMember_mixedWindowPosetLess_iff τ M hMsingle p q).mp h
      rw [hMstarts] at hpqW
      exact Or.inl hpqW
    · have hqpW :=
        (singletonMember_mixedWindowPosetLess_iff τ M hMsingle q p).mp h
      rw [hMstarts] at hqpW
      exact Or.inr hqpW
  rcases twoWindow_chain_endpoint_max τ.1 hm hchain with hfirstLast | hlast
  · have hne : patternFirst hm ≠ patternLast hm := by
      intro h
      have hval := congrArg Fin.val h
      simp [patternFirst, patternLast] at hval
      omega
    exact absurd ((hfirst τ).symm.trans hfirstLast) hne
  · exact hlast

/-- The bounded family coefficient argument gives the explicit finite
structural test in the direction used by manuscript `thm:finite`. -/
theorem sharedGapTestFamily_of_jointSingleRepeatTestThrough
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTestThrough B (2 * m - 1))
    (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    SatisfiesMixedSharedGapTestFamily B := by
  classical
  intro A C d hA hC hdpos hdproper hoverlap hcompat
  have hoverlapEnd : C.2 < A.2 + m := by omega
  set P : Finset (MixedMark B) := {A, C} with hP
  have hPstarts : mixedSelectedStarts P = {0, d} := by
    rw [hP, mixedSelectedStarts]
    simp [hA, hC]
  have hPcluster : ClusterStarts m (m + d) (mixedSelectedStarts P) := by
    rw [hPstarts]
    exact clusterStarts_twoWindowZeroShift hdpos hdproper
  have hPirr : ∀ p : Fin (m + d), ¬ MixedWindowPosetLess P p p :=
    mixedTwoWindowSharedCompatible_irrefl
      A C hoverlap hoverlapEnd hcompat
  have hPmem : P ∈ mixedClusterMarkSets B (m + d)
      (mixedMarkCounts P) := by
    refine (mem_mixedClusterMarkSets_iff B (m + d)
      (mixedMarkCounts P) P).mpr
      ⟨?_, hPcluster, rfl, hPirr⟩
    intro z hz
    rw [mem_mixedAvailableMarks_iff, mem_availableStarts_iff]
    simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · omega
    · omega
  have hPchain : MixedWindowPosetIsChain (n := m + d) P :=
    mixed_windowPosetIsChain_of_jointSingleRepeatTestThrough
      htest hm hfirst (by omega) (mixedMarkCounts P) hPmem
  have hlocalized : MixedTwoWindowLocalizedChain (N := m + d) A C := by
    intro p q hp hq hpq
    exact hPchain p q hpq
  exact (mixed_gapTest_twoWindow_localized_compatible_iff
    A C hm hoverlap hoverlapEnd (by omega) (by omega)
    hfirst hlast hcompat).mp hlocalized

/-- Family endpoint of manuscript `thm:finite`: bounded joint single-repeat
symmetry through the paper's length `2*m-1` implies literal joint stability
without first requiring the unrestricted all-degree test. -/
theorem isJointlyStable_of_jointSingleRepeatTestThrough
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesJointSingleRepeatTestThrough B (2 * m - 1))
    (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm) :
    IsJointlyStable B := by
  have hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm :=
    patternLast_of_jointSingleRepeatTestThrough htest hm (le_refl _) hfirst
  have hgap : SatisfiesMixedSharedGapTestFamily B :=
    sharedGapTestFamily_of_jointSingleRepeatTestThrough
      htest hm hfirst hlast
  have hchain : IsMixedChainFamily B :=
    (mixed_chainFamily_iff_sharedGapTestFamily hm hfirst hlast).mpr hgap
  exact hchain.isJointlyStable (by omega)

end

section

/-! ### The two-window bound for one pattern -/

/-- The degree-bounded single-repeat test is invariant under the manuscript's
literal value complement. -/
theorem satisfiesSingleRepeatTestThrough_complement
    {m L : ℕ} {σ : Pattern m}
    (htest : SatisfiesSingleRepeatTestThrough σ L) :
    SatisfiesSingleRepeatTestThrough (complementPattern σ) L := by
  intro d n s hn hd a b
  rw [occurrenceContentCount_complement,
    occurrenceContentCount_complement]
  simpa only [singleRepeatContent_rev] using
    htest d n s hn hd a.rev b.rev

/-- The bounded quotient argument at the literal endpoint overlap
`{0,m-1}` of length `2*m-1`. -/
theorem twoWindowStarts_windowPosetIsChain_of_boundedSingleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) :
    WindowPosetIsChain (n := twoWindowLength m)
      σ (twoWindowStarts m) := by
  by_contra hnot
  rcases clusterCoefficient_pos_singleRepeat_of_twoWindow_not_chain
      σ hm hnot with ⟨c, hcpos⟩
  let z : Fin (twoWindowLength m - 1) :=
    twoWindowFixedRankForbiddenLetter σ hm
  let π : Equiv.Perm (Fin (twoWindowLength m - 1)) :=
    Equiv.swap c z
  have hsymm := singleRepeatTestThrough_clusterCoefficient_permute_of_surviving
    (L := 2 * m - 1) htest (by omega)
    (n := twoWindowLength m) (by simp [twoWindowLength])
    (singleRepeatContent c) π (singleRepeatContent_quotientSurviving c) 2
  have hperm : permuteContent π (singleRepeatContent c) =
      singleRepeatContent z :=
    permuteContent_swap_singleRepeatContent c z
  rw [hperm] at hsymm
  have hzero :=
    clusterCoefficient_twoWindow_fixedRankForbidden_eq_zero σ hm
  rw [hzero] at hsymm
  omega

/-- The bounded tests through `2*m-1` already force the two extreme pattern
endpoints, using only the literal endpoint overlap. -/
theorem extreme_endpoints_of_boundedSingleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) :
    ({σ (patternFirst hm), σ (patternLast hm)} : Finset (Fin m)) =
      {patternFirst hm, patternLast hm} := by
  have hchain := twoWindowStarts_windowPosetIsChain_of_boundedSingleRepeatTest
    σ hm htest
  rcases twoWindow_chain_endpoint_min σ hm hchain with
      hfirstMin | hlastMin
  · rcases twoWindow_chain_endpoint_max σ hm hchain with
        hfirstMax | hlastMax
    · have hcontra : patternFirst hm = patternLast hm :=
        hfirstMin.symm.trans hfirstMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega
    · simp [hfirstMin, hlastMax]
  · rcases twoWindow_chain_endpoint_max σ hm hchain with
        hfirstMax | hlastMax
    · simp [hfirstMax, hlastMin, Finset.pair_comm]
    · have hcontra : patternFirst hm = patternLast hm :=
        hlastMin.symm.trans hlastMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega

/-- Endpoint orientation is also forced by the bounded test. -/
theorem endpoint_orientation_of_boundedSingleRepeatTest
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) :
    (σ (patternFirst hm) = patternFirst hm ∧
        σ (patternLast hm) = patternLast hm) ∨
      (σ (patternFirst hm) = patternLast hm ∧
        σ (patternLast hm) = patternFirst hm) := by
  have hend := extreme_endpoints_of_boundedSingleRepeatTest σ hm htest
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

/-- A literal cluster with exactly two physical starts has total length at
most `2*m-1`: its final start is positive and overlaps the first start. -/
theorem clusterStarts_card_two_le_twoWindowLength
    {m N : ℕ} {S : Finset ℕ}
    (hstarts : ClusterStarts m N S) (htwo : S.card = 2) :
    N ≤ 2 * m - 1 := by
  have hmN : m ≤ N := hstarts.1
  have h0 : 0 ∈ S := hstarts.2.1
  have hlast : N - m ∈ S := hstarts.2.2.1
  have hlastne : N - m ≠ 0 := by
    intro hzero
    have hsub : S ⊆ ({0} : Finset ℕ) := by
      intro k hk
      have hkbound : k + m ≤ N := hstarts.2.2.2.1 k hk
      simp
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  have hlastpos : 0 < N - m := by omega
  have hadj : ∀ k ∈ S, ¬ (0 < k ∧ k < N - m) := by
    intro k hk hkinterval
    have hsub : ({0, k, N - m} : Finset ℕ) ⊆ S := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact h0
      · exact hk
      · exact hlast
    have hcard := Finset.card_le_card hsub
    have h3 : ({0, k, N - m} : Finset ℕ).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr
        ⟨by omega, Ne.symm hlastne, by omega⟩
    rw [h3] at hcard
    omega
  have hoverlap := hstarts.2.2.2.2 0 h0 (N - m) hlast
    (by omega) hadj
  omega

/-- Every consistent oriented cluster of bounded host length is forced to be a
chain by the degree-bounded part of manuscript Lemma `lem:quotient`. -/
theorem cluster_windowPosetIsChain_of_boundedSingleRepeatTest_oriented
    {m N r : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    (hN : N ≤ 2 * m - 1)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (hcard : S.card = r)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  by_contra hnot
  have hmin : WindowPosetHasUniqueMinimum (n := N) σ S :=
    cluster_firstPosition_uniqueMinimum σ hm hfirst hstarts
  rcases clusterCoefficient_pos_of_nonchain_startSet σ hstarts hcard
      hirr hmin hnot with ⟨c, _hc0, hcpos⟩
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  let π : Equiv.Perm (Fin (N - 1)) := Equiv.swap c zero
  have hsymm := singleRepeatTestThrough_clusterCoefficient_permute_of_surviving
    (L := 2 * m - 1) htest (by omega) (n := N) (by omega)
    (singleRepeatContent c) π (singleRepeatContent_quotientSurviving c) r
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

/-- Exact bounded two-window coefficient endpoint for every literal two-start
cluster.  The automatic length bound is supplied by the preceding arithmetic
producer, so no hidden finite-test premise remains. -/
theorem twoWindowOverlap_windowPosetIsChain_of_boundedSingleRepeatTest_oriented
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (htwo : S.card = 2)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  exact cluster_windowPosetIsChain_of_boundedSingleRepeatTest_oriented
    σ hm htest hfirst
    (clusterStarts_card_two_le_twoWindowLength hstarts htwo)
    hstarts htwo hirr

/-- Exact single-pattern coefficient endpoint in manuscript Theorem
`thm:finite`: bounded symmetry through `2*m-1` forces every consistent
literal two-window overlap to be a chain, without assuming endpoint
orientation.  The reversed endpoint orientation is transported through the
literal value complement. -/
theorem twoWindowOverlap_windowPosetIsChain_of_boundedSingleRepeatTest
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1))
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (htwo : S.card = 2)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  rcases endpoint_orientation_of_boundedSingleRepeatTest σ hm htest with
      horiented | hreversed
  · exact twoWindowOverlap_windowPosetIsChain_of_boundedSingleRepeatTest_oriented
      σ hm htest horiented.1 hstarts htwo hirr
  · have htestComplement :
      SatisfiesSingleRepeatTestThrough (complementPattern σ) (2 * m - 1) :=
      satisfiesSingleRepeatTestThrough_complement htest
    have hfirstComplement :
        complementPattern σ (patternFirst hm) = patternFirst hm :=
      complementPattern_first_eq_first_of_reversed_endpoints
        σ hm hreversed.1
    have hirrComplement : ∀ p : Fin N,
        ¬ WindowPosetLess (complementPattern σ) S p p := by
      intro p hp
      exact hirr p
        ((windowPosetLess_complement_iff σ S p p).mp hp)
    have hchainComplement :=
      cluster_windowPosetIsChain_of_boundedSingleRepeatTest_oriented
        (complementPattern σ) hm htestComplement hfirstComplement
        (clusterStarts_card_two_le_twoWindowLength hstarts htwo)
        hstarts htwo hirrComplement
    exact (windowPosetIsChain_complement_iff σ S).mp
      hchainComplement

end

section

/-! ### Singleton families -/

/-- On a one-pattern family, a mixed generator is exactly the corresponding
single-pattern generator. -/
theorem singleton_mixedWindowChainLess_iff
    {m n : ℕ} (σ : Pattern m)
    (M : Finset (MixedMark ({σ} : Finset (Pattern m))))
    (p q : Fin n) :
    MixedWindowChainLess M p q ↔
      WindowChainLess σ (mixedSelectedStarts M) p q := by
  constructor
  · rintro ⟨z, hz, a, b, hp, hq, hlt⟩
    have hpattern : (z.1 : Pattern m) = σ := by
      have hmem : (z.1 : Pattern m) ∈ ({σ} : Finset (Pattern m)) := z.1.2
      exact Finset.mem_singleton.mp hmem
    have ha : z.1.1 a = σ a := congrArg (fun τ : Pattern m => τ a) hpattern
    have hb : z.1.1 b = σ b := congrArg (fun τ : Pattern m => τ b) hpattern
    refine ⟨z.2, Finset.mem_image.mpr ⟨z, hz, rfl⟩, a, b, hp, hq, ?_⟩
    rw [← ha, ← hb]
    exact hlt
  · rintro ⟨i, hi, a, b, hp, hq, hlt⟩
    obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hi
    rw [← hzi] at hp hq
    have hpattern : (z.1 : Pattern m) = σ := by
      have hmem : (z.1 : Pattern m) ∈ ({σ} : Finset (Pattern m)) := z.1.2
      exact Finset.mem_singleton.mp hmem
    have ha : z.1.1 a = σ a := congrArg (fun τ : Pattern m => τ a) hpattern
    have hb : z.1.1 b = σ b := congrArg (fun τ : Pattern m => τ b) hpattern
    refine ⟨z, hz, a, b, hp, hq, ?_⟩
    rw [ha, hb]
    exact hlt

/-- Transitive closure preserves the one-pattern carrier identity. -/
theorem singleton_mixedWindowPosetLess_iff
    {m n : ℕ} (σ : Pattern m)
    (M : Finset (MixedMark ({σ} : Finset (Pattern m))))
    (p q : Fin n) :
    MixedWindowPosetLess M p q ↔
      WindowPosetLess σ (mixedSelectedStarts M) p q := by
  constructor
  · intro h
    induction h with
    | single h =>
        exact Relation.TransGen.single
          ((singleton_mixedWindowChainLess_iff σ M _ _).mp h)
    | tail _ h ih =>
        exact Relation.TransGen.trans ih
          (Relation.TransGen.single
            ((singleton_mixedWindowChainLess_iff σ M _ _).mp h))
  · intro h
    induction h with
    | single h =>
        exact Relation.TransGen.single
          ((singleton_mixedWindowChainLess_iff σ M _ _).mpr h)
    | tail _ h ih =>
        exact Relation.TransGen.trans ih
          (Relation.TransGen.single
            ((singleton_mixedWindowChainLess_iff σ M _ _).mpr h))

/-- The literal mixed-chain condition for `{σ}` is `IsChainPattern σ`.  The
selected start set and acyclicity premise are carried unchanged. -/
theorem singleton_mixedChainFamily_iff
    {m : ℕ} (σ : Pattern m) :
    IsMixedChainFamily ({σ} : Finset (Pattern m)) ↔ IsChainPattern σ := by
  constructor
  · intro hmixed N S hstarts hirr
    set mark : PatternMember ({σ} : Finset (Pattern m)) :=
      ⟨σ, by simp⟩ with hmark
    set M : Finset (MixedMark ({σ} : Finset (Pattern m))) :=
      S.image fun i => (mark, i) with hM
    have hMstarts : mixedSelectedStarts M = S := by
      rw [hM, mixedSelectedStarts, Finset.image_image]
      simp
    have hirrM : ∀ p : Fin N, ¬ MixedWindowPosetLess M p p := by
      intro p hp
      have hpS :=
        (singleton_mixedWindowPosetLess_iff σ M p p).mp hp
      rw [hMstarts] at hpS
      exact hirr p hpS
    have hchain := hmixed M (by
      rw [hMstarts]
      exact hstarts) hirrM
    intro p q hpq
    rcases hchain p q hpq with h | h
    · have hpqS :=
        (singleton_mixedWindowPosetLess_iff σ M p q).mp h
      rw [hMstarts] at hpqS
      exact Or.inl hpqS
    · have hqpS :=
        (singleton_mixedWindowPosetLess_iff σ M q p).mp h
      rw [hMstarts] at hqpS
      exact Or.inr hqpS
  · intro hchain N M hstarts hirr
    have hirrS : ∀ p : Fin N,
        ¬ WindowPosetLess σ (mixedSelectedStarts M) p p := by
      intro p hp
      exact hirr p
        ((singleton_mixedWindowPosetLess_iff σ M p p).mpr hp)
    have hchainS := hchain hstarts hirrS
    intro p q hpq
    rcases hchainS p q hpq with h | h
    · exact Or.inl
        ((singleton_mixedWindowPosetLess_iff σ M p q).mpr h)
    · exact Or.inr
        ((singleton_mixedWindowPosetLess_iff σ M q p).mpr h)

end

section

/-! ### The single-pattern test in both orientations -/

/-- The chain-pattern predicate is invariant under the paper's literal value
complement. -/
theorem isChainPattern_complement_iff
    {m : ℕ} (σ : Pattern m) :
    IsChainPattern (complementPattern σ) ↔ IsChainPattern σ := by
  constructor
  · intro h N S hstarts hirr
    exact (windowPosetIsChain_complement_iff σ S).mp
      (h hstarts (fun p hp => hirr p
        ((windowPosetLess_complement_iff σ S p p).mp hp)))
  · intro h N S hstarts hirr
    exact (windowPosetIsChain_complement_iff σ S).mpr
      (h hstarts (fun p hp => hirr p
        ((windowPosetLess_complement_iff σ S p p).mpr hp)))

/-- Internal oriented producer: under the literal first/last orientation, the
bounded tests through `2*m-1` imply the finite shared-rank gap-test family. -/
theorem singleton_sharedGapTestFamily_of_boundedSingleRepeatTest_oriented
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    (hlast : σ (patternLast hm) = patternLast hm) :
    SatisfiesMixedSharedGapTestFamily ({σ} : Finset (Pattern m)) := by
  classical
  have hBfirst : ∀ τ : PatternMember ({σ} : Finset (Pattern m)),
      τ.1 (patternFirst hm) = patternFirst hm := by
    intro τ
    have hpattern : (τ.1 : Pattern m) = σ :=
      Finset.mem_singleton.mp τ.2
    have hvalue : τ.1 (patternFirst hm) =
        σ (patternFirst hm) :=
      congrArg (fun τ : Pattern m => τ (patternFirst hm)) hpattern
    rw [hvalue]
    exact hfirst
  have hBlast : ∀ τ : PatternMember ({σ} : Finset (Pattern m)),
      τ.1 (patternLast hm) = patternLast hm := by
    intro τ
    have hpattern : (τ.1 : Pattern m) = σ :=
      Finset.mem_singleton.mp τ.2
    have hvalue : τ.1 (patternLast hm) =
        σ (patternLast hm) :=
      congrArg (fun τ : Pattern m => τ (patternLast hm)) hpattern
    rw [hvalue]
    exact hlast
  intro A C d hA hC hdpos hdproper hoverlap hcompat
  have hoverlapEnd : C.2 < A.2 + m := by omega
  set P : Finset (MixedMark ({σ} : Finset (Pattern m))) :=
    {A, C} with hP
  have hPstarts : mixedSelectedStarts P = {0, d} := by
    rw [hP]
    simp [mixedSelectedStarts, hA, hC]
  have hstarts : ClusterStarts m (m + d) ({0, d} : Finset ℕ) :=
    clusterStarts_twoWindowZeroShift hdpos hdproper
  have hcard : ({0, d} : Finset ℕ).card = 2 := by
    exact Finset.card_pair_eq_two_iff.mpr (by omega)
  have hirrMixed : ∀ p : Fin (m + d), ¬ MixedWindowPosetLess P p p :=
    mixedTwoWindowSharedCompatible_irrefl
      A C hoverlap hoverlapEnd hcompat
  have hirrWindow : ∀ p : Fin (m + d),
      ¬ WindowPosetLess σ ({0, d} : Finset ℕ) p p := by
    intro p hp
    have hpMixed : MixedWindowPosetLess P p p := by
      rw [← hPstarts] at hp
      exact (singleton_mixedWindowPosetLess_iff σ P p p).mpr hp
    exact hirrMixed p hpMixed
  have hchainWindow :=
    twoWindowOverlap_windowPosetIsChain_of_boundedSingleRepeatTest
      σ hm htest hstarts hcard hirrWindow
  have hlocalized : MixedTwoWindowLocalizedChain (N := m + d) A C := by
    intro p q hp hq hpq
    have hchainP : MixedWindowPosetIsChain (n := m + d) P := by
      intro r s hrs
      rcases hchainWindow r s hrs with h | h
      · refine Or.inl ?_
        have hwindow : WindowPosetLess σ (mixedSelectedStarts P) r s := by
          rw [hPstarts]
          exact h
        exact (singleton_mixedWindowPosetLess_iff σ P r s).mpr hwindow
      · refine Or.inr ?_
        have hwindow : WindowPosetLess σ (mixedSelectedStarts P) s r := by
          rw [hPstarts]
          exact h
        exact (singleton_mixedWindowPosetLess_iff σ P s r).mpr hwindow
    exact hchainP p q hpq
  exact (mixed_gapTest_twoWindow_localized_compatible_iff
    A C hm hoverlap hoverlapEnd (by omega) (by omega)
    hBfirst hBlast hcompat).mp hlocalized

/-- Oriented packaging through the mixed pair criterion.  This is kept
separate so that the reversed-endpoint case can reuse it on the literal
complement without changing the single-pattern carrier. -/
theorem isChainPattern_of_boundedSingleRepeatTestThrough_oriented
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    (hlast : σ (patternLast hm) = patternLast hm) :
    IsChainPattern σ := by
  have hgap :=
    singleton_sharedGapTestFamily_of_boundedSingleRepeatTest_oriented
      σ hm htest hfirst hlast
  have hmixed : IsMixedChainFamily ({σ} : Finset (Pattern m)) :=
    (mixed_chainFamily_iff_sharedGapTestFamily hm
      (fun τ => by
        have hpattern : (τ.1 : Pattern m) = σ :=
          Finset.mem_singleton.mp τ.2
        have hvalue : τ.1 (patternFirst hm) =
            σ (patternFirst hm) :=
          congrArg (fun τ : Pattern m => τ (patternFirst hm)) hpattern
        rw [hvalue]
        exact hfirst)
      (fun τ => by
        have hpattern : (τ.1 : Pattern m) = σ :=
          Finset.mem_singleton.mp τ.2
        have hvalue : τ.1 (patternLast hm) =
            σ (patternLast hm) :=
          congrArg (fun τ : Pattern m => τ (patternLast hm)) hpattern
        rw [hvalue]
        exact hlast)).mpr hgap
  intro N S hstarts hirr
  exact (singleton_mixedChainFamily_iff σ).mp hmixed
    hstarts hirr

/-- Single-pattern endpoint of manuscript `thm:finite`: bounded symmetry
through `2*m-1` implies the literal arbitrary-cluster chain-pattern
predicate. -/
theorem isChainPattern_of_boundedSingleRepeatTestThrough
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) :
    IsChainPattern σ := by
  rcases endpoint_orientation_of_boundedSingleRepeatTest σ hm htest with
    horiented | hreversed
  · have hgap :=
      singleton_sharedGapTestFamily_of_boundedSingleRepeatTest_oriented
        σ hm htest horiented.1 horiented.2
    have hmixed : IsMixedChainFamily ({σ} : Finset (Pattern m)) :=
      (mixed_chainFamily_iff_sharedGapTestFamily hm
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternFirst hm) =
              σ (patternFirst hm) :=
            congrArg (fun τ : Pattern m => τ (patternFirst hm)) hpattern
          rw [hvalue]
          exact horiented.1)
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternLast hm) =
              σ (patternLast hm) :=
            congrArg (fun τ : Pattern m => τ (patternLast hm)) hpattern
          rw [hvalue]
          exact horiented.2)).mpr hgap
    intro N S hstarts hirr
    exact (singleton_mixedChainFamily_iff σ).mp hmixed hstarts hirr
  · have htestComplement :
      SatisfiesSingleRepeatTestThrough
        (complementPattern σ) (2 * m - 1) :=
      satisfiesSingleRepeatTestThrough_complement htest
    have hfirstComplement :
        complementPattern σ (patternFirst hm) = patternFirst hm :=
      complementPattern_first_eq_first_of_reversed_endpoints
        σ hm hreversed.1
    have hlastComplement :
        complementPattern σ (patternLast hm) = patternLast hm := by
      rw [complementPattern_apply, hreversed.2]
      apply Fin.ext
      simp [patternFirst, patternLast]
    have hgapComp :=
      singleton_sharedGapTestFamily_of_boundedSingleRepeatTest_oriented
        (complementPattern σ) hm htestComplement
        hfirstComplement hlastComplement
    have hmixedComp : IsMixedChainFamily
        ({complementPattern σ} : Finset (Pattern m)) :=
      (mixed_chainFamily_iff_sharedGapTestFamily hm
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = complementPattern σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternFirst hm) =
              complementPattern σ (patternFirst hm) :=
            congrArg
              (fun τ : Pattern m => τ (patternFirst hm)) hpattern
          rw [hvalue]
          exact hfirstComplement)
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = complementPattern σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternLast hm) =
              complementPattern σ (patternLast hm) :=
            congrArg
              (fun τ : Pattern m => τ (patternLast hm)) hpattern
          rw [hvalue]
          exact hlastComplement)).mpr hgapComp
    intro N S hstarts hirr
    have hirrComp : ∀ p : Fin N,
        ¬ WindowPosetLess (complementPattern σ) S p p := by
      intro p hp
      exact hirr p
        ((windowPosetLess_complement_iff σ S p p).mp hp)
    have hchainComp : WindowPosetIsChain
        (n := N) (complementPattern σ) S :=
      (singleton_mixedChainFamily_iff (complementPattern σ)).mp
        hmixedComp hstarts hirrComp
    exact (windowPosetIsChain_complement_iff σ S).mp hchainComp

end

section

/-! ## Corollary 6.3, second binomial moments -/

/-- The literal sum in manuscript equation `eq:momenttest`. -/
noncomputable def secondMomentContentCount {m : ℕ} (σ : Pattern m)
    (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ∑ w ∈ wordsWithContent n d k,
    Nat.choose (occurrenceCount σ w) 2

/-- The moment in `eq:momenttest` is exactly the existing second marked
coefficient of `F_σ(x,1+t)`. -/
theorem secondMomentContentCount_eq_markedCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    secondMomentContentCount σ n d k =
      markedCoefficient (n := n) σ k 2 := by
  rw [secondMomentContentCount, markedCoefficient_eq_sum_choose]

/-- Exact support relabeling for every finite marked degree, expressed at
the existing binomial-transform coefficients. -/
theorem markedCoefficient_eq_supportStandard
    {m n d r : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    markedCoefficient (n := n) σ k r =
      markedCoefficient (n := n) σ (supportStandardContent k) r := by
  rw [markedCoefficient_eq_sum_occurrenceContentCount_choose,
    markedCoefficient_eq_sum_occurrenceContentCount_choose]
  apply Finset.sum_congr rfl
  intro s _
  rw [occurrenceContentCount_eq_supportStandard σ k]

/-- Exact bounded form of the second-moment hypothesis in `cor:moments`.
Only the position of the doubled letter is allowed to vary. -/
def SatisfiesSecondMomentTestThrough {m : ℕ} (σ : Pattern m) (L : ℕ) : Prop :=
  ∀ (d n : ℕ), n ≤ L → 1 ≤ d → ∀ a b : Fin d,
    secondMomentContentCount σ n d (singleRepeatContent a) =
      secondMomentContentCount σ n d (singleRepeatContent b)

/-- Equivalent marked-series form of the bounded second-moment hypothesis. -/
theorem satisfiesSecondMomentTestThrough_markedCoefficient_two
    {m L : ℕ} {σ : Pattern m}
    (htest : SatisfiesSecondMomentTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (hd : 1 ≤ d) (a b : Fin d) :
    markedCoefficient (n := n) σ (singleRepeatContent a) 2 =
      markedCoefficient (n := n) σ (singleRepeatContent b) 2 := by
  simpa only [secondMomentContentCount_eq_markedCoefficient] using
    htest d n hn hd a b

/-- The bounded second-moment tests make the degree-two marked coefficient
symmetric on every quotient-surviving content. -/
theorem secondMomentTestThrough_markedCoefficient_two_permute_of_surviving
    {m L : ℕ} {σ : Pattern m}
    (htest : SatisfiesSecondMomentTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    markedCoefficient (n := n) σ k 2 =
      markedCoefficient (n := n) σ (permuteContent π k) 2 := by
  unfold SatisfiesSecondMomentTestThrough at htest
  rcases hk with hk | hk
  · have hcard : (contentSupport (permuteContent π k)).card =
        (contentSupport k).card :=
      contentSupport_card_permuteContent π k
    calc markedCoefficient (n := n) σ k 2 =
        markedCoefficient (n := n) σ (supportStandardContent k) 2 :=
      markedCoefficient_eq_supportStandard σ k
      _ = markedCoefficient (n := n) σ
            (supportStandardContent (permuteContent π k)) 2 := by
            have hstdk := supportStandardContent_eq_allOne_of_squarefree hk
            have hstdl := supportStandardContent_eq_allOne_of_squarefree
              (squarefree_permuteContent π hk)
            rw [hstdk, hstdl, hcard]
      _ = markedCoefficient (n := n) σ (permuteContent π k) 2 :=
        (markedCoefficient_eq_supportStandard σ (permuteContent π k)).symm
  · have hcard : (contentSupport (permuteContent π k)).card =
        (contentSupport k).card :=
      contentSupport_card_permuteContent π k
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hk with
      ⟨a, hka⟩
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble
        (oneDouble_permuteContent π hk) with ⟨b, hkb⟩
    have hpos : 1 ≤ (contentSupport k).card := by
      obtain ⟨j, hjtwo, -⟩ := hk
      apply Finset.card_pos.mpr
      exact ⟨j, mem_contentSupport_iff.mpr (by omega)⟩
    let b' : Fin (contentSupport k).card := Fin.cast hcard b
    have htestab := htest (contentSupport k).card n hn hpos a b'
    rw [secondMomentContentCount_eq_markedCoefficient,
      secondMomentContentCount_eq_markedCoefficient] at htestab
    have hcast : markedCoefficient (n := n) σ
        (singleRepeatContent b') 2 =
        markedCoefficient (n := n) σ (singleRepeatContent b) 2 := by
      rw [markedCoefficient_eq_sum_occurrenceContentCount_choose,
        markedCoefficient_eq_sum_occurrenceContentCount_choose]
      apply Finset.sum_congr rfl
      intro s _
      rw [occurrenceContentCount_castAlphabet σ hcard.symm]
      congr 2
      funext j
      simp [singleRepeatContent, b']
    calc markedCoefficient (n := n) σ k 2 =
        markedCoefficient (n := n) σ (supportStandardContent k) 2 :=
      markedCoefficient_eq_supportStandard σ k
      _ = markedCoefficient (n := n) σ (singleRepeatContent a) 2 := by rw [hka]
      _ = markedCoefficient (n := n) σ (singleRepeatContent b) 2 := by
            exact htestab.trans hcast
      _ = markedCoefficient (n := n) σ
            (supportStandardContent (permuteContent π k)) 2 := by rw [hkb]
      _ = markedCoefficient (n := n) σ (permuteContent π k) 2 :=
        (markedCoefficient_eq_supportStandard σ (permuteContent π k)).symm

/-- The singleton-head part of the manuscript inversion preserves the
second-moment symmetry on every surviving content. -/
theorem secondMomentTestThrough_e1ConvolutionCoefficient_two_permute
    {m L : ℕ} {σ : Pattern m}
    (htest : SatisfiesSecondMomentTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    e1ConvolutionCoefficient σ n k 2 =
      e1ConvolutionCoefficient σ n (permuteContent π k) 2 := by
  unfold SatisfiesSecondMomentTestThrough at htest
  cases n with
  | zero => rfl
  | succ n =>
      simp only [e1ConvolutionCoefficient]
      nth_rewrite 2 [← Equiv.sum_comp π]
      apply Fintype.sum_congr
      intro a
      simp only [permuteContent, Equiv.symm_apply_apply]
      by_cases ha : 0 < k a
      · rw [ite_eq_left ha, ite_eq_left ha, removeSingletonContent_permute]
        exact secondMomentTestThrough_markedCoefficient_two_permute_of_surviving
          htest (Nat.le_trans (Nat.le_succ n) hn)
          (removeSingletonContent k a) π
          (quotientSurviving_of_le hk (by
            intro j
            by_cases hja : j = a
            · simp [removeSingletonContent, hja]
            · simp [removeSingletonContent, hja]))
      · rw [ite_eq_right ha, ite_eq_right ha]

end

section

/-! ### The zero-mark and one-mark cluster terms -/

/-- There are no literal zero-mark clusters: a genuine cluster start set is
nonempty.  This is the paper's `C_0=0` boundary. -/
theorem clusterCoefficient_zero_marks_eq_zero
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    clusterCoefficient σ n d k 0 = 0 := by
  classical
  have hempty : clusterStartSets m n 0 = ∅ := by
    ext S
    constructor
    · intro hS
      rcases (mem_clusterStartSets_iff S).mp hS with ⟨hstarts, hcard⟩
      have hzero : (0 : ℕ) ∈ S := hstarts.2.1
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hcard
      rw [hSempty] at hzero
      simp at hzero
    · intro hS
      exact absurd hS (by simp)
  unfold clusterCoefficient clusterCoefficientPairs
  rw [hempty]
  simp

/-- Away from the pattern length there is no one-mark literal cluster: the
required first and last starts would already be distinct. -/
theorem clusterCoefficient_oneMark_eq_zero_of_ne
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (hne : n ≠ m) :
    clusterCoefficient σ n d k 1 = 0 := by
  classical
  have hempty : clusterStartSets m n 1 = ∅ := by
    ext S
    constructor
    · intro hS
      rcases (mem_clusterStartSets_iff S).mp hS with ⟨hstarts, hcard⟩
      exfalso
      have hmle : m ≤ n := hstarts.1
      by_cases hlast : n - m = 0
      · exact hne (by omega)
      · have hfirst : (0 : ℕ) ∈ S := hstarts.2.1
        have hsecond : n - m ∈ S := hstarts.2.2.1
        have hsub : ({0, n - m} : Finset ℕ) ⊆ S := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact hfirst
          · exact hsecond
        have hcardtwo : ({0, n - m} : Finset ℕ).card = 2 :=
          Finset.card_pair (Ne.symm hlast)
        have hle := Finset.card_le_card hsub
        rw [hcardtwo] at hle
        have hcardone : S.card = 1 := hcard
        omega
    · intro hS
      simp at hS
  unfold clusterCoefficient clusterCoefficientPairs
  rw [hempty]
  simp

/-- At the pattern length, the one-mark cluster coefficient is exactly `e_m`
for every pattern.  The selected occurrence is one strict labeling of a
singleton window, not a pattern-specific carrier substitution. -/
theorem clusterCoefficient_oneMark_eq_elementary
    {m d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    clusterCoefficient σ m d k 1 =
      elementaryContentCoefficient m k := by
  classical
  have hsets : clusterStartSets m m 1 =
      ({({0} : Finset ℕ)} : Finset (Finset ℕ)) := by
    ext S
    constructor
    · intro hS
      rcases (mem_clusterStartSets_iff S).mp hS with ⟨hstarts, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
      have h0 : i = 0 := by
        have hmem : (0 : ℕ) ∈ ({i} : Finset ℕ) := by
          rw [← hi]
          exact hstarts.2.1
        have hi0 : 0 = i := by simpa using hmem
        exact hi0.symm
      subst i
      rw [hi]
      simp
    · intro hS
      rw [Finset.mem_singleton] at hS
      subst hS
      exact (mem_clusterStartSets_iff ({0} : Finset ℕ)).mpr
        ⟨clusterStarts_at_pattern_length_iff.mpr rfl, rfl⟩
  have hchain : WindowPosetIsChain (n := m) σ ({0} : Finset ℕ) := by
    intro p q hpq
    rcases lt_trichotomy (σ p) (σ q) with hlt | heq | hgt
    · exact Or.inl (Relation.TransGen.single
        ⟨0, by simp, p, q, (Nat.zero_add _).symm,
          (Nat.zero_add _).symm, hlt⟩)
    · exact absurd (σ.injective heq) hpq
    · exact Or.inr (Relation.TransGen.single
        ⟨0, by simp, q, p, (Nat.zero_add _).symm,
          (Nat.zero_add _).symm, hgt⟩)
  rw [clusterCoefficient_eq_sum_strictWindowLabelContentCount, hsets]
  simp only [Finset.sum_singleton]
  exact strictWindowLabelContentCount_eq_elementary σ {0}
    (singleton_windowPosetLess_irrefl σ 0) hchain k

/-- The literal degree-one cluster coefficient is symmetric for every
pattern, using the paper's exact `C_1=e_m` boundary. -/
theorem clusterCoefficient_oneMark_permute
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) :
    clusterCoefficient σ n d k 1 =
      clusterCoefficient σ n d (permuteContent π k) 1 := by
  by_cases hnm : n = m
  · subst n
    rw [clusterCoefficient_oneMark_eq_elementary,
      clusterCoefficient_oneMark_eq_elementary,
      elementaryContentCoefficient_permute]
  · rw [clusterCoefficient_oneMark_eq_zero_of_ne σ k hnm,
    clusterCoefficient_oneMark_eq_zero_of_ne σ (permuteContent π k)
      hnm]

end

section

/-! ### Geometric series for the singleton contribution -/

/-- Generic coefficient of a first singleton-letter head followed by a
degree-indexed tail carrier. -/
noncomputable def singletonTailCoefficient {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) :
    ℕ → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, k =>
      ∑ a : Fin d,
        if 0 < k a then F n (removeSingletonContent k a) else 0

@[simp] theorem singletonTailCoefficient_zero {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient F 0 k = 0 := rfl

@[simp] theorem singletonTailCoefficient_succ {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient F (n + 1) k =
      ∑ a : Fin d,
        if 0 < k a then F n (removeSingletonContent k a) else 0 := rfl

theorem singletonTailCoefficient_congr {d : ℕ}
    {F G : ℕ → (Fin d → ℕ) → ℕ}
    (h : ∀ n k, F n k = G n k) (n : ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient F n k =
      singletonTailCoefficient G n k := by
  cases n with
  | zero => rfl
  | succ n =>
      simp only [singletonTailCoefficient_succ]
      apply Fintype.sum_congr
      intro a
      by_cases ha : 0 < k a
      · simp only [ha, ite_eq_left, h]
      · simp [ha]

/-- Coefficient-level carrier of `A^{-1}=1+e_1+e_1^2+...`: its finite
recurrence is literally `Y=1+e_1Y`. -/
noncomputable def geometricTailCoefficient {d : ℕ} :
    ℕ → (Fin d → ℕ) → ℕ
  | 0, k => if ∀ j, k j = 0 then 1 else 0
  | n + 1, k =>
      ∑ a : Fin d,
        if 0 < k a then
          geometricTailCoefficient n (removeSingletonContent k a)
        else 0

@[simp] theorem geometricTailCoefficient_zero {d : ℕ}
    (k : Fin d → ℕ) :
    geometricTailCoefficient 0 k =
      if ∀ j, k j = 0 then 1 else 0 := rfl

@[simp] theorem geometricTailCoefficient_succ {d : ℕ}
    (n : ℕ) (k : Fin d → ℕ) :
    geometricTailCoefficient (n + 1) k =
      ∑ a : Fin d,
        if 0 < k a then
          geometricTailCoefficient n (removeSingletonContent k a)
        else 0 := rfl

/-- The defining recurrence of the coefficient-level inverse `A^{-1}`. -/
theorem geometricTailCoefficient_recurrence {d : ℕ}
    (n : ℕ) (k : Fin d → ℕ) :
    geometricTailCoefficient n k =
      (if n = 0 ∧ (∀ j, k j = 0) then 1 else 0) +
      singletonTailCoefficient geometricTailCoefficient n k := by
  cases n with
  | zero => simp
  | succ n => simp

/-- The existing `e_1` convolution is the singleton-tail operator applied to
the literal marked coefficient at the same mark degree. -/
theorem e1ConvolutionCoefficient_eq_singletonTail
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) (r : ℕ) :
    e1ConvolutionCoefficient σ n k r =
      singletonTailCoefficient
        (fun n k => markedCoefficient (n := n) σ k r) n k := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- There is no cluster contribution to a zero-mark coefficient: every actual
cluster factor has a nonempty selected-start set. -/
theorem clusterConvolutionCoefficient_zero_marks
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    clusterConvolutionCoefficient σ n k 0 = 0 := by
  classical
  unfold clusterConvolutionCoefficient
  apply Finset.sum_eq_zero
  intro q _
  have hq := (mem_boundedClusterPairs_iff σ k 0 q.1).mp q.2
  have hcard : q.toLocalFactor.selected.card = q.1.2.1.card := rfl
  have hpos : 0 < q.1.2.1.card := by
    have h0 : (0 : ℕ) ∈ q.1.2.1 := hq.2.2.1.2.1
    exact Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- The paper's zero-mark marked coefficient is exactly the coefficient-level
inverse `A^{-1}` defined by `Y=1+e_1Y`. -/
theorem markedCoefficient_zero_marks_eq_geometricTail
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    markedCoefficient (n := n) σ k 0 =
      geometricTailCoefficient n k := by
  induction n generalizing k with
  | zero =>
      rw [markedCoefficient_zero σ hm k 0]
      by_cases hk : ∀ j, k j = 0
      · simp [geometricTailCoefficient, hk]
      · simp [geometricTailCoefficient, hk]
  | succ n ih =>
      rw [markedCoefficient_geometric_recurrence σ hm k 0,
        clusterConvolutionCoefficient_zero_marks σ k,
        e1ConvolutionCoefficient_eq_singletonTail]
      have hbase :
          (if (n + 1 : ℕ) = 0 ∧ (∀ j, k j = 0) ∧ (0 : ℕ) = 0 then 1 else 0) = 0 := by
        split
        · rename_i hcond
          exact absurd hcond.1 (Nat.succ_ne_zero n)
        · rfl
      have htail := singletonTailCoefficient_congr
        (fun n k => ih k) (n + 1) k
      rw [hbase, zero_add]
      refine Eq.trans htail ?_
      rw [singletonTailCoefficient_succ, geometricTailCoefficient_succ]

/-- The literal one-mark cluster convolution has exactly one selected start in
every summand, so its tail is the just-proved zero-mark inverse `A^{-1}`. -/
theorem clusterConvolutionCoefficient_oneMark_eq_geometricTail_convolution
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    clusterConvolutionCoefficient σ n k 1 =
      ∑ q : BoundedClusterObject (n := n) σ k 1,
        geometricTailCoefficient
          (n - (BoundedClusterObject.toLocalFactor q).length)
          (removeFactorContent k (BoundedClusterObject.toLocalFactor q)) := by
  classical
  unfold clusterConvolutionCoefficient
  apply Finset.sum_congr rfl
  intro q _
  have hq := (mem_boundedClusterPairs_iff σ k 1 q.1).mp q.2
  have hone : q.toLocalFactor.selected.card = 1 := by
    have hcard : q.toLocalFactor.selected.card = q.1.2.1.card := rfl
    have hpos : 0 < q.1.2.1.card := by
      have h0 : (0 : ℕ) ∈ q.1.2.1 := hq.2.2.1.2.1
      exact Finset.card_pos.mpr ⟨0, h0⟩
    omega
  rw [hone, markedCoefficient_zero_marks_eq_geometricTail σ hm]

/-- Finite coefficient carrier solving `G=e_1G+C_1A^{-1}`, equivalently the
coefficient of `A^{-2}C_1` in the paper's inverse expansion. -/
noncomputable def inverseSquareClusterCoefficient {m d : ℕ}
    (σ : Pattern m) : ℕ → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, k =>
      (∑ a : Fin d,
        if 0 < k a then
          inverseSquareClusterCoefficient σ n
            (removeSingletonContent k a)
        else 0) +
      clusterConvolutionCoefficient σ (n + 1) k 1

@[simp] theorem inverseSquareClusterCoefficient_zero {m d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    inverseSquareClusterCoefficient σ 0 k = 0 := rfl

@[simp] theorem inverseSquareClusterCoefficient_succ {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    inverseSquareClusterCoefficient σ (n + 1) k =
      (∑ a : Fin d,
        if 0 < k a then
          inverseSquareClusterCoefficient σ n
            (removeSingletonContent k a)
        else 0) +
      clusterConvolutionCoefficient σ (n + 1) k 1 := rfl

/-- Explicit expansion of the recursive carrier: the non-singleton input is
the literal one-mark cluster convolution with the zero-mark inverse. -/
theorem inverseSquareClusterCoefficient_succ_expansion
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    inverseSquareClusterCoefficient σ (n + 1) k =
      (∑ a : Fin d,
        if 0 < k a then
          inverseSquareClusterCoefficient σ n
            (removeSingletonContent k a)
        else 0) +
      ∑ q : BoundedClusterObject (n := n + 1) σ k 1,
        geometricTailCoefficient
          (n + 1 - (BoundedClusterObject.toLocalFactor q).length)
          (removeFactorContent k (BoundedClusterObject.toLocalFactor q)) := by
  rw [inverseSquareClusterCoefficient_succ,
    clusterConvolutionCoefficient_oneMark_eq_geometricTail_convolution σ hm k]

/-- The paper's first-mark coefficient is the coefficient-level `A^{-2}C_1`
carrier.  This is the literal inverse expansion, not an assumption that lower
marked coefficients are symmetric. -/
theorem markedCoefficient_oneMark_eq_inverseSquareClusterCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    markedCoefficient (n := n) σ k 1 =
      inverseSquareClusterCoefficient σ n k := by
  induction n generalizing k with
  | zero =>
      rw [markedCoefficient_zero σ hm k 1]
      simp
  | succ n ih =>
      rw [markedCoefficient_geometric_recurrence σ hm k 1,
        e1ConvolutionCoefficient_eq_singletonTail,
        inverseSquareClusterCoefficient_succ]
      have hbase :
          (if (n + 1 : ℕ) = 0 ∧ (∀ j, k j = 0) ∧ (1 : ℕ) = 0 then 1 else 0) = 0 := by
        split
        · rename_i hcond
          exact absurd hcond.1 (Nat.succ_ne_zero n)
        · rfl
      have htail := singletonTailCoefficient_congr
        (fun n k => ih k) (n + 1) k
      rw [hbase, zero_add]
      refine Eq.trans
        (congrArg
          (fun H => H + clusterConvolutionCoefficient σ (n + 1) k 1)
          htail) ?_
      rw [singletonTailCoefficient_succ]

/-- At the pattern length, the one-mark convolution consumes the verified
manuscript boundary `C_1=e_m`. -/
theorem clusterConvolutionCoefficient_oneMark_at_patternLength_eq_elementary
    {m d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    clusterConvolutionCoefficient σ m k 1 =
      elementaryContentCoefficient m k := by
  rw [clusterConvolutionCoefficient_eq_full_add_lower,
    fullLengthClusterConvolutionCoefficient_eq_clusterCoefficient σ hm,
    clusterCoefficient_oneMark_eq_elementary]
  have hlower : lowerClusterConvolutionCoefficient σ m k 1 = 0 := by
    classical
    unfold lowerClusterConvolutionCoefficient
    apply Finset.sum_eq_zero
    intro q _
    have hq := (mem_boundedClusterPairs_iff σ k 1 q.1).mp q.2
    have hlength : q.toLocalFactor.length = q.1.1 := rfl
    have hmle : m ≤ q.1.1 := hq.2.2.1.1
    have hnot : ¬ q.toLocalFactor.length < m := by omega
    simp [hnot]
  rw [hlower]
  omega

end

section

/-! ### Extracting the second marked coefficient -/

/-- The degree-two part of `C_sigma F_sigma`, split by the actual mark count
of every independent cluster head. -/
noncomputable def secondMomentClusterSourceCoefficient
    {m d : ℕ} (σ : Pattern m) (n : ℕ) (k : Fin d → ℕ) : ℕ :=
  ∑ q : BoundedClusterObject (n := n) σ k 2,
    if q.toLocalFactor.selected.card = 2 then
      geometricTailCoefficient
        (n - q.toLocalFactor.length)
        (removeFactorContent k q.toLocalFactor)
    else if q.toLocalFactor.selected.card = 1 then
      inverseSquareClusterCoefficient σ
        (n - q.toLocalFactor.length)
        (removeFactorContent k q.toLocalFactor)
    else 0

/-- The literal `C_sigma F_sigma` degree-two convolution agrees with the
two-mark/one-mark source split.  Zero-mark heads do not exist. -/
theorem clusterConvolutionCoefficient_two_eq_secondMomentSource
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    clusterConvolutionCoefficient σ n k 2 =
      secondMomentClusterSourceCoefficient σ n k := by
  classical
  unfold clusterConvolutionCoefficient
    secondMomentClusterSourceCoefficient
  apply Finset.sum_congr rfl
  intro q _
  have hq := (mem_boundedClusterPairs_iff σ k 2 q.1).mp q.2
  have hcard : q.toLocalFactor.selected.card = q.1.2.1.card := rfl
  have hpos : 0 < q.1.2.1.card := by
    have h0 : (0 : ℕ) ∈ q.1.2.1 := hq.2.2.1.2.1
    exact Finset.card_pos.mpr ⟨0, h0⟩
  have hle : q.toLocalFactor.selected.card ≤ 2 := hq.2.2.2.1
  by_cases htwo : q.toLocalFactor.selected.card = 2
  · rw [ite_eq_left htwo]
    have hzero : (2 : ℕ) - q.toLocalFactor.selected.card = 0 := by omega
    rw [hzero]
    exact markedCoefficient_zero_marks_eq_geometricTail σ hm _
  · by_cases hone : q.toLocalFactor.selected.card = 1
    · rw [ite_eq_right htwo, ite_eq_left hone]
      have hone' : (2 : ℕ) - q.toLocalFactor.selected.card = 1 := by omega
      rw [hone']
      exact markedCoefficient_oneMark_eq_inverseSquareClusterCoefficient
        σ hm _
    · rw [ite_eq_right htwo, ite_eq_right hone]
      omega

/-- Coefficient carrier obtained by inverting only `A=1-e_1` after the
literal two-mark/one-mark cluster source has been selected. -/
noncomputable def secondMomentInverseCoefficient {m d : ℕ}
    (σ : Pattern m) : ℕ → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, k =>
      (∑ a : Fin d,
        if 0 < k a then
          secondMomentInverseCoefficient σ n
            (removeSingletonContent k a)
        else 0) +
      secondMomentClusterSourceCoefficient σ (n + 1) k

@[simp] theorem secondMomentInverseCoefficient_zero {m d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    secondMomentInverseCoefficient σ 0 k = 0 := rfl

@[simp] theorem secondMomentInverseCoefficient_succ {m n d : ℕ}
    (σ : Pattern m) (k : Fin d → ℕ) :
    secondMomentInverseCoefficient σ (n + 1) k =
      (∑ a : Fin d,
        if 0 < k a then
          secondMomentInverseCoefficient σ n
            (removeSingletonContent k a)
        else 0) +
      secondMomentClusterSourceCoefficient σ (n + 1) k := rfl

/-- Degree-two form of the paper's inverse expansion.  This is the literal
recurrence producing `A^{-2}C_2+A^{-3}e_m^2`; it is not a symmetry premise. -/
theorem markedCoefficient_two_eq_secondMomentInverseCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    markedCoefficient (n := n) σ k 2 =
      secondMomentInverseCoefficient σ n k := by
  induction n generalizing k with
  | zero =>
      rw [markedCoefficient_zero σ hm k 2]
      simp
  | succ n ih =>
      rw [markedCoefficient_geometric_recurrence σ hm k 2,
        e1ConvolutionCoefficient_eq_singletonTail,
        clusterConvolutionCoefficient_two_eq_secondMomentSource σ hm,
        secondMomentInverseCoefficient_succ]
      have hbase :
          (if (n + 1 : ℕ) = 0 ∧ (∀ j, k j = 0) ∧ (2 : ℕ) = 0 then 1 else 0) = 0 := by
        split
        · rename_i hcond
          exact absurd hcond.1 (Nat.succ_ne_zero n)
        · rfl
      rw [hbase, zero_add]
      refine Eq.trans
        (congrArg
          (fun H => H + secondMomentClusterSourceCoefficient σ (n + 1) k)
          (singletonTailCoefficient_congr
            (fun n k => ih k) (n + 1) k)) ?_
      rfl

end

section

/-! ### The coefficient recurrence for division by `1 - e₁` -/

/-- The singleton convolution operator is additive. -/
theorem singletonTailCoefficient_add {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient (fun n k => F n k + G n k) n k =
      singletonTailCoefficient F n k + singletonTailCoefficient G n k := by
  cases n with
  | zero => rfl
  | succ n =>
      simp only [singletonTailCoefficient_succ]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : 0 < k a
      · simp [ha]
      · simp [ha]

theorem singletonTailCoefficient_zero_source {d : ℕ}
    (n : ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient (fun _ _ => (0:ℕ)) n k = 0 := by
  cases n <;> simp
/-- The literal coefficient-level inverse `(1-e_1)^{-1}F`, defined by
`Y=F+e_1Y`. -/
noncomputable def inverseTailCoefficient {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) :
    ℕ → (Fin d → ℕ) → ℕ
  | 0, k => F 0 k
  | n + 1, k =>
      F (n + 1) k +
      ∑ a : Fin d,
        if 0 < k a then
          inverseTailCoefficient F n
            (removeSingletonContent k a)
        else 0

@[simp] theorem inverseTailCoefficient_zero {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) (k : Fin d → ℕ) :
    inverseTailCoefficient F 0 k = F 0 k := rfl

@[simp] theorem inverseTailCoefficient_succ {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    inverseTailCoefficient F (n + 1) k =
      F (n + 1) k +
      ∑ a : Fin d,
        if 0 < k a then
          inverseTailCoefficient F n
            (removeSingletonContent k a)
        else 0 := rfl

/-- The defining recurrence of `(1-e_1)^{-1}F`, uniformly at every degree. -/
theorem inverseTailCoefficient_recurrence {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    inverseTailCoefficient F n k =
      F n k +
      singletonTailCoefficient
        (fun n k => inverseTailCoefficient F n k) n k := by
  cases n with
  | zero => simp
  | succ n => rfl

/-- The inverse operator is additive on coefficient arrays. -/
theorem inverseTailCoefficient_add {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    inverseTailCoefficient (fun n k => F n k + G n k) n k =
      inverseTailCoefficient F n k + inverseTailCoefficient G n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      simp only [inverseTailCoefficient_succ]
      have hsum :
        (∑ a : Fin d,
          if 0 < k a then
            inverseTailCoefficient (fun n k => F n k + G n k) n
              (removeSingletonContent k a)
          else 0) =
        (∑ a : Fin d,
          if 0 < k a then
            inverseTailCoefficient F n
              (removeSingletonContent k a)
          else 0) +
        (∑ a : Fin d,
          if 0 < k a then
            inverseTailCoefficient G n
              (removeSingletonContent k a)
          else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : 0 < k a
        · simp only [ha, ite_true, ih]
        · simp [ha]
      rw [hsum]
      omega

/-- The inverse operator sends the zero producer to the zero carrier. -/
theorem inverseTailCoefficient_zero_source {d : ℕ}
    : ∀ (n : ℕ) (k : Fin d → ℕ),
    inverseTailCoefficient (fun _ _ => 0) n k = 0 := by
  intro n k
  match n, k with
  | 0, _ => rfl
  | n + 1, k =>
      simp only [inverseTailCoefficient_succ]
      have htail :
        ∀ k : Fin d → ℕ,
          inverseTailCoefficient (fun _ _ => (0:ℕ)) n k = 0 :=
        fun k => inverseTailCoefficient_zero_source n k
      rw [zero_add]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : 0 < k a
      · rw [ite_eq_left ha, htail]
      · rw [ite_eq_right ha]

/-- The existing degree-two inverse carrier is exactly the generic
coefficient-level inverse applied to the literal two-mark/one-mark source. -/
theorem secondMomentInverseCoefficient_eq_inverseTailCoefficient
    {m d : ℕ} (σ : Pattern m) (hm : 0 < m) (n : ℕ) (k : Fin d → ℕ) :
      secondMomentInverseCoefficient σ n k =
      inverseTailCoefficient
        (fun n k => secondMomentClusterSourceCoefficient σ n k) n k := by
  induction n generalizing k with
  | zero =>
      have hsource : secondMomentClusterSourceCoefficient σ 0 k = 0 := by
        unfold secondMomentClusterSourceCoefficient
        apply Finset.sum_eq_zero
        intro q _
        have hq := (mem_boundedClusterPairs_iff σ k 2 q.1).mp q.2
        have hmn : m ≤ q.1.1 := hq.2.2.1.1
        have hlen : q.1.1 ≤ 0 := hq.1
        omega
      rw [secondMomentInverseCoefficient_zero, inverseTailCoefficient_zero,
        hsource]
  | succ n ih =>
      rw [secondMomentInverseCoefficient_succ, inverseTailCoefficient_succ]
      have hsum :
        (∑ a : Fin d,
          if 0 < k a then
            secondMomentInverseCoefficient σ n
              (removeSingletonContent k a)
          else 0) =
        (∑ a : Fin d,
          if 0 < k a then
            inverseTailCoefficient
              (fun n k => secondMomentClusterSourceCoefficient σ n k) n
              (removeSingletonContent k a)
          else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : 0 < k a
        · rw [ite_eq_left ha, ite_eq_left ha, ih]
        · rw [ite_eq_right ha, ite_eq_right ha]
      rw [hsum]
      omega

end

section

/-! ### Products indexed by degree and content -/

/-- A finite split of one target host degree and content into two factors. -/
abbrev CoefficientSplit {d n : ℕ} (k : Fin d → ℕ) :=
  {p : Fin (n + 1) × (BoundedContent k × BoundedContent k) //
    ∀ j, p.2.1.toContent j + p.2.2.toContent j = k j}

namespace CoefficientSplit

instance {d n : ℕ} {k : Fin d → ℕ} :
    Fintype (CoefficientSplit (n := n) k) :=
  Subtype.fintype _

/-- Degree of the first factor. -/
def headDegree {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) : ℕ := q.1.1.val

/-- Content of the first factor. -/
def headContent {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) : Fin d → ℕ :=
  q.1.2.1.toContent

/-- Content of the second factor. -/
def tailContent {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) : Fin d → ℕ :=
  q.1.2.2.toContent

/-- Exchange the two factors of a split. -/
def swap {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) :
    CoefficientSplit (n := n) k :=
  have hle : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
  ⟨(⟨n - q.headDegree, by omega⟩,
      q.1.2.2, q.1.2.1),
    fun j => by
      simp only [BoundedContent.toContent]
      exact (Nat.add_comm _ _).trans (q.2 j)⟩

/-- Split exchange is literally involutive. -/
theorem swap_swap {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) : swap (swap q) = q := by
  obtain ⟨⟨⟨a, ha⟩, u, v⟩, hp⟩ := q
  have hle : a ≤ n := Nat.le_of_lt_succ ha
  simp only [swap, CoefficientSplit.headDegree]
  apply Subtype.ext
  refine Prod.ext (Fin.ext ?_) rfl
  show n - (n - a) = a
  omega

/-- Split exchange as a literal involution. -/
def swapEquiv {d n : ℕ} {k : Fin d → ℕ} :
    CoefficientSplit (n := n) k ≃ CoefficientSplit (n := n) k where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap

/-- The equivalence acts by the explicit split exchange. -/
theorem swapEquiv_apply {d n : ℕ} {k : Fin d → ℕ}
    (q : CoefficientSplit (n := n) k) :
    swapEquiv q = swap q := rfl

end CoefficientSplit

/-- The exact coefficientwise product of two degree/content arrays. -/
noncomputable def coefficientProduct {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) : ℕ :=
  ∑ q : CoefficientSplit (n := n) k,
    F q.headDegree q.headContent *
      G (n - q.headDegree) q.tailContent

/-- Products of coefficient arrays are additive in the right factor. -/
theorem coefficientProduct_add_right {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F (fun n k => G n k + H n k) n k =
      coefficientProduct F G n k + coefficientProduct F H n k := by
  classical
  unfold coefficientProduct
  rw [← Finset.sum_add_distrib
      (ι := CoefficientSplit (n := n) k) (M := ℕ)]
  apply Finset.sum_congr rfl
  intro q _
  exact Nat.mul_add _ _ _

/-- Products of coefficient arrays are additive in the left factor. -/
theorem coefficientProduct_add_left {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct (fun n k => F n k + G n k) H n k =
      coefficientProduct F H n k + coefficientProduct G H n k := by
  classical
  unfold coefficientProduct
  rw [← Finset.sum_add_distrib
      (ι := CoefficientSplit (n := n) k) (M := ℕ)]
  apply Finset.sum_congr rfl
  intro q _
  exact Nat.add_mul _ _ _

/-- Exchanging the two factors exchanges the finite degree/content splits;
-- this is the coefficientwise commutativity transport used by the paper. -/
theorem coefficientProduct_comm {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F G n k = coefficientProduct G F n k := by
  classical
  unfold coefficientProduct
  rw [Fintype.sum_equiv
    (CoefficientSplit.swapEquiv (d := d) (n := n) (k := k))]
  intro q
  have hle : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
  rw [CoefficientSplit.swapEquiv_apply q]
  simp only [CoefficientSplit.swap, CoefficientSplit.headDegree,
    CoefficientSplit.headContent, CoefficientSplit.tailContent]
  rw [Nat.mul_comm]
  congr 2
  omega

end

section

/-! ### The elementary and cluster terms of the moment expansion -/

/-- The residual content, remembered with the original target-content bound. -/
def residualAsBoundedContent {d : ℕ} (k : Fin d → ℕ)
    (h : BoundedContent k) : BoundedContent k :=
  fun j => ⟨k j - h.toContent j, by omega⟩

theorem residualAsBoundedContent_toContent {d : ℕ} (k : Fin d → ℕ)
    (h : BoundedContent k) :
    (residualAsBoundedContent k h).toContent =
      BoundedContent.residual k h := rfl

/-- A coefficient split is determined by its head degree and head content;
the residual tail is the coordinatewise subtraction. -/
noncomputable def coefficientSplitHeadEquiv {d n : ℕ} {k : Fin d → ℕ} :
    CoefficientSplit (n := n) k ≃
      Fin (n + 1) × BoundedContent k where
  toFun q := (⟨q.headDegree, Nat.lt_succ_of_le
    (Nat.le_of_lt_succ q.1.1.isLt)⟩, q.1.2.1)
  invFun p :=
    ⟨(p.1, p.2, residualAsBoundedContent k p.2), by
      intro j
      have hle : p.2.toContent j ≤ k j :=
        Nat.lt_succ_iff.mp (p.2 j).isLt
      simp only [BoundedContent.toContent]
      show p.2.toContent j + (k j - p.2.toContent j) = k j
      omega⟩
  left_inv q := by
    obtain ⟨⟨N, h, t⟩, hp⟩ := q
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        apply Fin.ext
        show ((residualAsBoundedContent k h) j).val = (t j).val
        have hsum : (h j).val + (t j).val = k j := by
          simpa only [BoundedContent.toContent] using hp j
        have hle : (h j).val ≤ k j :=
          Nat.lt_succ_iff.mp (h j).isLt
        show k j - (h j).val = (t j).val
        omega
  right_inv p := rfl

/-- Head-form of the exact coefficient product: degree and content splits are
not reordered or identified with a word-order surrogate. -/
theorem coefficientProduct_eq_sum_head {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F G n k =
      ∑ N : Fin (n + 1), ∑ h : BoundedContent k,
        F N.val h.toContent *
          G (n - N.val) (BoundedContent.residual k h) := by
  classical
  unfold coefficientProduct
  let toHead := coefficientSplitHeadEquiv (d := d) (n := n) (k := k)
  have hkey : ∀ q : CoefficientSplit (n := n) k,
      q.1.2.2 = residualAsBoundedContent k q.1.2.1 := by
    intro q
    funext j
    apply Fin.ext
    simp only [BoundedContent.toContent, residualAsBoundedContent]
    have hhead : q.1.2.1.toContent j ≤ k j :=
      Nat.lt_succ_iff.mp (q.1.2.1 j).isLt
    have hsplit := q.2 j
    simp only [BoundedContent.toContent] at hsplit
    omega
  have hfun : ∀ q : CoefficientSplit (n := n) k,
      F q.headDegree q.headContent *
        G (n - q.headDegree) q.tailContent =
      (fun p : Fin (n + 1) × BoundedContent k =>
        F p.1.val p.2.toContent *
          G (n - p.1.val) (BoundedContent.residual k p.2))
        (toHead q) := by
    intro q
    have hfunction : q.tailContent =
        BoundedContent.residual k q.1.2.1 := by
      have htail := congrArg BoundedContent.toContent (hkey q)
      simpa [CoefficientSplit.tailContent,
        residualAsBoundedContent_toContent] using htail
    rw [hfunction]
    rfl
  rw [Fintype.sum_equiv toHead
    (fun q => F q.headDegree q.headContent *
      G (n - q.headDegree) q.tailContent)
    (fun p => F p.1.val p.2.toContent *
      G (n - p.1.val) (BoundedContent.residual k p.2))
    hfun]
  exact Fintype.sum_prod_type
    (fun p : Fin (n + 1) × BoundedContent k =>
      F p.1.val p.2.toContent *
        G (n - p.1.val) (BoundedContent.residual k p.2))

/-- The unique bounded content with empty residual. -/
def fullBoundedContent {d : ℕ} (k : Fin d → ℕ) : BoundedContent k :=
  fun j => ⟨k j, by omega⟩

theorem fullBoundedContent_toContent {d : ℕ} (k : Fin d → ℕ) :
    (fullBoundedContent k).toContent = k := by
  funext j
  rfl

/-- At degree zero, `A^{-1}` selects exactly the full-content split. -/
theorem sum_geometricTailCoefficient_zero_eq_full
    {d : ℕ} (k : Fin d → ℕ) (F : BoundedContent k → ℕ) :
    ∑ h : BoundedContent k,
        F h * geometricTailCoefficient 0 (BoundedContent.residual k h) =
      F (fullBoundedContent k) := by
  classical
  rw [Finset.sum_eq_single_of_mem
    (fullBoundedContent k) (Finset.mem_univ _)]
  · have hres : BoundedContent.residual k (fullBoundedContent k) = 0 := by
      funext j
      show k j - (fullBoundedContent k).toContent j = 0
      have hval : (fullBoundedContent k).toContent j = k j := rfl
      rw [hval]
      simp
    rw [hres, geometricTailCoefficient_zero]
    have hcond : ∀ j, (0 : Fin d → ℕ) j = 0 := by simp
    rw [ite_eq_left hcond, mul_one]
  · intro h _ hne
    by_cases hzero : ∀ j, BoundedContent.residual k h j = 0
    · have hfull : h = fullBoundedContent k := by
        funext j
        apply Fin.ext
        have hle : h.toContent j ≤ k j :=
          Nat.lt_succ_iff.mp (h j).isLt
        have hz : k j - h.toContent j = 0 := hzero j
        have hge : k j ≤ h.toContent j :=
          Nat.sub_eq_zero_iff_le.mp hz
        show (h j).val = k j
        change k j ≤ (h j).val at hge
        change (h j).val ≤ k j at hle
        omega
      exact absurd hfull hne
    · have hterm : geometricTailCoefficient 0
          (BoundedContent.residual k h) = 0 := by
        simp [geometricTailCoefficient_zero, hzero]
      rw [hterm, mul_zero]

/-- Split a product by `A^{-1}` into its full-length head and all shorter
actual degree/content splits. -/
theorem coefficientProduct_geometricTail_eq_full_add_lower
    {d : ℕ} (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F geometricTailCoefficient n k =
      F n k +
      ∑ N : Fin n, ∑ h : BoundedContent k,
        F N.val h.toContent *
          geometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h) := by
  rw [coefficientProduct_eq_sum_head, Fin.sum_univ_castSucc,
    Fin.val_last, Nat.sub_self]
  have hlast :
      ∑ h : BoundedContent k,
          F n h.toContent *
            geometricTailCoefficient 0
              (BoundedContent.residual k h) = F n k := by
    exact sum_geometricTailCoefficient_zero_eq_full k
      (fun h => F n h.toContent)
  rw [hlast]
  simp only [Fin.val_castSucc]
  exact Nat.add_comm _ _

/-- The recursive `A^{-2}C_1` carrier has no degree-zero contribution, so a
full-length first factor contributes nothing to its product. -/
theorem coefficientProduct_inverseSquare_eq_lower
    {m d : ℕ} (σ : Pattern m)
    (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F (inverseSquareClusterCoefficient σ) n k =
      ∑ N : Fin n, ∑ h : BoundedContent k,
        F N.val h.toContent *
          inverseSquareClusterCoefficient σ
            (n - N.val) (BoundedContent.residual k h) := by
  rw [coefficientProduct_eq_sum_head, Fin.sum_univ_castSucc,
    Fin.val_last, Nat.sub_self]
  have hlast :
      ∑ h : BoundedContent k,
          F n h.toContent *
            inverseSquareClusterCoefficient σ 0
              (BoundedContent.residual k h) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    simp
  rw [hlast, add_zero]
  simp only [Fin.val_castSucc]

/-- Group the strict-lower degree-two convolution by the actual cluster-head
length, content and selected-start count.  This is the paper's split into
`C_2A^{-1}` and `C_1F_1`; no lower-mark symmetry premise is used. -/
theorem lowerClusterConvolutionCoefficient_two_eq_sum_products
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    lowerClusterConvolutionCoefficient σ n k 2 =
      ∑ N : Fin n, ∑ h : BoundedContent k,
        (clusterCoefficient σ N.val d h.toContent 2 *
          geometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h) +
        clusterCoefficient σ N.val d h.toContent 1 *
          inverseSquareClusterCoefficient σ
            (n - N.val) (BoundedContent.residual k h)) := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_statistics σ k 2]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr
  · rfl
  · intro N _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr
    · rfl
    · intro h _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [clusterCoefficient_zero_marks_eq_zero σ h.toContent,
        markedCoefficient_oneMark_eq_inverseSquareClusterCoefficient σ hm,
        markedCoefficient_zero_marks_eq_geometricTail σ hm]
      simp
      exact Nat.add_comm _ _

/-- Literal degree-two source/product identity before the final inverse
tail.  The cluster head is grouped by its exact length, content and number of
selected starts, and every fiber cardinality is the actual cluster coefficient. -/
theorem secondMomentClusterSourceCoefficient_eq_product_sum
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    secondMomentClusterSourceCoefficient σ n k =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 2)
        geometricTailCoefficient n k +
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        (inverseSquareClusterCoefficient σ) n k := by
  rw [← clusterConvolutionCoefficient_two_eq_secondMomentSource σ hm k,
    clusterConvolutionCoefficient_eq_clusterCoefficient_add_lower σ hm k 2,
    lowerClusterConvolutionCoefficient_two_eq_sum_products σ hm k,
    coefficientProduct_geometricTail_eq_full_add_lower
      (fun N K => clusterCoefficient σ N d K 2) n k,
    coefficientProduct_inverseSquare_eq_lower σ
      (fun N K => clusterCoefficient σ N d K 1) n k]
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr
  · rfl
  · intro N _
    rw [← Finset.sum_add_distrib]

/-- The strict-lower one-mark convolution is the literal grouped product
`C_1A^{-1}`; every head is still an actual cluster with one selected start. -/
theorem lowerClusterConvolutionCoefficient_oneMark_eq_product
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    lowerClusterConvolutionCoefficient σ n k 1 =
      ∑ N : Fin n, ∑ h : BoundedContent k,
        clusterCoefficient σ N.val d h.toContent 1 *
          geometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h) := by
  rw [lowerClusterConvolutionCoefficient_eq_sum_statistics σ k 1,
    Fintype.sum_prod_type]
  apply Finset.sum_congr
  · rfl
  · intro N _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr
    · rfl
    · intro h _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      rw [clusterCoefficient_zero_marks_eq_zero σ h.toContent,
        markedCoefficient_zero_marks_eq_geometricTail σ hm]
      simp

/-- The full one-mark convolution is the displayed coefficient product
`C_1A^{-1}`. -/
theorem clusterConvolutionCoefficient_oneMark_eq_coefficientProduct
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    clusterConvolutionCoefficient σ n k 1 =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        geometricTailCoefficient n k := by
  rw [clusterConvolutionCoefficient_eq_clusterCoefficient_add_lower σ hm k 1,
    lowerClusterConvolutionCoefficient_oneMark_eq_product σ hm k,
      coefficientProduct_geometricTail_eq_full_add_lower
      (fun N K => clusterCoefficient σ N d K 1) n k]

/-- A cluster shorter than the pattern has no actual physical start set. -/
theorem clusterCoefficient_eq_zero_of_length_lt_pattern
    {m N d r : ℕ} (σ : Pattern m) (h : N < m) (k : Fin d → ℕ) :
    clusterCoefficient σ N d k r = 0 := by
  unfold clusterCoefficient clusterCoefficientPairs
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_sigma] at hq
  have hstarts := (mem_clusterStartSets_iff q.1).mp hq.1
  unfold ClusterStarts at hstarts
  obtain ⟨hmN, -, -, -, -⟩ := hstarts
  omega

/-- The repeated inverse carrier is the generic coefficient inverse of the
actual one-mark product; this is the paper's `A^{-2}C_1`, not a renamed `F_1`. -/
theorem inverseSquareClusterCoefficient_eq_inverseTailCoefficient_product
    {m d : ℕ} (σ : Pattern m) (hm : 0 < m) :
    ∀ (n : ℕ) (k : Fin d → ℕ),
      inverseSquareClusterCoefficient σ n k =
      inverseTailCoefficient
        (fun n k => coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          geometricTailCoefficient n k) n k := by
  intro n k
  induction n generalizing k with
  | zero =>
      rw [inverseSquareClusterCoefficient_zero,
        inverseTailCoefficient_zero]
      unfold coefficientProduct
      refine Eq.symm ?_
      apply Finset.sum_eq_zero
      intro q _
      have hdeg : q.headDegree = q.1.1.val := rfl
      have hlt : q.1.1.val < 1 := q.1.1.isLt
      have hshort : q.headDegree < m := by omega
      show clusterCoefficient σ q.headDegree d q.headContent 1 *
          geometricTailCoefficient (0 - q.headDegree) q.tailContent = 0
      rw [clusterCoefficient_eq_zero_of_length_lt_pattern σ hshort, zero_mul]
  | succ n ih =>
      rw [inverseSquareClusterCoefficient_succ, inverseTailCoefficient_succ,
        clusterConvolutionCoefficient_oneMark_eq_coefficientProduct σ hm k]
      have htail :
          singletonTailCoefficient
            (fun p K => inverseSquareClusterCoefficient σ p K) (n + 1) k =
          singletonTailCoefficient
            (fun p K => inverseTailCoefficient
              (fun q K => coefficientProduct
                (fun N K' => clusterCoefficient σ N d K' 1)
                geometricTailCoefficient q K) p K) (n + 1) k := by
        exact singletonTailCoefficient_congr
          (fun p K => ih K) (n + 1) k
      have hleft :
          (∑ a : Fin d,
            if 0 < k a then
              inverseSquareClusterCoefficient σ n
                (removeSingletonContent k a)
            else 0) =
          singletonTailCoefficient
            (fun p K => inverseSquareClusterCoefficient σ p K) (n + 1) k := rfl
      have hright :
          (∑ a : Fin d,
            if 0 < k a then
              inverseTailCoefficient
                (fun q K => coefficientProduct
                  (fun N K' => clusterCoefficient σ N d K' 1)
                  geometricTailCoefficient q K) n
                (removeSingletonContent k a)
            else 0) =
          singletonTailCoefficient
            (fun p K => inverseTailCoefficient
              (fun q K => coefficientProduct
                (fun N K' => clusterCoefficient σ N d K' 1)
                geometricTailCoefficient q K) p K) (n + 1) k := rfl
      rw [hleft, hright, htail]
      omega

end

section

/-! ### Associativity and inverse transport -/

/-- Reuse an already bounded content under a coordinatewise larger target. -/
def BoundedContent.castLe {d : ℕ} {k l : Fin d → ℕ}
    (hle : ∀ j, k j ≤ l j) (h : BoundedContent k) : BoundedContent l :=
  fun j => ⟨h.toContent j, by
    have hbound := (h j).isLt
    have hle_j := hle j
    show h.toContent j < l j + 1
    simp only [BoundedContent.toContent] at hbound ⊢
    omega⟩

theorem BoundedContent.castLe_toContent {d : ℕ} {k l : Fin d → ℕ}
    (hle : ∀ j, k j ≤ l j) (h : BoundedContent k) :
    (BoundedContent.castLe hle h).toContent = h.toContent := by
      funext j
      rfl

/-- Reuse one actual content vector under a coordinatewise larger target. -/
def BoundedContent.castValueLe {d : ℕ} {k l : Fin d → ℕ}
    (h : BoundedContent k) (hle : ∀ j, h.toContent j ≤ l j) :
    BoundedContent l :=
  fun j => ⟨h.toContent j, Nat.lt_succ_of_le (hle j)⟩

theorem BoundedContent.castValueLe_toContent {d : ℕ}
    {k l : Fin d → ℕ} (h : BoundedContent k)
    (hle : ∀ j, h.toContent j ≤ l j) :
    (BoundedContent.castValueLe h hle).toContent = h.toContent := rfl

/-- Combine two content vectors when their coordinatewise sum is known to
remain bounded by the target. -/
def BoundedContent.addOfLe {d : ℕ} {k : Fin d → ℕ}
    {u v : Fin d → ℕ} (hle : ∀ j, u j + v j ≤ k j) :
    BoundedContent k :=
  fun j => ⟨u j + v j, Nat.lt_succ_of_le (hle j)⟩

theorem BoundedContent.addOfLe_toContent {d : ℕ} {k : Fin d → ℕ}
    {u v : Fin d → ℕ} (hle : ∀ j, u j + v j ≤ k j) :
    (BoundedContent.addOfLe hle).toContent =
      fun j => u j + v j := rfl

theorem BoundedContent.ext {d : ℕ} {k : Fin d → ℕ}
    {a b : BoundedContent k}
    (h : ∀ j, a.toContent j = b.toContent j) : a = b := by
  funext j
  exact Fin.ext (h j)

/-- Compare coefficient splits whose content bounds are equal.  The outer
content equality transports the dependent subtype before comparing its three
literal components. -/
theorem CoefficientSplit.heq_ext {d n : ℕ} {k l : Fin d → ℕ}
    {p : CoefficientSplit (n := n) k}
    {q : CoefficientSplit (n := n) l}
    (hk : k = l) (hdegree : p.headDegree = q.headDegree)
    (hhead : p.headContent = q.headContent)
    (htail : p.tailContent = q.tailContent) :
    HEq p q := by
  subst hk
  apply heq_of_eq
  apply Subtype.ext
  refine Prod.ext (Fin.ext hdegree) (Prod.ext ?_ ?_)
  · exact BoundedContent.ext (fun j => congrFun hhead j)
  · exact BoundedContent.ext (fun j => congrFun htail j)

/-- Compare coefficient splits whose content bounds are equal only by a
proved equation.  This is the dependent-bound form needed by the first
regrouping involution. -/
theorem CoefficientSplit.heq_ext' {d n m : ℕ}
    {k l : Fin d → ℕ}
    {p : CoefficientSplit (n := n) k}
    {q : CoefficientSplit (n := m) l}
    (hn : n = m) (hk : k = l)
    (hdegree : p.headDegree = q.headDegree)
    (hhead : p.headContent = q.headContent)
    (htail : p.tailContent = q.tailContent) :
    HEq p q := by
  subst hn
  exact CoefficientSplit.heq_ext hk hdegree hhead htail

/-- The generic object obtained by grouping the left-associated product. -/
abbrev LeftCoefficientTriple {d n : ℕ} {k : Fin d → ℕ} :=
  Σ q : CoefficientSplit (n := n) k,
    CoefficientSplit (n := q.headDegree) q.headContent

/-- The generic object obtained by grouping the right-associated product. -/
abbrev RightCoefficientTriple {d n : ℕ} {k : Fin d → ℕ} :=
  Σ q : CoefficientSplit (n := n) k,
    CoefficientSplit (n := n - q.headDegree) q.tailContent

/-- Summand selected from a grouped triple of factors. -/
noncomputable def coefficientTripleTerm {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ)
    {n : ℕ} {k : Fin d → ℕ}
    (N₁ N₂ : ℕ) (h₁ h₂ : Fin d → ℕ) : ℕ :=
  F N₁ h₁ * G N₂ h₂ *
    H (n - N₁ - N₂)
      (fun j => k j - h₁ j - h₂ j)

/-- Left-associated splits determine the same three actual degrees and
contents used by the paper's product expansion. -/
noncomputable def leftCoefficientTripleTerm {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ)
    {n : ℕ} {k : Fin d → ℕ}
    (p : @LeftCoefficientTriple d n k) : ℕ :=
  @coefficientTripleTerm d F G H n k
    p.2.headDegree (p.1.headDegree - p.2.headDegree)
    p.2.headContent p.2.tailContent

/-- Right-associated splits determine the same three actual degrees and
contents used by the paper's product expansion. -/
noncomputable def rightCoefficientTripleTerm {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ)
    {n : ℕ} {k : Fin d → ℕ}
    (p : @RightCoefficientTriple d n k) : ℕ :=
  @coefficientTripleTerm d F G H n k
    p.1.headDegree p.2.headDegree
    p.1.headContent p.2.headContent

/-- Regroup a left-associated degree/content split as a right-associated one. -/
noncomputable def leftCoefficientTripleToRight {d n : ℕ} {k : Fin d → ℕ}
    (p : @LeftCoefficientTriple d n k) :
    @RightCoefficientTriple d n k := by
  obtain ⟨q, r⟩ := p
  have hqhead : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
  have hrhead : r.headDegree ≤ q.headDegree :=
    Nat.le_of_lt_succ r.1.1.isLt
  have hqsplit : ∀ j,
      q.1.2.1.toContent j + q.1.2.2.toContent j = k j := q.2
  have hrsplit : ∀ j,
      r.1.2.1.toContent j + r.1.2.2.toContent j = q.1.2.1.toContent j := r.2
  refine ⟨⟨(⟨r.headDegree, by omega⟩,
    BoundedContent.castValueLe r.1.2.1
      (fun j => by
        have hq := hqsplit j
        have hr := hrsplit j
        show r.1.2.1.toContent j ≤ k j
        omega),
    BoundedContent.addOfLe
      (fun j => by
        have hq := hqsplit j
        have hr := hrsplit j
        show r.1.2.2.toContent j + q.1.2.2.toContent j ≤ k j
        omega)), ?_⟩,
    ⟨(⟨q.headDegree - r.headDegree, by
        show (q.headDegree - r.headDegree : ℕ) < n - r.headDegree + 1
        omega⟩,
      BoundedContent.castValueLe r.1.2.2
        (fun j => by
          have hq := hqsplit j
          have hr := hrsplit j
          show r.1.2.2.toContent j ≤
            r.1.2.2.toContent j + q.1.2.2.toContent j
          omega),
      BoundedContent.castValueLe q.1.2.2
        (fun j => by
          have hq := hqsplit j
          have hr := hrsplit j
          show q.1.2.2.toContent j ≤
            r.1.2.2.toContent j + q.1.2.2.toContent j
          omega)), ?_⟩⟩
  · intro j
    have hq := hqsplit j
    have hr := hrsplit j
    show r.1.2.1.toContent j +
      (r.1.2.2.toContent j + q.1.2.2.toContent j) = k j
    omega
  · intro j
    have hq := hqsplit j
    have hr := hrsplit j
    show r.1.2.2.toContent j + q.1.2.2.toContent j =
      r.1.2.2.toContent j + q.1.2.2.toContent j
    omega

/-- Regroup a right-associated degree/content split as a left-associated one. -/
noncomputable def rightCoefficientTripleToLeft {d n : ℕ} {k : Fin d → ℕ}
    (p : @RightCoefficientTriple d n k) :
    @LeftCoefficientTriple d n k := by
  obtain ⟨q, r⟩ := p
  have hqhead : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
  have hrhead : r.headDegree ≤ n - q.headDegree :=
    Nat.le_of_lt_succ r.1.1.isLt
  have hqsplit : ∀ j,
      q.1.2.1.toContent j + q.1.2.2.toContent j = k j := q.2
  have hrsplit : ∀ j,
      r.1.2.1.toContent j + r.1.2.2.toContent j = q.1.2.2.toContent j := r.2
  refine ⟨⟨(⟨q.headDegree + r.headDegree, by omega⟩,
    BoundedContent.addOfLe
      (fun j => by
        have hq := hqsplit j
        have hr := hrsplit j
        show q.1.2.1.toContent j + r.1.2.1.toContent j ≤ k j
        omega),
    BoundedContent.castValueLe r.1.2.2
      (fun j => by
        have hq := hqsplit j
        have hr := hrsplit j
        show r.1.2.2.toContent j ≤ k j
        omega)), ?_⟩,
    ⟨(⟨q.headDegree, by
        show (q.headDegree : ℕ) <
          q.headDegree + r.headDegree + 1
        omega⟩,
      BoundedContent.castValueLe q.1.2.1
        (fun j => by
          have hq := hqsplit j
          have hr := hrsplit j
          show q.1.2.1.toContent j ≤
            q.1.2.1.toContent j + r.1.2.1.toContent j
          omega),
      BoundedContent.castValueLe r.1.2.1
        (fun j => by
          have hq := hqsplit j
          have hr := hrsplit j
          show r.1.2.1.toContent j ≤
              q.1.2.1.toContent j + r.1.2.1.toContent j
          omega)), ?_⟩⟩
  · intro j
    have hq := hqsplit j
    have hr := hrsplit j
    show q.1.2.1.toContent j + r.1.2.1.toContent j +
      r.1.2.2.toContent j = k j
    omega
  · intro j
    rfl

theorem leftCoefficientTriple_ext {d n : ℕ} {k : Fin d → ℕ}
    {p q : @LeftCoefficientTriple d n k}
    (houter : p.1 = q.1)
    (hinner : HEq p.2 q.2) : p = q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  cases houter
  exact congrArg (Sigma.mk a) (eq_of_heq hinner)

theorem rightCoefficientTriple_ext {d n : ℕ} {k : Fin d → ℕ}
    {p q : @RightCoefficientTriple d n k}
    (houter : p.1 = q.1)
    (hinner : HEq p.2 q.2) : p = q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  cases houter
  exact congrArg (Sigma.mk a) (eq_of_heq hinner)

theorem rightCoefficientTripleToLeft_leftCoefficientTripleToRight
    {d n : ℕ} {k : Fin d → ℕ}
    (p : @LeftCoefficientTriple d n k) :
    rightCoefficientTripleToLeft (leftCoefficientTripleToRight p) = p := by
      obtain ⟨q, r⟩ := p

      have houter :
          (rightCoefficientTripleToLeft
            (leftCoefficientTripleToRight (d := d) (n := n) (k := k) ⟨q, r⟩)).fst =
            q := by
        simp only [leftCoefficientTripleToRight, rightCoefficientTripleToLeft]
        refine Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_))
        · have hq : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
          have hr : r.headDegree ≤ q.headDegree :=
            Nat.le_of_lt_succ r.1.1.isLt
          simp only [CoefficientSplit.headDegree]
          omega
        · exact BoundedContent.ext (fun j => r.2 j)
        · rfl
      refine leftCoefficientTriple_ext houter ?_

      have hbound :
          ((rightCoefficientTripleToLeft
            (leftCoefficientTripleToRight (d := d) (n := n) (k := k) ⟨q, r⟩)).1.headContent) =
            q.headContent := by
        simp only [houter]
      have hq : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
      have hr : r.headDegree ≤ q.headDegree := Nat.le_of_lt_succ r.1.1.isLt
      exact CoefficientSplit.heq_ext'
        (congrArg CoefficientSplit.headDegree houter) hbound rfl rfl rfl

theorem leftCoefficientTripleToRight_rightCoefficientTripleToLeft
    {d n : ℕ} {k : Fin d → ℕ}
    (p : @RightCoefficientTriple d n k) :
    leftCoefficientTripleToRight (rightCoefficientTripleToLeft p) = p := by
      obtain ⟨q, r⟩ := p

      have houter :
          (leftCoefficientTripleToRight
            (rightCoefficientTripleToLeft (d := d) (n := n) (k := k) ⟨q, r⟩)).fst =
            q := by
        simp only [leftCoefficientTripleToRight, rightCoefficientTripleToLeft]
        refine Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_))
        · have hq : q.headDegree ≤ n := Nat.le_of_lt_succ q.1.1.isLt
          have hr : r.headDegree ≤ n - q.headDegree :=
            Nat.le_of_lt_succ r.1.1.isLt
          simp only [CoefficientSplit.headDegree]
        · funext j
          rfl
        · exact BoundedContent.ext (fun j => r.2 j)
      refine rightCoefficientTriple_ext houter ?_

      exact CoefficientSplit.heq_ext
        (congrArg CoefficientSplit.tailContent houter)
        (Nat.add_sub_cancel_left q.headDegree r.headDegree)

        rfl rfl

/-- The two literal grouped-split carriers are interchangeable. -/
noncomputable def coefficientTripleEquiv {d n : ℕ} {k : Fin d → ℕ} :
    @LeftCoefficientTriple d n k ≃ @RightCoefficientTriple d n k where
  toFun := leftCoefficientTripleToRight
  invFun := rightCoefficientTripleToLeft
  left_inv := rightCoefficientTripleToLeft_leftCoefficientTripleToRight
  right_inv := leftCoefficientTripleToRight_rightCoefficientTripleToLeft

theorem coefficientProduct_left_eq_sum_triple {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct (fun n k => coefficientProduct F G n k) H n k =
      ∑ p : @LeftCoefficientTriple d n k,
        leftCoefficientTripleTerm F G H p := by
  classical
  unfold coefficientProduct
  simp only [Finset.sum_mul]
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro i
  simp only [leftCoefficientTripleTerm, coefficientTripleTerm]
  have hix : i.headDegree ≤ x.headDegree :=
    Nat.le_of_lt_succ i.1.1.isLt
  have hxn : x.headDegree ≤ n :=
    Nat.le_of_lt_succ x.1.1.isLt
  have hdegree :
      n - i.headDegree - (x.headDegree - i.headDegree) = n - x.headDegree := by
    omega
  have hcontent :
      (fun j => k j - i.headContent j - i.tailContent j) = x.tailContent := by
    funext j
    simp only [CoefficientSplit.headContent, CoefficientSplit.tailContent,
      BoundedContent.toContent]
    have hij := i.2 j
    have hxj := x.2 j
    simp only [CoefficientSplit.headContent,
      BoundedContent.toContent] at hij hxj
    omega
  rw [hdegree, hcontent]

theorem coefficientProduct_right_eq_sum_triple {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F
      (fun n k => coefficientProduct G H n k) n k =
      ∑ p : @RightCoefficientTriple d n k,
        rightCoefficientTripleTerm F G H p := by
  classical
  unfold coefficientProduct
  simp only [Finset.mul_sum]
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro i
  simp only [rightCoefficientTripleTerm, coefficientTripleTerm]
  rw [Nat.mul_assoc]
  have hcontent :
      (fun j => k j - x.headContent j - i.headContent j) = i.tailContent := by
    funext j
    simp only [CoefficientSplit.headContent, CoefficientSplit.tailContent,
      BoundedContent.toContent]
    have hxj := x.2 j
    have hij := i.2 j
    simp only [CoefficientSplit.tailContent,
      BoundedContent.toContent] at hxj hij
    omega
  rw [hcontent]

/-- Exact associativity of the finite degree/content product. -/
theorem coefficientProduct_assoc {d : ℕ}
    (F G H : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct (fun n k => coefficientProduct F G n k) H n k =
      coefficientProduct F
        (fun n k => coefficientProduct G H n k) n k := by
  rw [coefficientProduct_left_eq_sum_triple F G H n k,
    coefficientProduct_right_eq_sum_triple F G H n k,
    Fintype.sum_equiv (coefficientTripleEquiv (d := d) (n := n) (k := k))]
  intro p
  obtain ⟨q, r⟩ := p
  simp only [rightCoefficientTripleTerm,
    leftCoefficientTripleTerm, CoefficientSplit.headDegree,
    CoefficientSplit.headContent]
  have hr : r.headDegree ≤ q.headDegree :=
    Nat.le_of_lt_succ r.1.1.isLt
  congr 1

/-- Right-factor transport preserves the paper's finite product carrier. -/
theorem coefficientProduct_congr_right {d : ℕ}
    {F G H : ℕ → (Fin d → ℕ) → ℕ}
    (h : ∀ n k, G n k = H n k) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F G n k = coefficientProduct F H n k := by
  classical
  unfold coefficientProduct
  apply Finset.sum_congr rfl
  intro q _
  rw [h]

theorem removeSingletonContent_self {d : ℕ} (k : Fin d → ℕ) (a : Fin d) :
    removeSingletonContent k a a = k a - 1 := by
  simp only [removeSingletonContent]
  rfl

/-- Remove one actual singleton from a bounded content vector. -/
def BoundedContent.removeSingleton {d : ℕ} {k : Fin d → ℕ}
    (a : Fin d) (h : BoundedContent k) :
    BoundedContent (removeSingletonContent k a) :=
  fun j => ⟨if j = a then h.toContent j - 1 else h.toContent j, by
    have hj : h.toContent j < k j + 1 := (h j).isLt
    show (if j = a then h.toContent j - 1 else h.toContent j) <
      removeSingletonContent k a j + 1
    simp only [removeSingletonContent]
    split
    · omega
    · omega⟩

theorem BoundedContent.removeSingleton_toContent {d : ℕ} {k : Fin d → ℕ}
    (a : Fin d) (h : BoundedContent k) :
    (BoundedContent.removeSingleton a h).toContent =
      fun j => if j = a then h.toContent j - 1 else h.toContent j := rfl

/-- Cast a head bounded after removing one singleton back to the whole target. -/
def BoundedContent.addSingleton {d : ℕ} {k : Fin d → ℕ}
    {a : Fin d} (hk : 0 < k a)
    (h : BoundedContent (removeSingletonContent k a)) : BoundedContent k :=
  BoundedContent.castValueLe h (fun j => by
    have hj : h.toContent j < removeSingletonContent k a j + 1 := (h j).isLt
    by_cases hja : j = a
    · subst hja
      simp only [removeSingletonContent, ite_true] at hj ⊢
      omega
    · simp only [removeSingletonContent, hja, ite_false] at hj ⊢
      omega)

theorem BoundedContent.addSingleton_toContent {d : ℕ} {k : Fin d → ℕ}
    {a : Fin d} (hk : 0 < k a)
    (h : BoundedContent (removeSingletonContent k a)) :
    (BoundedContent.addSingleton hk h).toContent = h.toContent :=
  BoundedContent.castValueLe_toContent h _

/-- Keep the left-factor content unchanged while moving the selected
singleton from a positive right residual into the target bound. -/
def BoundedContent.castResidualSingleton {d : ℕ} {k : Fin d → ℕ}
    {a : Fin d} (h : BoundedContent k)
    (hres : 0 < BoundedContent.residual k h a) :
    BoundedContent (removeSingletonContent k a) := by
  have hares : h.toContent a < k a := by
    simp only [BoundedContent.residual] at hres
    omega
  exact BoundedContent.castValueLe h (fun j => by
    have hj : h.toContent j ≤ k j :=
      Nat.le_of_lt_succ (h j).isLt
    by_cases hja : j = a
    · subst hja
      rw [removeSingletonContent_self]
      omega
    · simp only [removeSingletonContent, hja, ite_false]
      exact hj)

theorem BoundedContent.castResidualSingleton_toContent {d : ℕ}
    {k : Fin d → ℕ} {a : Fin d} (h : BoundedContent k)
    (hres : 0 < BoundedContent.residual k h a) :
    (BoundedContent.castResidualSingleton h hres).toContent =
      h.toContent :=
  by
    refine BoundedContent.castValueLe_toContent h (fun j => ?_)
    have hj : h.toContent j ≤ k j :=
      Nat.le_of_lt_succ (h j).isLt
    by_cases hja : j = a
    · subst hja
      rw [removeSingletonContent_self]
      simp only [BoundedContent.residual] at hres
      omega
    · simp only [removeSingletonContent, hja, ite_false]
      exact hj

/-- Move the selected singleton coordinate from the outside of a finite
content split to a positive residual coordinate on the right. -/
def singletonRemoveCarrierForward {d : ℕ} {k : Fin d → ℕ} :
    {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
      0 < k x.1} →
    {y : BoundedContent k × Fin d //
      0 < BoundedContent.residual k y.1 y.2} := by
  intro x
  obtain ⟨s, hk⟩ := x
  obtain ⟨a, h⟩ := s
  have hka : 0 < k a := hk
  have hxa : h.toContent a < k a := by
    show (h a).val < k a
    have hle : h.toContent a ≤ removeSingletonContent k a a :=
      Nat.le_of_lt_succ (h a).isLt
    have heq := removeSingletonContent_self k a
    omega
  have hres :
      0 < BoundedContent.residual k
        (BoundedContent.addSingleton hk h) a := by
    simp only [BoundedContent.residual,
      BoundedContent.addSingleton_toContent]
    omega
  exact ⟨(BoundedContent.addSingleton hk h, a), hres⟩

/-- Move a positive residual singleton coordinate back to the outside of the
same finite content split. -/
def singletonRemoveCarrierBackward {d : ℕ} {k : Fin d → ℕ} :
    {y : BoundedContent k × Fin d //
      0 < BoundedContent.residual k y.1 y.2} →
    {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
      0 < k x.1} := by
  intro y
  obtain ⟨⟨h, a⟩, hres⟩ := y
  have hk : 0 < k a := by
    simp only [BoundedContent.residual] at hres
    omega
  exact ⟨⟨a, BoundedContent.castResidualSingleton h hres⟩, hk⟩

theorem singletonRemoveCarrierForward_backward {d : ℕ} {k : Fin d → ℕ}
    (y : {y : BoundedContent k × Fin d //
      0 < BoundedContent.residual k y.1 y.2}) :
    singletonRemoveCarrierForward
      (singletonRemoveCarrierBackward y) = y := by
  obtain ⟨⟨h, a⟩, hres⟩ := y
  apply Subtype.ext
  simp only [singletonRemoveCarrierForward, singletonRemoveCarrierBackward]
  apply Prod.ext
  · apply BoundedContent.ext
    intro j
    rfl
  · rfl

theorem singletonRemoveCarrierBackward_forward {d : ℕ} {k : Fin d → ℕ}
    (x : {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
      0 < k x.1}) :
    singletonRemoveCarrierBackward
      (singletonRemoveCarrierForward x) = x := by
  obtain ⟨s, hk⟩ := x
  obtain ⟨a, h⟩ := s
  apply Subtype.ext
  simp only [singletonRemoveCarrierForward, singletonRemoveCarrierBackward]
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply BoundedContent.ext
    intro j
    rfl

/-- The two literal finite singleton-content carriers are interchangeable. -/
def singletonRemoveCarrierEquiv {d : ℕ} {k : Fin d → ℕ} :
    {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
      0 < k x.1} ≃
    {y : BoundedContent k × Fin d //
      0 < BoundedContent.residual k y.1 y.2} where
  toFun := singletonRemoveCarrierForward
  invFun := singletonRemoveCarrierBackward
  left_inv := singletonRemoveCarrierBackward_forward
  right_inv := singletonRemoveCarrierForward_backward

/-- Convert a finite conditional sum to the corresponding subtype sum. -/
theorem sumSubtype_eq_sum_ite {ι : Type _} {M : Type _}
    [AddCommMonoid M] [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → M) :
    ∑ x : Subtype p, f x.val =
      ∑ i, if p i then f i else 0 := by
  have hmem : ∀ x, x ∈ Finset.univ.filter p ↔ p x := by
    intro x
    simp
  have hsub := @Finset.sum_subtype ι M _ p (Subtype.fintype p)
    (Finset.univ.filter p) hmem f
  rw [← Finset.sum_filter, hsub]

/-- Pull a fixed left multiplier through a finite conditional sum. -/
theorem sumSubtype_mul_left
    {α M : Type _} [Semiring M] [Fintype α]
    (p : α → Prop) [DecidablePred p]
    (r f : α → M) :
    ∑ i, r i * (if p i then f i else 0) =
      ∑ x : Subtype p, r x.val * f x.val := by
  simp only [mul_ite]
  rw [sumSubtype_eq_sum_ite p (fun i => r i * f i)]
  simp only [mul_zero]

/-- Regroup a conditional dependent sum over the literal Sigma carrier. -/
def sigmaSubtypeCarrierEquiv {α : Type _} {β : α → Type _}
    (p : α → Prop) :
    (Σ s : Subtype p, β s.val) ≃
      {x : Σ a, β a // p x.1} where
  toFun x := ⟨⟨x.1.val, x.2⟩, x.1.property⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_ite_sum_eq_sigma_subtype
    {α M : Type _} [AddCommMonoid M] [Fintype α]
    {β : α → Type _} [∀ a, Fintype (β a)] (p : α → Prop)
    [DecidablePred p] (f : ∀ a, β a → M) :
    (∑ a, if p a then ∑ b, f a b else 0) =
      ∑ x : {x : Σ a, β a // p x.1}, f x.1.1 x.1.2 := by
  have hmem : ∀ x, x ∈ Finset.univ.filter p ↔ p x := by
    intro x
    simp
  have hsub := @Finset.sum_subtype α M _ p (Subtype.fintype p)
    (Finset.univ.filter p) hmem (fun a => ∑ b, f a b)
  rw [← Finset.sum_filter, hsub]
  rw [← Fintype.sum_sigma (fun x : Σ s : Subtype p, β s.val =>
    f x.1.1 x.2)]
  exact Fintype.sum_equiv (sigmaSubtypeCarrierEquiv p)
    (fun x => f x.1.1 x.2) (fun x => f x.1.1 x.1.2)
    (fun _ => rfl)

/-- The common left carrier for moving one singleton across a product. -/
noncomputable def singletonProductLeftTerm {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ)
    (p : Fin (n + 1) ×
      {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
        0 < k x.1}) : ℕ :=
  F p.1.val p.2.1.2.toContent *
    G (n - p.1.val)
      (BoundedContent.residual
        (removeSingletonContent k p.2.1.1) p.2.1.2)

/-- The common right carrier for moving one singleton across a product. -/
noncomputable def singletonProductRightTerm {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ)
    (p : Fin (n + 1) ×
      {y : BoundedContent k × Fin d //
        0 < BoundedContent.residual k y.1 y.2}) : ℕ :=
  F p.1.val p.2.1.1.toContent *
    G (n - p.1.val)
      (removeSingletonContent
        (BoundedContent.residual k p.2.1.1) p.2.1.2)

/-- The literal cast identity for the paper's singleton-product carrier. -/
theorem BoundedContent.removeSingleton_residual_castValueLe
    {d : ℕ} {k : Fin d → ℕ} {a : Fin d}
    (hk : 0 < k a) (h : BoundedContent (removeSingletonContent k a)) :
    removeSingletonContent
      (BoundedContent.residual k
        (BoundedContent.addSingleton hk h)) a =
      BoundedContent.residual
        (removeSingletonContent k a) h := by
  funext j
  simp only [BoundedContent.residual]
  by_cases hja : j = a
  · rw [hja]
    simp only [removeSingletonContent, ite_true]
    have hraj : removeSingletonContent k a a = k a - 1 :=
      removeSingletonContent_self k a
    have hbound : h.toContent a ≤ removeSingletonContent k a a :=
      Nat.le_of_lt_succ (h a).isLt
    exact Nat.sub_right_comm _ _ _
  · have hraj : removeSingletonContent k a j = k j := by
      unfold removeSingletonContent
      rw [ite_eq_right hja]
    simp only [BoundedContent.residual,
      BoundedContent.addSingleton_toContent,
      removeSingletonContent, hja, ite_false]

/-- A singleton head commutes across an exact finite coefficient product. -/
theorem singletonTailCoefficient_product_right {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    singletonTailCoefficient
      (fun n k => coefficientProduct F G n k) (n + 1) k =
      coefficientProduct F
        (fun n k => singletonTailCoefficient G n k) (n + 1) k := by
  classical
  rw [singletonTailCoefficient_succ, coefficientProduct_eq_sum_head]
  rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self]
  have hlast :
      ∑ h : BoundedContent k,
          F (n + 1) h.toContent *
            singletonTailCoefficient G 0
              (BoundedContent.residual k h) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    simp
  rw [hlast, add_zero]
  simp only [coefficientProduct_eq_sum_head]
  rw [← sumSubtype_eq_sum_ite
    (fun a => 0 < k a)
    (fun a =>
      ∑ N : Fin (n + 1),
        ∑ h : BoundedContent (removeSingletonContent k a),
          F N.val h.toContent *
            G (n - N.val)
              (BoundedContent.residual
                (removeSingletonContent k a) h))]
  rw [Finset.sum_comm]
  have hleft : ∀ N : Fin (n + 1),
      (∑ a : Fin d,
          if 0 < k a then
            ∑ h : BoundedContent (removeSingletonContent k a),
              F N.val h.toContent *
                G (n - N.val)
                  (BoundedContent.residual
                    (removeSingletonContent k a) h)
          else 0) =
      ∑ x : {x : Σ a : Fin d,
                BoundedContent (removeSingletonContent k a) //
              0 < k x.1},
        singletonProductLeftTerm F G n k (N, x) :=
    fun N => by
      rw [sum_ite_sum_eq_sigma_subtype
        (fun a => 0 < k a)
        (fun a h =>
          F N.val h.toContent *
            G (n - N.val)
              (BoundedContent.residual
                (removeSingletonContent k a) h))]
      simp only [singletonProductLeftTerm]
  have hright : ∀ N : Fin (n + 1),
      ∑ h : BoundedContent k,
          F N.val h.toContent *
            singletonTailCoefficient G (n + 1 - N.val)
              (BoundedContent.residual k h) =
      ∑ y : {y : BoundedContent k × Fin d //
        0 < BoundedContent.residual k y.1 y.2},
        singletonProductRightTerm F G n k (N, y) := by
    intro N
    have hdeg : n + 1 - N.val = (n - N.val) + 1 := by omega
    rw [hdeg]
    simp only [singletonTailCoefficient_succ, Finset.mul_sum]
    rw [← Fintype.sum_prod_type
      (fun q : BoundedContent k × Fin d =>
        F N.val q.1.toContent *
          (if 0 < BoundedContent.residual k q.1 q.2 then
            G (n - N.val)
              (removeSingletonContent
                (BoundedContent.residual k q.1) q.2)
          else 0))]
    exact (sumSubtype_mul_left
      (fun q : BoundedContent k × Fin d =>
        0 < BoundedContent.residual k q.1 q.2)
      (fun q : BoundedContent k × Fin d => F N.val q.1.toContent)
      (fun q : BoundedContent k × Fin d =>
        G (n - N.val)
          (removeSingletonContent
            (BoundedContent.residual k q.1) q.2))).trans
      (by simp only [singletonProductRightTerm])
  have hleftSub : ∀ N : Fin (n + 1),
      (∑ a : {a : Fin d // 0 < k a},
          ∑ h : BoundedContent (removeSingletonContent k a.val),
            F N.val h.toContent *
              G (n - N.val)
                (BoundedContent.residual
                  (removeSingletonContent k a.val) h)) =
      ∑ x : {x : Σ a : Fin d,
                BoundedContent (removeSingletonContent k a) //
              0 < k x.1},
        singletonProductLeftTerm F G n k (N, x) :=
    fun N => by
      rw [sumSubtype_eq_sum_ite
        (fun a => 0 < k a)
        (fun a =>
          ∑ h : BoundedContent (removeSingletonContent k a),
            F N.val h.toContent *
              G (n - N.val)
                (BoundedContent.residual
                  (removeSingletonContent k a) h))]
      exact hleft N
  apply Finset.sum_congr rfl
  intro N _
  rw [hleftSub N]
  simp only [Fin.val_castSucc]
  rw [hright N]
  exact Fintype.sum_equiv singletonRemoveCarrierEquiv
    (fun x :
      {x : Σ a : Fin d, BoundedContent (removeSingletonContent k a) //
        0 < k x.1} =>
      singletonProductLeftTerm F G n k (N, x))
    (fun y :
      {y : BoundedContent k × Fin d //
        0 < BoundedContent.residual k y.1 y.2} =>
      singletonProductRightTerm F G n k (N, y))
    (by
      rintro ⟨⟨a, h⟩, hk⟩
      change F N.val h.toContent *
          G (n - N.val)
            (BoundedContent.residual
              (removeSingletonContent k a) h) =
        F N.val (BoundedContent.addSingleton hk h).toContent *
          G (n - N.val)
            (removeSingletonContent
              (BoundedContent.residual k
                (BoundedContent.addSingleton hk h)) a)
      rw [BoundedContent.addSingleton_toContent,
        BoundedContent.removeSingleton_residual_castValueLe hk h])

/-- The coefficient inverse of an exact product moves only through the
right-hand factor, as in the paper's repeated inverse expansion. -/
theorem inverseTailCoefficient_product_right {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    inverseTailCoefficient
      (fun n k => coefficientProduct F G n k) n k =
      coefficientProduct F
        (fun n k => inverseTailCoefficient G n k) n k := by
  induction n generalizing k with
  | zero =>
      rw [inverseTailCoefficient_zero]
      unfold coefficientProduct
      apply Finset.sum_congr rfl
      intro q _
      simp
  | succ n ih =>
      rw [inverseTailCoefficient_recurrence]
      have htail :
          singletonTailCoefficient
            (fun p K => inverseTailCoefficient
              (fun q K' => coefficientProduct F G q K') p K) (n + 1) k =
          singletonTailCoefficient
            (fun p K => coefficientProduct F
              (fun q K' => inverseTailCoefficient G q K') p K) (n + 1) k := by
        exact singletonTailCoefficient_congr
          (fun p K => ih K) (n + 1) k
      rw [htail, singletonTailCoefficient_product_right]
      have hsplit :
          coefficientProduct F
            (fun n k => inverseTailCoefficient G n k) (n + 1) k =
          coefficientProduct F
            (fun n k =>
              G n k + singletonTailCoefficient
                (fun n k => inverseTailCoefficient G n k) n k)
            (n + 1) k :=
        coefficientProduct_congr_right
          (F := F)
          (G := fun n k => inverseTailCoefficient G n k)
          (H := fun n k =>
            G n k + singletonTailCoefficient
              (fun n k => inverseTailCoefficient G n k) n k)
          (fun n k => by
            have h := inverseTailCoefficient_recurrence G n k

            omega) (n + 1) k
      rw [hsplit, coefficientProduct_add_right]

end

section

/-! ### Recovering the source of the inverse expansion -/

/-- The literal displayed source whose inverse is the paper's degree-two
coefficient.  Both factors remain actual finite coefficient arrays. -/
noncomputable def secondMomentDisplayedSourceCoefficient {m d : ℕ}
    (σ : Pattern m) (n : ℕ) (k : Fin d → ℕ) : ℕ :=
  coefficientProduct
    (fun N K => clusterCoefficient σ N d K 2) geometricTailCoefficient n k +
  coefficientProduct
    (fun N K => clusterCoefficient σ N d K 1)
    (inverseSquareClusterCoefficient σ) n k

/-- The actual degree-two inverse is the inverse tail of the literal displayed
source `C_2*A^-1 + C_1*A^-2`.  This is the first packaging step of manuscript
`eq:secondexpansion`; it is not yet the final `A^-3e_m^2` transport. -/
theorem secondMomentInverseCoefficient_eq_inverseTail_displayedSource
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    secondMomentInverseCoefficient σ n k =
      inverseTailCoefficient
        (fun n k => secondMomentDisplayedSourceCoefficient σ n k) n k := by
  rw [secondMomentInverseCoefficient_eq_inverseTailCoefficient σ hm n k]
  have hfun :
      (fun (n : ℕ) (k : Fin d → ℕ) =>
          secondMomentClusterSourceCoefficient σ n k) =
        fun (n : ℕ) (k : Fin d → ℕ) =>
          secondMomentDisplayedSourceCoefficient σ n k := by
    funext n k
    exact secondMomentClusterSourceCoefficient_eq_product_sum σ hm k
  rw [hfun]

end

section

/-! ### The degree-two expansion -/

/-- Left-factor transport preserves the finite coefficient product. -/
theorem coefficientProduct_congr_left {d : ℕ}
    {F G H : ℕ → (Fin d → ℕ) → ℕ}
    (h : ∀ n k, F n k = G n k) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F H n k = coefficientProduct G H n k := by
  classical
  unfold coefficientProduct
  apply Finset.sum_congr rfl
  intro q _
  rw [h]

/-- The coefficient array of the single elementary factor `e_ell`. -/
noncomputable def elementaryDegreeCoefficient {d : ℕ} (ell : ℕ) :
    ℕ → (Fin d → ℕ) → ℕ :=
  fun n k => if n = ell then elementaryContentCoefficient ell k else 0

/-- The manuscript boundary `C_1=e_m`, retained as an exact coefficient array
rather than replaced by a word-order surrogate. -/
theorem clusterCoefficient_oneMark_eq_elementaryDegreeCoefficient
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ) :
    clusterCoefficient σ n d k 1 =
      elementaryDegreeCoefficient (d := d) m n k := by
  by_cases hnm : n = m
  · subst n
    simp only [elementaryDegreeCoefficient, ite_true]
    rw [clusterCoefficient_oneMark_eq_elementary]
  · rw [clusterCoefficient_oneMark_eq_zero_of_ne σ k hnm]
    simp only [elementaryDegreeCoefficient, ite_eq_right hnm]

/-- The coefficient-level carrier `A^{-2}`. -/
noncomputable def inverseSquareGeometricTailCoefficient {d : ℕ} :
    ℕ → (Fin d → ℕ) → ℕ :=
  inverseTailCoefficient geometricTailCoefficient

/-- The coefficient-level carrier `A^{-3}`. -/
noncomputable def inverseCubicGeometricTailCoefficient {d : ℕ} :
    ℕ → (Fin d → ℕ) → ℕ :=
  inverseTailCoefficient inverseSquareGeometricTailCoefficient

/-- The inverse tail of the repeated one-mark inverse is the product with the
literal cubic inverse of `A`; this is the paper's `A^{-3}C_1` transport. -/
theorem inverseTailCoefficient_inverseSquareClusterCoefficient
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    inverseTailCoefficient (inverseSquareClusterCoefficient σ) n k =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        inverseCubicGeometricTailCoefficient n k := by
  have hsource := inverseSquareClusterCoefficient_eq_inverseTailCoefficient_product
    σ hm n k
  have hsourcefun :
      (fun (p : ℕ) (K : Fin d → ℕ) =>
        inverseSquareClusterCoefficient σ p K) =
      fun (p : ℕ) (K : Fin d → ℕ) =>
        inverseTailCoefficient
          (fun q K' => coefficientProduct
            (fun N K => clusterCoefficient σ N d K 1)
            geometricTailCoefficient q K') p K := by
    funext p K
    exact inverseSquareClusterCoefficient_eq_inverseTailCoefficient_product
      σ hm p K
  change inverseTailCoefficient
    (fun (p : ℕ) (K : Fin d → ℕ) =>
      inverseSquareClusterCoefficient σ p K) n k = _
  rw [hsourcefun]
  have hstep :
      (fun (p : ℕ) (K : Fin d → ℕ) =>
        inverseTailCoefficient
          (fun q K' => coefficientProduct
            (fun N K => clusterCoefficient σ N d K 1)
            geometricTailCoefficient q K') p K) =
      fun (p : ℕ) (K : Fin d → ℕ) =>
        coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          (fun q K' => inverseTailCoefficient geometricTailCoefficient q K') p K := by
    funext p K
    exact inverseTailCoefficient_product_right
      (fun N K => clusterCoefficient σ N d K 1) geometricTailCoefficient p K
  rw [hstep, inverseTailCoefficient_product_right]
  rfl

/-- The exact product form before specializing `C_1` to `e_m`. -/
theorem secondMomentInverseCoefficient_eq_degreeTwoProductSources
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    secondMomentInverseCoefficient σ n k =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 2)
        inverseSquareGeometricTailCoefficient n k +
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        (fun n k => coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          inverseCubicGeometricTailCoefficient n k) n k := by
  rw [secondMomentInverseCoefficient_eq_inverseTail_displayedSource σ hm k]
  simp only [secondMomentDisplayedSourceCoefficient]
  rw [inverseTailCoefficient_add, inverseTailCoefficient_product_right,
    inverseTailCoefficient_product_right]
  have hsecond :
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        (fun n k => inverseTailCoefficient
          (inverseSquareClusterCoefficient σ) n k) n k =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        (fun n k => coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          inverseCubicGeometricTailCoefficient n k) n k :=
    coefficientProduct_congr_right
      (fun n k =>
        inverseTailCoefficient_inverseSquareClusterCoefficient σ hm k) n k
  rw [hsecond]
  rfl

/-- The literal displayed degree-two manuscript endpoint.  The right-hand side
is exactly `A^{-2}C_2+A^{-3}e_m^2`; no symmetry assumption is consumed. -/
theorem markedCoefficient_two_eq_secondMomentDisplayedDegreeTwo
    {m n d : ℕ} (σ : Pattern m) (hm : 0 < m) (k : Fin d → ℕ) :
    markedCoefficient (n := n) σ k 2 =
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 2)
        inverseSquareGeometricTailCoefficient n k +
      coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k => coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseCubicGeometricTailCoefficient n k) n k := by
  have houter :
      coefficientProduct
        (fun N K => clusterCoefficient σ N d K 1)
        (fun n k => coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          inverseCubicGeometricTailCoefficient n k) n k =
      coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k => coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          inverseCubicGeometricTailCoefficient n k) n k :=
    coefficientProduct_congr_left
      (fun N K =>
        clusterCoefficient_oneMark_eq_elementaryDegreeCoefficient σ K) n k
  have hinnerfun :
      (fun (p : ℕ) (K : Fin d → ℕ) =>
        coefficientProduct
          (fun N K => clusterCoefficient σ N d K 1)
          inverseCubicGeometricTailCoefficient p K) =
      fun (p : ℕ) (K : Fin d → ℕ) =>
        coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseCubicGeometricTailCoefficient p K := by
    funext p K
    exact coefficientProduct_congr_left
      (fun N K =>
        clusterCoefficient_oneMark_eq_elementaryDegreeCoefficient σ K) p K
  rw [markedCoefficient_two_eq_secondMomentInverseCoefficient σ hm k,
    secondMomentInverseCoefficient_eq_degreeTwoProductSources σ hm k,
    houter, hinnerfun]

end

section

/-! ### Off-diagonal marks and their coefficient expansion -/

/-- The complete family mark vector selecting one occurrence of each of two
distinct family members. -/
def offDiagonalMarkVector {m : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) : PatternMember B → ℕ :=
  fun ρ => if ρ = σ then 1 else if ρ = τ then 1 else 0

/-- The unique bounded multidegree consuming both off-diagonal marks. -/
def offDiagonalFullMultidegree {m : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) :
    BoundedMixedMultidegree (offDiagonalMarkVector σ τ) := by
  intro ρ
  by_cases hρ : ρ = σ
  · exact ⟨1, by simp [offDiagonalMarkVector, hρ]⟩
  · by_cases hρτ : ρ = τ
    · exact ⟨1, by simp [offDiagonalMarkVector, hρτ]⟩
    · exact ⟨0, by simp [offDiagonalMarkVector, hρ, hρτ]⟩

/-- The unique bounded multidegree consuming only the `σ` mark. -/
def offDiagonalSigmaMultidegree {m : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) :
    BoundedMixedMultidegree (offDiagonalMarkVector σ τ) := by
  intro ρ
  by_cases hρ : ρ = σ
  · exact ⟨1, by simp [offDiagonalMarkVector, hρ]⟩
  · exact ⟨0, by simp [offDiagonalMarkVector, hρ]⟩

/-- The unique bounded multidegree consuming only the `τ` mark. -/
def offDiagonalTauMultidegree {m : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) :
    BoundedMixedMultidegree (offDiagonalMarkVector σ τ) := by
  intro ρ
  by_cases hρ : ρ = τ
  · exact ⟨1, by simp [offDiagonalMarkVector, hρ]⟩
  · exact ⟨0, by simp [offDiagonalMarkVector, hρ]⟩

theorem offDiagonalFullMultidegree_toMultidegree
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B) :
    (offDiagonalFullMultidegree σ τ).toMultidegree =
      offDiagonalMarkVector σ τ := by
  funext ρ
  by_cases hρ : ρ = σ
  · subst hρ
    simp [BoundedMixedMultidegree.toMultidegree, offDiagonalFullMultidegree,
      offDiagonalMarkVector]
  · by_cases hρτ : ρ = τ
    · subst hρτ
      simp [BoundedMixedMultidegree.toMultidegree, offDiagonalFullMultidegree,
        offDiagonalMarkVector, hρ]
    · simp [BoundedMixedMultidegree.toMultidegree, offDiagonalFullMultidegree,
        offDiagonalMarkVector, hρ, hρτ]

theorem offDiagonalSigmaMultidegree_toMultidegree
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B) :
    (offDiagonalSigmaMultidegree σ τ).toMultidegree =
      (fun ρ => if ρ = σ then 1 else 0) := by
  funext ρ
  by_cases hρ : ρ = σ
  · subst hρ
    simp [BoundedMixedMultidegree.toMultidegree, offDiagonalSigmaMultidegree]
  · simp [BoundedMixedMultidegree.toMultidegree, offDiagonalSigmaMultidegree,
      hρ]

theorem offDiagonalTauMultidegree_toMultidegree
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B) :
    (offDiagonalTauMultidegree σ τ).toMultidegree =
      (fun ρ => if ρ = τ then 1 else 0) := by
  funext ρ
  by_cases hρ : ρ = τ
  · subst hρ
    simp [BoundedMixedMultidegree.toMultidegree, offDiagonalTauMultidegree]
  · simp [BoundedMixedMultidegree.toMultidegree, offDiagonalTauMultidegree,
      hρ]

/-- A bounded off-diagonal multidegree consuming both marks is the complete
one-at-each-family-member vector. -/
theorem offDiagonalBoundedMultidegree_eq_full
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (s : BoundedMixedMultidegree (offDiagonalMarkVector σ τ))
    (hσ : (s σ).val = 1) (hτ : (s τ).val = 1) :
    s = offDiagonalFullMultidegree σ τ := by
  funext ρ
  by_cases hρ : ρ = σ
  · have hcur : (s ρ).val = 1 := by
      rw [hρ]; exact hσ
    have hctor : (offDiagonalFullMultidegree σ τ ρ).val = 1 := by
      simp [offDiagonalFullMultidegree, hρ]
    exact Fin.ext (hcur.trans hctor.symm)
  · by_cases hρτ : ρ = τ
    · have hcur : (s ρ).val = 1 := by
        rw [hρτ]; exact hτ
      have hctor : (offDiagonalFullMultidegree σ τ ρ).val = 1 := by
        simp [offDiagonalFullMultidegree, hρτ]
        split <;> rfl
      exact Fin.ext (hcur.trans hctor.symm)
    · have hbound := (s ρ).isLt
      have hr : offDiagonalMarkVector σ τ ρ = 0 := by
        simp [offDiagonalMarkVector, hρ, hρτ]
      have hzero : (s ρ).val = 0 := by omega
      have hctor : (offDiagonalFullMultidegree σ τ ρ).val = 0 := by
        simp [offDiagonalFullMultidegree, hρ, hρτ]
      exact Fin.ext (hzero.trans hctor.symm)

/-- A bounded off-diagonal multidegree consuming only the `σ` mark is the
canonical `σ`-slice. -/
theorem offDiagonalBoundedMultidegree_eq_sigma
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (_hστ : σ ≠ τ)
    (s : BoundedMixedMultidegree (offDiagonalMarkVector σ τ))
    (hσ : (s σ).val = 1) (hτ : (s τ).val = 0) :
    s = offDiagonalSigmaMultidegree σ τ := by
  funext ρ
  by_cases hρ : ρ = σ
  · have hcur : (s ρ).val = 1 := by
      rw [hρ]; exact hσ
    have hctor : (offDiagonalSigmaMultidegree σ τ ρ).val = 1 := by
      simp [offDiagonalSigmaMultidegree, hρ]
    exact Fin.ext (hcur.trans hctor.symm)
  · by_cases hρτ : ρ = τ
    · have hcur : (s ρ).val = 0 := by
        rw [hρτ]; exact hτ
      have hctor : (offDiagonalSigmaMultidegree σ τ ρ).val = 0 := by
        simp [offDiagonalSigmaMultidegree, hρ]
      exact Fin.ext (hcur.trans hctor.symm)
    · have hbound := (s ρ).isLt
      have hr : offDiagonalMarkVector σ τ ρ = 0 := by
        simp [offDiagonalMarkVector, hρ, hρτ]
      have hzero : (s ρ).val = 0 := by omega
      have hctor : (offDiagonalSigmaMultidegree σ τ ρ).val = 0 := by
        simp [offDiagonalSigmaMultidegree, hρ]
      exact Fin.ext (hzero.trans hctor.symm)

/-- A bounded off-diagonal multidegree consuming only the `τ` mark is the
canonical `τ`-slice. -/
theorem offDiagonalBoundedMultidegree_eq_tau
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (_hστ : σ ≠ τ)
    (s : BoundedMixedMultidegree (offDiagonalMarkVector σ τ))
    (hσ : (s σ).val = 0) (hτ : (s τ).val = 1) :
    s = offDiagonalTauMultidegree σ τ := by
  funext ρ
  by_cases hρ : ρ = τ
  · have hcur : (s ρ).val = 1 := by
      rw [hρ]; exact hτ
    have hctor : (offDiagonalTauMultidegree σ τ ρ).val = 1 := by
      simp [offDiagonalTauMultidegree, hρ]
    exact Fin.ext (hcur.trans hctor.symm)
  · by_cases hρσ : ρ = σ
    · have hcur : (s ρ).val = 0 := by
        rw [hρσ]; exact hσ
      have hctor : (offDiagonalTauMultidegree σ τ ρ).val = 0 := by
        simp [offDiagonalTauMultidegree, hρ]
      exact Fin.ext (hcur.trans hctor.symm)
    · have hbound := (s ρ).isLt
      have hr : offDiagonalMarkVector σ τ ρ = 0 := by
        simp [offDiagonalMarkVector, hρσ, hρ]
      have hzero : (s ρ).val = 0 := by omega
      have hctor : (offDiagonalTauMultidegree σ τ ρ).val = 0 := by
        simp [offDiagonalTauMultidegree, hρ]
      exact Fin.ext (hzero.trans hctor.symm)

/-- A bounded off-diagonal multidegree consuming neither family mark is the
canonical zero slice. -/
theorem offDiagonalBoundedMultidegree_eq_zero
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (s : BoundedMixedMultidegree (offDiagonalMarkVector σ τ))
    (hσ : (s σ).val = 0) (hτ : (s τ).val = 0) :
    s = fun _ => 0 := by
  funext ρ
  by_cases hρ : ρ = σ
  · have hcur : (s ρ).val = 0 := by
      rw [hρ]; exact hσ
    exact Fin.ext hcur
  · by_cases hρτ : ρ = τ
    · have hcur : (s ρ).val = 0 := by
        rw [hρτ]; exact hτ
      exact Fin.ext hcur
    · have hr :
          offDiagonalMarkVector σ τ ρ = 0 := by
        simp [offDiagonalMarkVector, hρ, hρτ]
      have hzero : (s ρ).val = 0 := by omega
      exact Fin.ext hzero

/-- Removing the complete off-diagonal head leaves no family marks. -/
theorem offDiagonalFullMultidegree_residual
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B) :
    BoundedMixedMultidegree.residual
      (offDiagonalMarkVector σ τ) (offDiagonalFullMultidegree σ τ) =
      fun _ => 0 := by
  funext ρ
  simp [BoundedMixedMultidegree.residual,
    offDiagonalFullMultidegree_toMultidegree]

/-- Removing the `σ` head leaves exactly the `τ` mark. -/
theorem offDiagonalSigmaMultidegree_residual
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (hστ : σ ≠ τ) :
    BoundedMixedMultidegree.residual
      (offDiagonalMarkVector σ τ) (offDiagonalSigmaMultidegree σ τ) =
      fun ρ => if ρ = τ then 1 else 0 := by
  funext ρ
  simp only [BoundedMixedMultidegree.residual,
    offDiagonalSigmaMultidegree_toMultidegree, offDiagonalMarkVector]
  by_cases hρ : ρ = σ
  · have hρτ : ¬ ρ = τ := by
      intro h
      exact hστ (hρ.symm.trans h)
    simp [hρτ]
  · by_cases hρτ : ρ = τ
    · have hτσ : ¬ τ = σ := fun h => hστ h.symm
      rw [ite_eq_right hρ, ite_eq_right hρ, hρτ]
      omega
    · simp [hρ, hρτ]

/-- Removing the `τ` head leaves exactly the `σ` mark. -/
theorem offDiagonalTauMultidegree_residual
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (hστ : σ ≠ τ) :
    BoundedMixedMultidegree.residual
      (offDiagonalMarkVector σ τ) (offDiagonalTauMultidegree σ τ) =
      fun ρ => if ρ = σ then 1 else 0 := by
  funext ρ
  simp only [BoundedMixedMultidegree.residual,
    offDiagonalTauMultidegree_toMultidegree, offDiagonalMarkVector]
  by_cases hρ : ρ = τ
  · have hρσ : ¬ ρ = σ := by
      intro h
      exact hστ (h.symm.trans hρ)
    simp [hρσ]
  · by_cases hρσ : ρ = σ
    · rw [ite_eq_right hρ]
      rfl
    · simp [hρ, hρσ]

/-- Every bounded off-diagonal multidegree is exactly one of the four literal
paper cases: both marks, only `σ`, only `τ`, or neither mark. -/
theorem sum_offDiagonalBoundedMultidegree
    {m : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B)
    (hστ : σ ≠ τ)
    (F : BoundedMixedMultidegree (offDiagonalMarkVector σ τ) → ℕ) :
    ∑ s : BoundedMixedMultidegree (offDiagonalMarkVector σ τ), F s =
      F (offDiagonalFullMultidegree σ τ) +
      F (offDiagonalSigmaMultidegree σ τ) +
      F (offDiagonalTauMultidegree σ τ) +
      F (fun _ => 0) := by
  have huniv :
      (Finset.univ :
        Finset (BoundedMixedMultidegree (offDiagonalMarkVector σ τ))) =
        {offDiagonalFullMultidegree σ τ,
         offDiagonalSigmaMultidegree σ τ,
         offDiagonalTauMultidegree σ τ,
         (fun _ => 0)} := by
    ext s
    constructor
    · intro _
      by_cases hσ : (s σ).val = 1
      · by_cases hτ : (s τ).val = 1
        · rw [offDiagonalBoundedMultidegree_eq_full σ τ s hσ hτ]
          simp
        · have hbτ := (s τ).isLt
          have hτσ : ¬ τ = σ := fun h => hστ h.symm
          have hrτ : offDiagonalMarkVector σ τ τ = 1 := by
            simp [offDiagonalMarkVector, hτσ]
          have hτzero : (s τ).val = 0 := by omega
          rw [offDiagonalBoundedMultidegree_eq_sigma σ τ hστ s hσ hτzero]
          simp
      · by_cases hτ : (s τ).val = 1
        · have hb := (s σ).isLt
          have hr : offDiagonalMarkVector σ τ σ = 1 := by
            simp [offDiagonalMarkVector]
          have hσzero : (s σ).val = 0 := by omega
          rw [offDiagonalBoundedMultidegree_eq_tau σ τ hστ s hσzero hτ]
          simp
        · have hbσ := (s σ).isLt
          have hrσ : offDiagonalMarkVector σ τ σ = 1 := by
            simp [offDiagonalMarkVector]
          have hσzero : (s σ).val = 0 := by omega
          have hbτ := (s τ).isLt
          have hτσ : ¬ τ = σ := fun h => hστ h.symm
          have hrτ : offDiagonalMarkVector σ τ τ = 1 := by
            simp [offDiagonalMarkVector, hτσ]
          have hτzero : (s τ).val = 0 := by omega
          rw [offDiagonalBoundedMultidegree_eq_zero σ τ s hσzero hτzero]
          simp
    · intro _
      exact Finset.mem_univ s
  have hτσ : ¬ τ = σ := fun h => hστ h.symm
  have hfs : offDiagonalFullMultidegree σ τ ≠
      offDiagonalSigmaMultidegree σ τ := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalFullMultidegree_toMultidegree,
      offDiagonalSigmaMultidegree_toMultidegree] at hf
    have hval := congrFun hf τ
    simp only [offDiagonalMarkVector, hτσ, ite_true, ite_false,
      Nat.one_ne_zero] at hval
  have hft : offDiagonalFullMultidegree σ τ ≠
      offDiagonalTauMultidegree σ τ := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalFullMultidegree_toMultidegree,
      offDiagonalTauMultidegree_toMultidegree] at hf
    have hval := congrFun hf σ
    simp only [offDiagonalMarkVector, hστ, ite_true, ite_false,
      Nat.one_ne_zero] at hval
  have hfz : offDiagonalFullMultidegree σ τ ≠
      (fun _ => 0) := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalFullMultidegree_toMultidegree] at hf
    have hval := congrFun hf σ
    simp only [offDiagonalMarkVector, BoundedMixedMultidegree.toMultidegree,
      ite_true, Fin.val_zero, Nat.one_ne_zero] at hval
  have hst : offDiagonalSigmaMultidegree σ τ ≠
      offDiagonalTauMultidegree σ τ := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalSigmaMultidegree_toMultidegree,
      offDiagonalTauMultidegree_toMultidegree] at hf
    have hval := congrFun hf σ
    simp only [hστ, ite_true, ite_false, Nat.one_ne_zero] at hval
  have hsz : offDiagonalSigmaMultidegree σ τ ≠
      (fun _ => 0) := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalSigmaMultidegree_toMultidegree] at hf
    have hval := congrFun hf σ
    simp only [BoundedMixedMultidegree.toMultidegree, ite_true,
      Fin.val_zero, Nat.one_ne_zero] at hval
  have htz : offDiagonalTauMultidegree σ τ ≠
      (fun _ => 0) := by
    intro h
    have hf := congrArg BoundedMixedMultidegree.toMultidegree h
    rw [offDiagonalTauMultidegree_toMultidegree] at hf
    have hval := congrFun hf τ
    simp only [BoundedMixedMultidegree.toMultidegree, ite_true,
      Fin.val_zero, Nat.one_ne_zero] at hval
  rw [huniv]
  rw [Finset.sum_insert (by simp [hfs, hft, hfz]),
    Finset.sum_insert (by simp [hst, hsz]),
    Finset.sum_insert (by simp [htz]),
    Finset.sum_singleton]
  ring

/-- A genuine mixed cluster with no family marks cannot contain the physical
start demanded by the manuscript cluster boundary. -/
theorem mixedClusterCoefficient_zero_multidegree
    {m N d : ℕ} (B : Finset (Pattern m)) (k : Fin d → ℕ) :
    mixedClusterCoefficient B N d k (fun _ => 0) = 0 := by
  classical
  unfold mixedClusterCoefficient
  apply Finset.sum_eq_zero
  intro M hM
  have hdata := (mem_mixedClusterMarkSets_iff B N _ M).mp hM
  have hempty : M = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    have hcount : mixedMarkCounts M z.1 = 0 := congrFun hdata.2.2.1 z.1
    rw [mixedMarkCounts] at hcount
    have hfilter : z ∈ M.filter (fun w : MixedMark B => w.1 = z.1) := by
      exact Finset.mem_filter.mpr ⟨hz, rfl⟩
    have hpos : 0 < (M.filter (fun w : MixedMark B => w.1 = z.1)).card :=
      Finset.card_pos.mpr ⟨z, hfilter⟩
    rw [hcount] at hpos
    simp at hpos
  have hstart := hdata.2.1.2.1
  rw [hempty] at hstart
  simp [mixedSelectedStarts] at hstart

/-- A one-mark family coefficient is exactly the corresponding one-mark
single-pattern coefficient: the other family variables are set to zero. -/
theorem jointMarkedCoefficient_indicator_eq_markedCoefficient
    {m n d : ℕ} (B : Finset (Pattern m)) (τ : PatternMember B)
    (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (fun ρ => if ρ = τ then 1 else 0) =
      markedCoefficient (n := n) τ.1 k 1 := by
  unfold jointMarkedCoefficient markedCoefficient
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_eq_single_of_mem τ (Finset.mem_univ τ)]
  · simp only [ite_true]
    rw [markedSelections_card_eq_choose]
  · intro ρ _ hρ
    have hmark : (fun ρ : PatternMember B => if ρ = τ then 1 else 0) ρ = 0 := by
      simp [hρ]
    simp [hmark]

/-- The one-mark family coefficient is the literal `A^{-2}e_m` product.  This
is the mixed residual used by every off-diagonal one-mark cluster head. -/
theorem jointMarkedCoefficient_indicator_eq_elementary_inverseSquare
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (τ : PatternMember B) (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (fun ρ => if ρ = τ then 1 else 0) =
      coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        inverseSquareGeometricTailCoefficient n k := by
  rw [jointMarkedCoefficient_indicator_eq_markedCoefficient B τ k,
    markedCoefficient_oneMark_eq_inverseSquareClusterCoefficient τ.1 hm k,
    inverseSquareClusterCoefficient_eq_inverseTailCoefficient_product
      τ.1 hm n k,
    inverseTailCoefficient_product_right]
  exact coefficientProduct_congr_left
    (fun N K =>
      clusterCoefficient_oneMark_eq_elementaryDegreeCoefficient τ.1 K) n k

/-- A one-mark family cluster is exactly one occurrence of the named family
member at the pattern boundary.  In particular its coefficient is the common
`e_m` boundary, independently of the chosen member. -/
theorem mixedClusterCoefficient_indicator_eq_elementaryDegreeCoefficient
    {m n d : ℕ} (B : Finset (Pattern m)) (τ : PatternMember B)
    (k : Fin d → ℕ) :
    mixedClusterCoefficient B n d k (fun ρ => if ρ = τ then 1 else 0) =
      elementaryDegreeCoefficient (d := d) m n k := by
  classical
  by_cases hnm : n = m
  · subst n
    have hsets :
        mixedClusterMarkSets B m (fun ρ => if ρ = τ then 1 else 0) =
          ({({(τ, (0 : ℕ))} : Finset (MixedMark B))} :
            Finset (Finset (MixedMark B))) := by
      ext M
      constructor
      · intro hM
        have hdata := (mem_mixedClusterMarkSets_iff B m _ M).mp hM
        have hall : ∀ z ∈ M, z.1 = τ := by
          intro z hz
          by_contra hne
          have hcountzero :
              mixedMarkCounts M z.1 = 0 := by
            have := congrFun hdata.2.2.1 z.1
            simpa [hne] using this
          have hpos : 0 < mixedMarkCounts M z.1 := by
            rw [mixedMarkCounts]
            exact Finset.card_pos.mpr ⟨z, by simp [hz]⟩
          rw [hcountzero] at hpos
          simp at hpos
        have hfilter :
            M.filter (fun z : MixedMark B => z.1 = τ) = M := by
          ext z
          constructor
          · intro hz
            exact (Finset.mem_filter.mp hz).1
          · intro hz
            exact Finset.mem_filter.mpr ⟨hz, hall z hz⟩
        have hcard : M.card = 1 := by
          have hcount := congrFun hdata.2.2.1 τ
          simpa [mixedMarkCounts, hfilter] using hcount
        rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
        have hzero : z.2 = 0 := by
          have hstart : (0 : ℕ) ∈ mixedSelectedStarts M := hdata.2.1.2.1
          rw [hz] at hstart
          have hstart0 : (0 : ℕ) = z.2 := by
            simpa [mixedSelectedStarts] using hstart
          omega
        have hmember : z.1 = τ := hall z (by
          rw [hz]
          simp)
        have hzpair : z = (τ, (0 : ℕ)) := by
          apply Prod.ext
          · exact hmember
          · exact hzero
        rw [hz, hzpair]
        simp
      · intro hM
        simp only [Finset.mem_singleton] at hM
        subst M
        refine (mem_mixedClusterMarkSets_iff B m _ _).mpr ?_
        constructor
        · intro z hz
          simp only [Finset.mem_singleton] at hz
          subst z
          exact (mem_mixedAvailableMarks_iff B m _).mpr
            (mem_availableStarts_iff.mpr (by omega))
        · constructor
          · rw [mixedSelectedStarts]
            simp
            exact clusterStarts_at_pattern_length_iff.mpr rfl
          · constructor
            · funext ρ
              by_cases hρ : ρ = τ
              · subst ρ
                rw [mixedMarkCounts]
                have hfilter :
                    ({(τ, (0 : ℕ))} : Finset (MixedMark B)).filter
                      (fun z => z.1 = τ) =
                    ({(τ, (0 : ℕ))} : Finset (MixedMark B)) := by
                  ext z
                  simp
                  rintro rfl
                  simp
                rw [hfilter]
                simp
              · have hempty :
                  ({(τ, (0 : ℕ))} : Finset (MixedMark B)).filter
                    (fun z => z.1 = ρ) = ∅ := by
                  ext z
                  constructor
                  · intro hz
                    rcases Finset.mem_filter.mp hz with ⟨hzmem, hzρ⟩
                    rw [Finset.mem_singleton.mp hzmem] at hzρ
                    exact absurd hzρ.symm hρ
                  · intro hz
                    simp at hz
                simp [mixedMarkCounts, hempty, hρ]
            · have hocc : ∀ z ∈ ({(τ, (0 : ℕ))} : Finset (MixedMark B)),
                  OccurrenceAt z.1.1 (τ.1 : Word m m) z.2 := by
                intro z hz
                simp only [Finset.mem_singleton] at hz
                subst z
                refine ⟨by omega, ?_⟩
                intro a b
                simp
              exact fun p =>
                mixedWindowPosetLess_irrefl_of_labeling _
                  ((τ.1 : Word m m))
                  (mixed_selected_occurrences_strict_labeling _ _ hocc) p
    rw [mixedClusterCoefficient, hsets]
    simp only [Finset.sum_singleton]
    have hcanonical :
        ({(τ, (0 : ℕ))} : Finset (MixedMark B)) ∈
          mixedClusterMarkSets B m (fun ρ => if ρ = τ then 1 else 0) := by
      rw [hsets]
      simp
    have hdata :=
      (mem_mixedClusterMarkSets_iff B m _ _).mp hcanonical
    have hchain := mixed_pairCriterion_singleWindow_chain _
      hdata.2.1
    rw [strictMixedWindowLabelContentCount_eq_elementary _
      hdata.2.2.2 hchain k]
    simp [elementaryDegreeCoefficient]
  · have hempty :
        mixedClusterMarkSets B n (fun ρ => if ρ = τ then 1 else 0) = ∅ := by
      ext M
      constructor
      · intro hM
        exfalso
        have hdata := (mem_mixedClusterMarkSets_iff B n _ M).mp hM
        have hall : ∀ z ∈ M, z.1 = τ := by
          intro z hz
          by_contra hne
          have hcountzero :
              mixedMarkCounts M z.1 = 0 := by
            have := congrFun hdata.2.2.1 z.1
            simpa [hne] using this
          have hpos : 0 < mixedMarkCounts M z.1 := by
            rw [mixedMarkCounts]
            exact Finset.card_pos.mpr ⟨z, by simp [hz]⟩
          rw [hcountzero] at hpos
          simp at hpos
        have hfilter :
            M.filter (fun z : MixedMark B => z.1 = τ) = M := by
          ext z
          constructor
          · intro hz
            exact (Finset.mem_filter.mp hz).1
          · intro hz
            exact Finset.mem_filter.mpr ⟨hz, hall z hz⟩
        have hcard : M.card = 1 := by
          have hcount := congrFun hdata.2.2.1 τ
          simpa [mixedMarkCounts, hfilter] using hcount
        rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
        have hfirst : z.2 = 0 := by
          have hstart : (0 : ℕ) ∈ mixedSelectedStarts M := hdata.2.1.2.1
          rw [hz] at hstart
          have hstart0 : (0 : ℕ) = z.2 := by
            simpa [mixedSelectedStarts] using hstart
          omega
        have hlast : z.2 = n - m := by
          have hstart : n - m ∈ mixedSelectedStarts M := hdata.2.1.2.2.1
          rw [hz] at hstart
          have hstartLast : n - m = z.2 := by
            simpa [mixedSelectedStarts] using hstart
          omega
        have hmn : m ≤ n := hdata.2.1.1
        omega
      · intro hM
        simp at hM
    rw [mixedClusterCoefficient, hempty]
    simp [elementaryDegreeCoefficient, hnm]

/-- With no family marks, the joint coefficient is the common zero-mark
inverse `A^{-1}`. -/
theorem jointMarkedCoefficient_zero_multidegree_eq_geometricTail
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (τ : PatternMember B) (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (fun _ => 0) =
      geometricTailCoefficient n k := by
  have hjoint :
      jointMarkedCoefficient B n d k (fun _ => 0) =
        (wordsWithContent n d k).card := by
    classical
    calc
      jointMarkedCoefficient B n d k (fun _ => 0) =
          ∑ _w ∈ wordsWithContent n d k, 1 := by
        unfold jointMarkedCoefficient
        apply Finset.sum_congr rfl
        intro w _
        simp
      _ = (wordsWithContent n d k).card := by simp
  have hmarked :
      markedCoefficient (n := n) τ.1 k 0 =
        (wordsWithContent n d k).card := by
    rw [markedCoefficient_eq_sum_choose τ.1 k 0]
    calc
      (∑ w ∈ wordsWithContent n d k,
          Nat.choose (occurrenceCount τ.1 w) 0) =
          ∑ _w ∈ wordsWithContent n d k, 1 := by
        apply Finset.sum_congr rfl
        intro w _
        simp
      _ = (wordsWithContent n d k).card := by simp
  rw [hjoint, ← hmarked,
    markedCoefficient_zero_marks_eq_geometricTail τ.1 hm k]

/-- The strict-lower form of the paper's repeated one-family correction.
The full-length head vanishes because `e_m` has no degree-zero coefficient
when `0 < m`. -/
theorem coefficientProduct_elementary_nested_inverseSquare_eq_lower
    {m n d : ℕ} (hm : 0 < m) (k : Fin d → ℕ) :
    coefficientProduct
      (elementaryDegreeCoefficient (d := d) m)
      (fun n k =>
        coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseSquareGeometricTailCoefficient n k) n k =
      ∑ N : Fin n, ∑ h : BoundedContent k,
        elementaryDegreeCoefficient (d := d) m N.val h.toContent *
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            inverseSquareGeometricTailCoefficient
            (n - N.val) (BoundedContent.residual k h) := by
  rw [coefficientProduct_eq_sum_head, Fin.sum_univ_castSucc,
    Fin.val_last, Nat.sub_self]
  have hzero :
      ∀ K : Fin d → ℕ,
        coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseSquareGeometricTailCoefficient 0 K = 0 := by
    intro K
    rw [coefficientProduct_eq_sum_head]
    apply Finset.sum_eq_zero
    intro N _
    apply Finset.sum_eq_zero
    intro h _
    have hN : N.val = 0 := Nat.lt_one_iff.mp N.isLt
    rw [hN]
    have hhead :
        elementaryDegreeCoefficient (d := d) m 0 h.toContent = 0 := by
      unfold elementaryDegreeCoefficient
      exact ite_eq_right (by omega)
    rw [hhead, zero_mul]
  have hlast :
      ∑ h : BoundedContent k,
        elementaryDegreeCoefficient (d := d) m n h.toContent *
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            inverseSquareGeometricTailCoefficient 0
            (BoundedContent.residual k h) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    rw [hzero, mul_zero]
  rw [hlast, add_zero]
  simp only [Fin.val_castSucc]

/-- Group the strict-lower off-diagonal mixed convolution into the paper's
full two-family head plus the two identical one-family corrections.  The
complete `PatternMember B` mark vector remains the head carrier. -/
theorem lowerMixedClusterConvolutionCoefficient_offDiagonal_eq_sum_products
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (k : Fin d → ℕ) :
    lowerMixedClusterConvolutionCoefficient B n k
      (offDiagonalMarkVector σ τ) =
      ∑ N : Fin n, ∑ h : BoundedContent k,
        (mixedClusterCoefficient B N.val d h.toContent
            (offDiagonalMarkVector σ τ) *
          geometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h) +
        2 * (elementaryDegreeCoefficient (d := d) m N.val h.toContent *
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            inverseSquareGeometricTailCoefficient
            (n - N.val) (BoundedContent.residual k h))) := by
  rw [lowerMixedClusterConvolutionCoefficient_eq_sum_statistics B k
      (offDiagonalMarkVector σ τ),
    Fintype.sum_prod_type]
  apply Finset.sum_congr
  · rfl
  · intro N _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr
    · rfl
    · intro h _
      rw [sum_offDiagonalBoundedMultidegree σ τ hστ (fun s =>
          mixedClusterCoefficient B N.val d h.toContent s.toMultidegree *
            jointMarkedCoefficient B (n - N.val) d
              (BoundedContent.residual k h)
              (BoundedMixedMultidegree.residual
                (offDiagonalMarkVector σ τ) s))]
      rw [offDiagonalFullMultidegree_toMultidegree,
        offDiagonalFullMultidegree_residual,
        jointMarkedCoefficient_zero_multidegree_eq_geometricTail B hm τ
          (BoundedContent.residual k h),
        offDiagonalSigmaMultidegree_toMultidegree,
        mixedClusterCoefficient_indicator_eq_elementaryDegreeCoefficient B σ
          h.toContent,
        offDiagonalSigmaMultidegree_residual σ τ hστ,
        jointMarkedCoefficient_indicator_eq_elementary_inverseSquare B hm τ
          (BoundedContent.residual k h),
        offDiagonalTauMultidegree_toMultidegree,
        mixedClusterCoefficient_indicator_eq_elementaryDegreeCoefficient B τ
          h.toContent,
        offDiagonalTauMultidegree_residual σ τ hστ,
        jointMarkedCoefficient_indicator_eq_elementary_inverseSquare B hm σ
          (BoundedContent.residual k h)]
      have hzerohead :
          mixedClusterCoefficient B N.val d h.toContent
            (BoundedMixedMultidegree.toMultidegree
              (r := offDiagonalMarkVector σ τ) (fun _ => 0)) = 0 :=
        mixedClusterCoefficient_zero_multidegree B h.toContent
      rw [hzerohead]
      ring

/-- The literal off-diagonal displayed source before inversion by `A`: the
complete mixed-family two-mark source plus two identical one-family
corrections. -/
noncomputable def mixedOffDiagonalDisplayedSourceCoefficient
    {m d : ℕ} {B : Finset (Pattern m)} (σ τ : PatternMember B) :
    ℕ → (Fin d → ℕ) → ℕ :=
  fun n k =>
    coefficientProduct
      (fun N K =>
        mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
      geometricTailCoefficient n k +
    2 * coefficientProduct
      (elementaryDegreeCoefficient (d := d) m)
      (fun n k =>
        coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseSquareGeometricTailCoefficient n k) n k

/-- The displayed mixed source is exactly the full mixed-cluster coefficient
plus its strict-lower convolution.  This assembly consumes both literal
one-family branches; no symmetry premise is introduced. -/
theorem mixedOffDiagonalDisplayedSourceCoefficient_eq_cluster_add_lower
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (k : Fin d → ℕ) :
    mixedOffDiagonalDisplayedSourceCoefficient σ τ n k =
      mixedClusterCoefficient B n d k (offDiagonalMarkVector σ τ) +
      lowerMixedClusterConvolutionCoefficient B n k
        (offDiagonalMarkVector σ τ) := by
  unfold mixedOffDiagonalDisplayedSourceCoefficient
  rw [coefficientProduct_geometricTail_eq_full_add_lower
      (fun N K =>
        mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ)) n k,
    coefficientProduct_elementary_nested_inverseSquare_eq_lower hm k,
    lowerMixedClusterConvolutionCoefficient_offDiagonal_eq_sum_products
      B hm σ τ hστ k]
  have hcombined :
      (∑ N : Fin n, ∑ h : BoundedContent k,
          (mixedClusterCoefficient B N.val d h.toContent
              (offDiagonalMarkVector σ τ) *
            geometricTailCoefficient (n - N.val)
              (BoundedContent.residual k h) +
          2 *
            (elementaryDegreeCoefficient (d := d) m N.val h.toContent *
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseSquareGeometricTailCoefficient
                (n - N.val) (BoundedContent.residual k h)))) =
      (∑ N : Fin n, ∑ h : BoundedContent k,
          mixedClusterCoefficient B N.val d h.toContent
            (offDiagonalMarkVector σ τ) *
          geometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h)) +
      2 *
        (∑ N : Fin n, ∑ h : BoundedContent k,
          elementaryDegreeCoefficient (d := d) m N.val h.toContent *
            coefficientProduct
              (elementaryDegreeCoefficient (d := d) m)
              inverseSquareGeometricTailCoefficient
              (n - N.val) (BoundedContent.residual k h)) := by
    rw [Finset.sum_congr rfl
        (fun N _ => Finset.sum_add_distrib),
      Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
  rw [hcombined]
  ring_nf

/-- Invert the literal off-diagonal displayed source by the paper's `A`
recurrence.  This is the mixed-family analogue of the single-family degree-two
route, retaining the complete family-indexed mark vector. -/
theorem jointMarkedCoefficient_offDiagonal_eq_inverseTail_displayedSource
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) =
      inverseTailCoefficient
        (fun n k =>
          mixedOffDiagonalDisplayedSourceCoefficient σ τ n k) n k := by
  induction n generalizing k with
  | zero =>
      rw [jointMarkedCoefficient_zero B hm, inverseTailCoefficient_zero]
      have hmark :
          ¬ ((∀ j, k j = 0) ∧
            ∀ ρ, offDiagonalMarkVector σ τ ρ = 0) := by
        intro hcond
        have hx := hcond.2 τ
        simp [offDiagonalMarkVector] at hx
      have hsource :
          mixedOffDiagonalDisplayedSourceCoefficient σ τ 0 k = 0 := by
        rw [mixedOffDiagonalDisplayedSourceCoefficient_eq_cluster_add_lower
            B hm σ τ hστ k,
          mixedClusterCoefficient_zero_length B hm,
          lowerMixedClusterConvolutionCoefficient_zero]
      rw [ite_eq_right hmark, hsource]
  | succ n ih =>
      rw [jointMarkedCoefficient_mixedCluster_triangular_recurrence B hm,
        inverseTailCoefficient_succ,
        mixedOffDiagonalDisplayedSourceCoefficient_eq_cluster_add_lower
          B hm σ τ hστ]
      have hsum :
          (∑ a : Fin d,
              if 0 < k a then
                jointMarkedCoefficient B n d
                  (removeSingletonContent k a)
                  (offDiagonalMarkVector σ τ)
              else 0) =
        (∑ a : Fin d,
            if 0 < k a then
              inverseTailCoefficient
                (fun n k =>
                  mixedOffDiagonalDisplayedSourceCoefficient σ τ n k) n
                (removeSingletonContent k a)
            else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : 0 < k a
        · rw [ite_eq_left ha, ite_eq_left ha, ih]
        · rw [ite_eq_right ha, ite_eq_right ha]
      rw [hsum]
      omega

/-- The literal mixed off-diagonal endpoint of manuscript `cor:moments`:
`A^{-2}[t_σ t_τ]C_B + 2A^{-3}e_m^2`.  The two one-family corrections are
proved and consumed separately before the final numerical factor `2`. -/
theorem jointMarkedCoefficient_offDiagonal_eq_mixedSecondDisplayedDegreeTwo
    {m n d : ℕ} (B : Finset (Pattern m)) (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (k : Fin d → ℕ) :
    jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) =
      coefficientProduct
        (fun N K =>
          mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
        inverseSquareGeometricTailCoefficient n k +
      2 * coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k =>
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            inverseCubicGeometricTailCoefficient n k) n k := by
  have hsourcefun :
      (fun (p : ℕ) (K : Fin d → ℕ) =>
        mixedOffDiagonalDisplayedSourceCoefficient σ τ p K) =
        fun (p : ℕ) (K : Fin d → ℕ) =>
          coefficientProduct
            (fun N K =>
              mixedClusterCoefficient B N d K
                (offDiagonalMarkVector σ τ))
            geometricTailCoefficient p K +
          (coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k =>
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseSquareGeometricTailCoefficient n k) p K +
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k =>
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseSquareGeometricTailCoefficient n k) p K) := by
    funext p K
    unfold mixedOffDiagonalDisplayedSourceCoefficient
    ring_nf
  have hfull :
      inverseTailCoefficient
        (fun (p : ℕ) (K : Fin d → ℕ) =>
          coefficientProduct
            (fun N K =>
              mixedClusterCoefficient B N d K
                (offDiagonalMarkVector σ τ))
            geometricTailCoefficient p K) n k =
        coefficientProduct
          (fun N K =>
            mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
          inverseSquareGeometricTailCoefficient n k :=
    inverseTailCoefficient_product_right _ _ n k
  have hone :
      inverseTailCoefficient
        (fun (p : ℕ) (K : Fin d → ℕ) =>
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k =>
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseSquareGeometricTailCoefficient n k) p K) n k =
      coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k =>
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            inverseCubicGeometricTailCoefficient n k) n k := by
    rw [inverseTailCoefficient_product_right]
    exact coefficientProduct_congr_right
      (fun n k =>
        inverseTailCoefficient_product_right
          (elementaryDegreeCoefficient (d := d) m)
          inverseSquareGeometricTailCoefficient n k) n k
  rw [jointMarkedCoefficient_offDiagonal_eq_inverseTail_displayedSource
      B hm σ τ hστ k, hsourcefun, inverseTailCoefficient_add,
    inverseTailCoefficient_add, hfull, hone]
  ring_nf

end

section

/-! ### Symmetry and deconvolution -/

/-- The coefficient carrier of `A^{-1}` is symmetric in the literal content
coordinates. -/
theorem geometricTailCoefficient_permute {d : ℕ}
    (π : Equiv.Perm (Fin d)) (n : ℕ) (k : Fin d → ℕ) :
    geometricTailCoefficient n (permuteContent π k) =
      geometricTailCoefficient n k := by
  induction n generalizing k with
  | zero =>
      simp only [geometricTailCoefficient]
      by_cases hk : ∀ j, k j = 0
      · rw [ite_eq_left ((allZero_permuteContent_iff π k).mpr hk), ite_eq_left hk]
      · have hp : ¬ ∀ j, permuteContent π k j = 0 := fun h =>
          hk ((allZero_permuteContent_iff π k).mp h)
        rw [ite_eq_right hp, ite_eq_right hk]
  | succ n ih =>
      simp only [geometricTailCoefficient_succ]
      nth_rewrite 2 [← Equiv.sum_comp π.symm]
      apply Fintype.sum_congr
      intro a

      by_cases ha : 0 < k (π.symm a)
      · have hremove :
            removeSingletonContent (permuteContent π k) a =
              permuteContent π (removeSingletonContent k (π.symm a)) := by
          have h := removeSingletonContent_permute π k (π.symm a)
          rwa [π.apply_symm_apply] at h
        have hpa : 0 < permuteContent π k a := ha
        rw [ite_eq_left hpa, ite_eq_left ha, hremove, ih]
      · have hpa : ¬ 0 < permuteContent π k a := ha
        rw [ite_eq_right hpa, ite_eq_right ha]

/-- The coefficient-level inverse `A^{-1}F` inherits symmetry from a
symmetric source. -/
theorem inverseTailCoefficient_permute {d : ℕ}
    (F : ℕ → (Fin d → ℕ) → ℕ)
    (hF : ∀ (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)),
      F n (permuteContent π k) = F n k)
    (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    inverseTailCoefficient F n (permuteContent π k) =
      inverseTailCoefficient F n k := by
  induction n generalizing k with
  | zero => exact hF 0 k π
  | succ n ih =>
      simp only [inverseTailCoefficient_succ]
      rw [hF (n + 1) k π]
      nth_rewrite 2 [← Equiv.sum_comp π.symm]
      congr 1
      apply Fintype.sum_congr
      intro a

      by_cases ha : 0 < k (π.symm a)
      · have hremove :
            removeSingletonContent (permuteContent π k) a =
              permuteContent π (removeSingletonContent k (π.symm a)) := by
          have h := removeSingletonContent_permute π k (π.symm a)
          rwa [π.apply_symm_apply] at h
        have hpa : 0 < permuteContent π k a := ha
        rw [ite_eq_left hpa, ite_eq_left ha, hremove, ih]
      · have hpa : ¬ 0 < permuteContent π k a := ha
        rw [ite_eq_right hpa, ite_eq_right ha]

/-- The literal coefficient carrier of `A^{-2}` is symmetric. -/
theorem inverseSquareGeometricTailCoefficient_permute {d : ℕ}
    (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    inverseSquareGeometricTailCoefficient n (permuteContent π k) =
      inverseSquareGeometricTailCoefficient n k :=
  inverseTailCoefficient_permute geometricTailCoefficient
    (fun n' k' π' => geometricTailCoefficient_permute π' n' k') n k π

/-- The literal coefficient carrier of `A^{-3}` is symmetric. -/
theorem inverseCubicGeometricTailCoefficient_permute {d : ℕ}
    (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    inverseCubicGeometricTailCoefficient n (permuteContent π k) =
      inverseCubicGeometricTailCoefficient n k :=
  inverseTailCoefficient_permute inverseSquareGeometricTailCoefficient
    (fun n' k' π' => inverseSquareGeometricTailCoefficient_permute n' k' π')
      n k π

/-- A finite degree/content product preserves symmetry of both literal
factor arrays. -/
theorem coefficientProduct_permute {d : ℕ}
    (F G : ℕ → (Fin d → ℕ) → ℕ)
    (hF : ∀ (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)),
      F n (permuteContent π k) = F n k)
    (hG : ∀ (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)),
      G n (permuteContent π k) = G n k)
    (n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    coefficientProduct F G n (permuteContent π k) =
      coefficientProduct F G n k := by
  rw [coefficientProduct_eq_sum_head, coefficientProduct_eq_sum_head]
  symm
  apply Fintype.sum_congr
  intro N
  apply Fintype.sum_equiv (boundedContentPermEquiv π k)
  intro x
  dsimp [boundedContentPermEquiv]
  rw [permuteBoundedContent_toContent, permuteBoundedContent_residual,
    hF N.val x.toContent π,
    hG (n - N.val) (BoundedContent.residual k x) π]

/-- The one-elementary coefficient array is symmetric. -/
theorem elementaryDegreeCoefficient_permute {d : ℕ}
    (ell n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    elementaryDegreeCoefficient ell n (permuteContent π k) =
      elementaryDegreeCoefficient ell n k := by
  unfold elementaryDegreeCoefficient
  by_cases hn : n = ell
  · rw [ite_eq_left hn, ite_eq_left hn, elementaryContentCoefficient_permute]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- The correction `A^{-3}e_m^2` in the displayed degree-two identity is
symmetric coefficientwise. -/
theorem secondMomentElementarySquare_inverseCubic_permute {d : ℕ}
    (m n : ℕ) (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) :
    coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k => coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseCubicGeometricTailCoefficient n k) n (permuteContent π k) =
      coefficientProduct
        (elementaryDegreeCoefficient (d := d) m)
        (fun n k => coefficientProduct
          (elementaryDegreeCoefficient (d := d) m)
          inverseCubicGeometricTailCoefficient n k) n k := by
  exact coefficientProduct_permute
    (elementaryDegreeCoefficient (d := d) m)
    (fun N K => coefficientProduct
      (elementaryDegreeCoefficient (d := d) m)
      inverseCubicGeometricTailCoefficient N K)
    (fun N' K' π'' => elementaryDegreeCoefficient_permute m N' K' π'')
    (fun N' K' π'' => coefficientProduct_permute
      (elementaryDegreeCoefficient (d := d) m)
      inverseCubicGeometricTailCoefficient
      (fun N'' K'' π''' => elementaryDegreeCoefficient_permute m N'' K'' π''')
      (fun N'' K'' π''' => inverseCubicGeometricTailCoefficient_permute
        N'' K'' π''') N' K' π'')
    n k π

/-- The product with `A^{-2}` has the full-length head plus a triangular
strictly-lower-degree remainder.  This is the coefficient form of multiplying
the displayed identity by `A^2`. -/
theorem coefficientProduct_inverseSquareGeometricTail_eq_full_add_lower
    {d : ℕ} (F : ℕ → (Fin d → ℕ) → ℕ) (n : ℕ) (k : Fin d → ℕ) :
    coefficientProduct F inverseSquareGeometricTailCoefficient n k =
      F n k +
      ∑ N : Fin n, ∑ h : BoundedContent k,
        F N.val h.toContent *
          inverseSquareGeometricTailCoefficient (n - N.val)
            (BoundedContent.residual k h) := by
  rw [coefficientProduct_eq_sum_head, Fin.sum_univ_castSucc,
    Fin.val_last, Nat.sub_self]
  have hlast :
      ∑ h : BoundedContent k,
          F n h.toContent *
            inverseSquareGeometricTailCoefficient 0
              (BoundedContent.residual k h) = F n k := by
    calc
      ∑ h : BoundedContent k,
          F n h.toContent *
            inverseSquareGeometricTailCoefficient 0
              (BoundedContent.residual k h) =
          ∑ h : BoundedContent k,
            F n h.toContent *
              geometricTailCoefficient 0 (BoundedContent.residual k h) := by
            apply Finset.sum_congr rfl
            intro h _
            rfl
      _ = F n k := sum_geometricTailCoefficient_zero_eq_full k
        (fun h => F n h.toContent)
  rw [hlast]
  simp only [Fin.val_castSucc]
  exact Nat.add_comm _ _

/-- Generic triangular deconvolution: if the product with `A^{-2}` is
symmetric on every quotient-surviving content through a degree bound, then
the source coefficient itself is symmetric there. -/
theorem inverseSquareProduct_symmetric_of_source_symmetric
    {d : ℕ} (F : ℕ → (Fin d → ℕ) → ℕ)
    (π : Equiv.Perm (Fin d)) (n : ℕ) (k : Fin d → ℕ)
    (hk : IsQuotientSurvivingContent k)
    (hproduct : ∀ (N : ℕ) (c : Fin d → ℕ), N ≤ n →
      IsQuotientSurvivingContent c →
      coefficientProduct F inverseSquareGeometricTailCoefficient N c =
        coefficientProduct F inverseSquareGeometricTailCoefficient N
          (permuteContent π c)) :
    F n k = F n (permuteContent π k) := by
  revert hproduct
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      intro hproduct
      rcases n with _ | n
      · have hprod := hproduct 0 k (Nat.le_refl _) hk
        rw [
          coefficientProduct_inverseSquareGeometricTail_eq_full_add_lower F 0 k,
          coefficientProduct_inverseSquareGeometricTail_eq_full_add_lower F 0
            (permuteContent π k)] at hprod
        simpa using hprod
      · have hprod := hproduct (n + 1) k (Nat.le_refl _) hk
        have hlower :
            ∑ N : Fin (n + 1), ∑ h : BoundedContent k,
                F N.val h.toContent *
                  inverseSquareGeometricTailCoefficient
                    (n + 1 - N.val) (BoundedContent.residual k h) =
            ∑ N : Fin (n + 1), ∑ h : BoundedContent (permuteContent π k),
                F N.val h.toContent *
                  inverseSquareGeometricTailCoefficient
                    (n + 1 - N.val) (BoundedContent.residual _ h) := by
          apply Finset.sum_congr rfl
          intro N _
          apply Fintype.sum_equiv (boundedContentPermEquiv π k)
          intro h
          dsimp [boundedContentPermEquiv]
          rw [permuteBoundedContent_toContent, permuteBoundedContent_residual,
            ih N.val N.isLt h.toContent
              (SC_A1.boundedContent_toContent_surviving hk h)
              (fun N' c hN' hc => hproduct N' c
                (by omega) hc),
            inverseSquareGeometricTailCoefficient_permute]
        have hleft := coefficientProduct_inverseSquareGeometricTail_eq_full_add_lower
          F (n + 1) k
        have hright := coefficientProduct_inverseSquareGeometricTail_eq_full_add_lower
          F (n + 1) (permuteContent π k)
        rw [hleft, hright] at hprod
        rw [hlower] at hprod
        omega

/-- The bounded second-moment test deconvolves the displayed identity and
gives symmetry of the actual two-mark cluster coefficient on every
quotient-surviving content. -/
theorem secondMomentTestThrough_clusterCoefficient_two_permute_of_surviving
    {m L : ℕ} {σ : Pattern m} (hm : 0 < m)
    (htest : SatisfiesSecondMomentTestThrough σ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    clusterCoefficient σ n d k 2 =
      clusterCoefficient σ n d (permuteContent π k) 2 := by
  have hproduct : ∀ (N : ℕ) (c : Fin d → ℕ), N ≤ n →
      IsQuotientSurvivingContent c →
      coefficientProduct
          (fun N K => clusterCoefficient σ N d K 2)
          inverseSquareGeometricTailCoefficient N c =
        coefficientProduct
          (fun N K => clusterCoefficient σ N d K 2)
          inverseSquareGeometricTailCoefficient N (permuteContent π c) := by
    intro N c hN hc
    have hmark := secondMomentTestThrough_markedCoefficient_two_permute_of_surviving
      htest (Nat.le_trans hN hn) c π hc
    have hone := markedCoefficient_two_eq_secondMomentDisplayedDegreeTwo
      (n := N) σ hm c
    have htwo := markedCoefficient_two_eq_secondMomentDisplayedDegreeTwo
      (n := N) σ hm (permuteContent π c)
    have hcorrection := secondMomentElementarySquare_inverseCubic_permute
      m N c π
    have hsum :
        coefficientProduct
            (fun N K => clusterCoefficient σ N d K 2)
            inverseSquareGeometricTailCoefficient N c +
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k => coefficientProduct
              (elementaryDegreeCoefficient (d := d) m)
              inverseCubicGeometricTailCoefficient n k) N c =
          coefficientProduct
            (fun N K => clusterCoefficient σ N d K 2)
            inverseSquareGeometricTailCoefficient N (permuteContent π c) +
          coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k => coefficientProduct
              (elementaryDegreeCoefficient (d := d) m)
              inverseCubicGeometricTailCoefficient n k) N
              (permuteContent π c) := by
      rw [← hone, ← htwo, hmark]
    omega
  exact inverseSquareProduct_symmetric_of_source_symmetric
    (fun N K => clusterCoefficient σ N d K 2) π n k hk hproduct

end

section

/-! ### Off-diagonal moments and deconvolution -/

/-- The literal mixed moment `∑_w occ_σ(w) occ_τ(w)` on a fixed content. -/
noncomputable def mixedSecondMomentContentCount
    {m : ℕ} (B : Finset (Pattern m))
    (σ τ : PatternMember B) (n d : ℕ) (k : Fin d → ℕ) : ℕ :=
  ∑ w ∈ wordsWithContent n d k,
    occurrenceCount σ.1 w * occurrenceCount τ.1 w

/-- Off-diagonal marks select exactly one occurrence of each of two distinct
family members, so the multivariate binomial product is the mixed moment
summand. -/
theorem offDiagonalMarkVector_choose_product
    {m n d : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (w : Word n d) :
    (∏ ρ : PatternMember B,
      Nat.choose (occurrenceCount ρ.1 w) (offDiagonalMarkVector σ τ ρ)) =
      occurrenceCount σ.1 w * occurrenceCount τ.1 w := by
  classical
  let g : PatternMember B → ℕ := fun ρ =>
    if ρ = σ ∨ ρ = τ then occurrenceCount ρ.1 w else 1
  have hchoose :
      (∏ ρ : PatternMember B,
        Nat.choose (occurrenceCount ρ.1 w) (offDiagonalMarkVector σ τ ρ)) =
        ∏ ρ : PatternMember B, g ρ := by
    apply Finset.prod_congr rfl
    intro ρ _
    unfold g
    by_cases hρσ : ρ = σ
    · simp [offDiagonalMarkVector, hρσ, Nat.choose_one_right]
    · by_cases hρτ : ρ = τ
      · simp [offDiagonalMarkVector, hρτ, Nat.choose_one_right]
      · simp [offDiagonalMarkVector, hρσ, hρτ, Nat.choose_zero_right]
  have hσ : σ ∈ (Finset.univ : Finset (PatternMember B)) := Finset.mem_univ _
  have hτerase : τ ∈ (Finset.univ.erase σ : Finset (PatternMember B)) :=
    Finset.mem_erase.mpr ⟨hστ.symm, Finset.mem_univ τ⟩
  have hgσ : g σ = occurrenceCount σ.1 w := by simp [g]
  have hgτ : g τ = occurrenceCount τ.1 w := by simp [g]
  have hrest :
      ∀ ρ ∈ (Finset.univ.erase σ).erase τ, g ρ = 1 := by
    intro ρ hρ
    have hmem := Finset.mem_erase.mp hρ
    have hmemσ := Finset.mem_erase.mp hmem.2
    simp [g, hmem.1, hmemσ.1]
  rw [hchoose]
  calc
    ∏ ρ : PatternMember B, g ρ =
        g σ * ∏ ρ ∈ Finset.univ.erase σ, g ρ :=
      (Finset.mul_prod_erase _ g hσ).symm
    _ = occurrenceCount σ.1 w *
          (g τ * ∏ ρ ∈ (Finset.univ.erase σ).erase τ, g ρ) := by
        rw [hgσ, ← Finset.mul_prod_erase _ g hτerase]
    _ = occurrenceCount σ.1 w * occurrenceCount τ.1 w *
          ∏ ρ ∈ (Finset.univ.erase σ).erase τ, g ρ := by
        rw [hgτ, Nat.mul_assoc]
    _ = occurrenceCount σ.1 w * occurrenceCount τ.1 w := by
        rw [Finset.prod_eq_one hrest, Nat.mul_one]

/-- The mixed moment on a content fiber is the off-diagonal joint marked
coefficient. -/
theorem mixedSecondMomentContentCount_eq_jointMarkedCoefficient_offDiagonal
    {m n d : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) (hστ : σ ≠ τ) (k : Fin d → ℕ) :
    mixedSecondMomentContentCount B σ τ n d k =
      jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) := by
  unfold mixedSecondMomentContentCount jointMarkedCoefficient
  apply Finset.sum_congr rfl
  intro w _
  exact (offDiagonalMarkVector_choose_product σ τ hστ w).symm

/-- Exact support relabeling of every finite joint marked coefficient. -/
theorem jointMarkedCoefficient_eq_supportStandard
    {m n d : ℕ} (B : Finset (Pattern m))
    (k : Fin d → ℕ) (r : PatternMember B → ℕ) :
    jointMarkedCoefficient B n d k r =
      jointMarkedCoefficient B n (contentSupport k).card
        (supportStandardContent k) r := by
  rw [jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose,
    jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose]
  apply Finset.sum_congr rfl
  intro c _
  rw [jointOccurrenceContentCount_eq_supportStandard]

/-- Exact bounded mixed-moment hypothesis in `cor:moments`: only the position
of the doubled letter is allowed to vary. -/
def SatisfiesMixedSecondMomentTestThrough
    {m : ℕ} (B : Finset (Pattern m))
    (σ τ : PatternMember B) (L : ℕ) : Prop :=
  ∀ (d n : ℕ), n ≤ L → 1 ≤ d → ∀ a b : Fin d,
    mixedSecondMomentContentCount B σ τ n d (singleRepeatContent a) =
      mixedSecondMomentContentCount B σ τ n d (singleRepeatContent b)

/-- The bounded mixed-moment tests make the off-diagonal joint marked
coefficient symmetric on every quotient-surviving content. -/
theorem mixedSecondMomentTestThrough_jointMarkedCoefficient_offDiagonal_permute_of_surviving
    {m L : ℕ} {B : Finset (Pattern m)}
    (σ τ : PatternMember B) (hστ : σ ≠ τ)
    (htest : SatisfiesMixedSecondMomentTestThrough B σ τ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) =
      jointMarkedCoefficient B n d (permuteContent π k)
        (offDiagonalMarkVector σ τ) := by
  unfold SatisfiesMixedSecondMomentTestThrough at htest
  rcases hk with hk | hk
  · have hcard : (contentSupport (permuteContent π k)).card =
        (contentSupport k).card :=
      contentSupport_card_permuteContent π k
    calc jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) =
        jointMarkedCoefficient B n (contentSupport k).card
          (supportStandardContent k) (offDiagonalMarkVector σ τ) :=
      jointMarkedCoefficient_eq_supportStandard B k _
      _ = jointMarkedCoefficient B n
            (contentSupport (permuteContent π k)).card
            (supportStandardContent (permuteContent π k))
            (offDiagonalMarkVector σ τ) := by
            have hstdk := supportStandardContent_eq_allOne_of_squarefree hk
            have hstdl := supportStandardContent_eq_allOne_of_squarefree
              (squarefree_permuteContent π hk)
            rw [hstdk, hstdl, hcard]
      _ = jointMarkedCoefficient B n d (permuteContent π k)
            (offDiagonalMarkVector σ τ) :=
        (jointMarkedCoefficient_eq_supportStandard B
          (permuteContent π k) _).symm
  · have hcard : (contentSupport (permuteContent π k)).card =
        (contentSupport k).card :=
      contentSupport_card_permuteContent π k
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble hk with
      ⟨a, hka⟩
    rcases supportStandardContent_eq_singleRepeat_of_oneDouble
        (oneDouble_permuteContent π hk) with ⟨b, hkb⟩
    have hpos : 1 ≤ (contentSupport k).card := by
      obtain ⟨j, hjtwo, -⟩ := hk
      apply Finset.card_pos.mpr
      exact ⟨j, mem_contentSupport_iff.mpr (by omega)⟩
    let b' : Fin (contentSupport k).card := Fin.cast hcard b
    have htestab := htest (contentSupport k).card n hn hpos a b'
    rw [mixedSecondMomentContentCount_eq_jointMarkedCoefficient_offDiagonal
        σ τ hστ,
      mixedSecondMomentContentCount_eq_jointMarkedCoefficient_offDiagonal
        σ τ hστ] at htestab
    have hcast :
        jointMarkedCoefficient B n (contentSupport k).card
          (singleRepeatContent b') (offDiagonalMarkVector σ τ) =
        jointMarkedCoefficient B n
          (contentSupport (permuteContent π k)).card
          (singleRepeatContent b) (offDiagonalMarkVector σ τ) := by
      rw [jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose,
        jointMarkedCoefficient_eq_sum_jointOccurrenceContentCount_choose]
      apply Finset.sum_congr rfl
      intro c _
      rw [jointOccurrenceContentCount_castAlphabet B hcard.symm]
      congr 2
      funext j
      simp [singleRepeatContent, b']
    calc jointMarkedCoefficient B n d k (offDiagonalMarkVector σ τ) =
        jointMarkedCoefficient B n (contentSupport k).card
          (supportStandardContent k) (offDiagonalMarkVector σ τ) :=
      jointMarkedCoefficient_eq_supportStandard B k _
      _ = jointMarkedCoefficient B n (contentSupport k).card
            (singleRepeatContent a) (offDiagonalMarkVector σ τ) := by
            rw [hka]
      _ = jointMarkedCoefficient B n (contentSupport k).card
            (singleRepeatContent b') (offDiagonalMarkVector σ τ) :=
            htestab
      _ = jointMarkedCoefficient B n
            (contentSupport (permuteContent π k)).card
            (singleRepeatContent b) (offDiagonalMarkVector σ τ) :=
            hcast
      _ = jointMarkedCoefficient B n
            (contentSupport (permuteContent π k)).card
            (supportStandardContent (permuteContent π k))
            (offDiagonalMarkVector σ τ) := by rw [hkb]
      _ = jointMarkedCoefficient B n d (permuteContent π k)
            (offDiagonalMarkVector σ τ) :=
        (jointMarkedCoefficient_eq_supportStandard B
          (permuteContent π k) _).symm

/-- The bounded mixed-moment test deconvolves the displayed off-diagonal
identity and gives symmetry of the actual mixed two-mark cluster coefficient
on every quotient-surviving content. -/
theorem mixedSecondMomentTestThrough_mixedClusterCoefficient_offDiagonal_permute_of_surviving
    {m L : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ)
    (htest : SatisfiesMixedSecondMomentTestThrough B σ τ L)
    {d n : ℕ} (hn : n ≤ L) (k : Fin d → ℕ)
    (π : Equiv.Perm (Fin d)) (hk : IsQuotientSurvivingContent k) :
    mixedClusterCoefficient B n d k (offDiagonalMarkVector σ τ) =
      mixedClusterCoefficient B n d (permuteContent π k)
        (offDiagonalMarkVector σ τ) := by
  have hproduct : ∀ (N : ℕ) (c : Fin d → ℕ), N ≤ n →
      IsQuotientSurvivingContent c →
      coefficientProduct
          (fun N K =>
            mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
          inverseSquareGeometricTailCoefficient N c =
        coefficientProduct
          (fun N K =>
            mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
          inverseSquareGeometricTailCoefficient N
            (permuteContent π c) := by
    intro N c hN hc
    have hmark :=
      mixedSecondMomentTestThrough_jointMarkedCoefficient_offDiagonal_permute_of_surviving
        σ τ hστ htest (Nat.le_trans hN hn) c π hc
    have hone :=
      jointMarkedCoefficient_offDiagonal_eq_mixedSecondDisplayedDegreeTwo
        (n := N) B hm σ τ hστ c
    have htwo :=
      jointMarkedCoefficient_offDiagonal_eq_mixedSecondDisplayedDegreeTwo
        (n := N) B hm σ τ hστ (permuteContent π c)
    have hcorrection :=
      secondMomentElementarySquare_inverseCubic_permute m N c π
    have hsum :
        coefficientProduct
            (fun N K =>
              mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
            inverseSquareGeometricTailCoefficient N c +
          2 * coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k =>
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseCubicGeometricTailCoefficient n k) N c =
          coefficientProduct
            (fun N K =>
              mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
            inverseSquareGeometricTailCoefficient N
              (permuteContent π c) +
          2 * coefficientProduct
            (elementaryDegreeCoefficient (d := d) m)
            (fun n k =>
              coefficientProduct
                (elementaryDegreeCoefficient (d := d) m)
                inverseCubicGeometricTailCoefficient n k) N
              (permuteContent π c) := by
      rw [← hone, ← htwo, hmark]
    omega
  exact inverseSquareProduct_symmetric_of_source_symmetric
    (fun N K => mixedClusterCoefficient B N d K (offDiagonalMarkVector σ τ))
    π n k hk hproduct

/-- Bounded one-double symmetry of an off-diagonal mixed-cluster coefficient
at one bounded host length. -/
theorem mixedSecondMomentTestThrough_mixedClusterCoefficient_offDiagonal_singleRepeat
    {m L : ℕ} {B : Finset (Pattern m)} (hm : 0 < m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ)
    (htest : SatisfiesMixedSecondMomentTestThrough B σ τ L)
    {N : ℕ} (hNL : N ≤ L) (a b : Fin (N - 1)) :
    mixedClusterCoefficient B N (N - 1) (singleRepeatContent a)
        (offDiagonalMarkVector σ τ) =
      mixedClusterCoefficient B N (N - 1) (singleRepeatContent b)
        (offDiagonalMarkVector σ τ) := by
  have hk : IsQuotientSurvivingContent (singleRepeatContent a) :=
    singleRepeatContent_quotientSurviving a
  have h :=
    mixedSecondMomentTestThrough_mixedClusterCoefficient_offDiagonal_permute_of_surviving
      hm σ τ hστ htest hNL (singleRepeatContent a) (Equiv.swap a b) hk
  rw [permuteContent_swap_singleRepeatContent a b] at h
  exact h

end

section

/-! ### From second moments to the two-window test -/

/-- The second-moment test is invariant under the manuscript's literal
value complement. -/
theorem satisfiesSecondMomentTestThrough_complement
    {m L : ℕ} {σ : Pattern m}
    (htest : SatisfiesSecondMomentTestThrough σ L) :
    SatisfiesSecondMomentTestThrough (complementPattern σ) L := by
  intro d n hn hd a b
  simp only [secondMomentContentCount_eq_markedCoefficient]
  have htrans (x : Fin d) :
      markedCoefficient (n := n) (complementPattern σ)
          (singleRepeatContent x) 2 =
        markedCoefficient (n := n) σ (singleRepeatContent x.rev) 2 := by
    rw [markedCoefficient_eq_sum_occurrenceContentCount_choose,
      markedCoefficient_eq_sum_occurrenceContentCount_choose]
    apply Finset.sum_congr rfl
    intro s _
    rw [occurrenceContentCount_complement]
    simp only [singleRepeatContent_rev]
  have htestab :=
    satisfiesSecondMomentTestThrough_markedCoefficient_two htest hn hd
      a.rev b.rev
  exact (htrans a).trans (htestab.trans (htrans b).symm)

/-- The bounded second-moment test forces the literal endpoint overlap of
length `2*m-1` to be a chain. -/
theorem twoWindowStarts_windowPosetIsChain_of_secondMomentTestThrough
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1)) :
    WindowPosetIsChain (n := twoWindowLength m)
      σ (twoWindowStarts m) := by
  by_contra hnot
  rcases clusterCoefficient_pos_singleRepeat_of_twoWindow_not_chain
      σ hm hnot with ⟨c, hcpos⟩
  let z : Fin (twoWindowLength m - 1) :=
    twoWindowFixedRankForbiddenLetter σ hm
  let π : Equiv.Perm (Fin (twoWindowLength m - 1)) :=
    Equiv.swap c z
  have hsymm :=
    secondMomentTestThrough_clusterCoefficient_two_permute_of_surviving
      (hm := by omega) htest (n := twoWindowLength m)
      (by simp [twoWindowLength]) (singleRepeatContent c) π
      (singleRepeatContent_quotientSurviving c)
  have hperm : permuteContent π (singleRepeatContent c) =
      singleRepeatContent z :=
    permuteContent_swap_singleRepeatContent c z
  rw [hperm] at hsymm
  have hzero :=
    clusterCoefficient_twoWindow_fixedRankForbidden_eq_zero σ hm
  rw [hzero] at hsymm
  omega

/-- The bounded second-moment tests through `2*m-1` force the two extreme
pattern endpoints. -/
theorem extreme_endpoints_of_secondMomentTestThrough
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1)) :
    ({σ (patternFirst hm), σ (patternLast hm)} : Finset (Fin m)) =
      {patternFirst hm, patternLast hm} := by
  have hchain :=
    twoWindowStarts_windowPosetIsChain_of_secondMomentTestThrough σ hm htest
  rcases twoWindow_chain_endpoint_min σ hm hchain with
      hfirstMin | hlastMin
  · rcases twoWindow_chain_endpoint_max σ hm hchain with
        hfirstMax | hlastMax
    · have hcontra : patternFirst hm = patternLast hm :=
        hfirstMin.symm.trans hfirstMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega
    · simp [hfirstMin, hlastMax]
  · rcases twoWindow_chain_endpoint_max σ hm hchain with
        hfirstMax | hlastMax
    · simp [hfirstMax, hlastMin, Finset.pair_comm]
    · have hcontra : patternFirst hm = patternLast hm :=
        hlastMin.symm.trans hlastMax
      have hval := congrArg Fin.val hcontra
      simp [patternFirst, patternLast] at hval
      omega

theorem endpoint_orientation_of_secondMomentTestThrough
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1)) :
    (σ (patternFirst hm) = patternFirst hm ∧
        σ (patternLast hm) = patternLast hm) ∨
      (σ (patternFirst hm) = patternLast hm ∧
        σ (patternLast hm) = patternFirst hm) := by
  have hend := extreme_endpoints_of_secondMomentTestThrough σ hm htest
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

/-- On an endpoint-oriented pattern, the second-moment test forces every
consistent two-start cluster of length at most `2*m-1` to be a chain. -/
theorem twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough_oriented
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (htwo : S.card = 2)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  have hN : N ≤ 2 * m - 1 :=
    clusterStarts_card_two_le_twoWindowLength hstarts htwo
  by_contra hnot
  have hmin : WindowPosetHasUniqueMinimum (n := N) σ S :=
    cluster_firstPosition_uniqueMinimum σ hm hfirst hstarts
  rcases clusterCoefficient_pos_of_nonchain_startSet σ hstarts htwo
      hirr hmin hnot with ⟨c, _hc0, hcpos⟩
  let zero : Fin (N - 1) := ⟨0, by omega⟩
  let π : Equiv.Perm (Fin (N - 1)) := Equiv.swap c zero
  have hsymm :=
    secondMomentTestThrough_clusterCoefficient_two_permute_of_surviving
      (hm := by omega) htest (n := N) (by omega)
      (singleRepeatContent c) π (singleRepeatContent_quotientSurviving c)
  have hperm : permuteContent π (singleRepeatContent c) =
      singleRepeatContent zero :=
    permuteContent_swap_singleRepeatContent c zero
  rw [hperm] at hsymm
  have hzero :=
    clusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
      (N := N) (r := 2) σ hm (by omega) hfirst
  change clusterCoefficient σ N (N - 1)
      (singleRepeatContent zero) 2 = 0 at hzero
  rw [hzero] at hsymm
  omega

theorem twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough
    {m N : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1))
    {S : Finset ℕ} (hstarts : ClusterStarts m N S)
    (htwo : S.card = 2)
    (hirr : ∀ p : Fin N, ¬ WindowPosetLess σ S p p) :
    WindowPosetIsChain (n := N) σ S := by
  rcases endpoint_orientation_of_secondMomentTestThrough σ hm htest with
      horiented | hreversed
  · exact twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough_oriented
      σ hm htest horiented.1 hstarts htwo hirr
  · have htestComplement :
      SatisfiesSecondMomentTestThrough (complementPattern σ) (2 * m - 1) :=
      satisfiesSecondMomentTestThrough_complement htest
    have hfirstComplement :
        complementPattern σ (patternFirst hm) = patternFirst hm :=
      complementPattern_first_eq_first_of_reversed_endpoints
        σ hm hreversed.1
    have hirrComplement : ∀ p : Fin N,
        ¬ WindowPosetLess (complementPattern σ) S p p := by
      intro p hp
      exact hirr p
        ((windowPosetLess_complement_iff σ S p p).mp hp)
    have hchainComplement :=
      twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough_oriented
        (complementPattern σ) hm htestComplement hfirstComplement
        hstarts htwo hirrComplement
    exact (windowPosetIsChain_complement_iff σ S).mp hchainComplement

/-- Internal oriented producer for the single-pattern half of
`cor:moments`. -/
theorem singleton_sharedGapTestFamily_of_secondMomentTestThrough_oriented
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1))
    (hfirst : σ (patternFirst hm) = patternFirst hm)
    (hlast : σ (patternLast hm) = patternLast hm) :
    SatisfiesMixedSharedGapTestFamily ({σ} : Finset (Pattern m)) := by
  classical
  have hBfirst : ∀ τ : PatternMember ({σ} : Finset (Pattern m)),
      τ.1 (patternFirst hm) = patternFirst hm := by
    intro τ
    have hpattern : (τ.1 : Pattern m) = σ :=
      Finset.mem_singleton.mp τ.2
    have hvalue : τ.1 (patternFirst hm) =
        σ (patternFirst hm) :=
      congrArg (fun τ : Pattern m => τ (patternFirst hm)) hpattern
    rw [hvalue]
    exact hfirst
  have hBlast : ∀ τ : PatternMember ({σ} : Finset (Pattern m)),
      τ.1 (patternLast hm) = patternLast hm := by
    intro τ
    have hpattern : (τ.1 : Pattern m) = σ :=
      Finset.mem_singleton.mp τ.2
    have hvalue : τ.1 (patternLast hm) =
        σ (patternLast hm) :=
      congrArg (fun τ : Pattern m => τ (patternLast hm)) hpattern
    rw [hvalue]
    exact hlast
  intro A C d hA hC hdpos hdproper hoverlap hcompat
  have hoverlapEnd : C.2 < A.2 + m := by omega
  set P : Finset (MixedMark ({σ} : Finset (Pattern m))) :=
    {A, C} with hP
  have hPstarts : mixedSelectedStarts P = {0, d} := by
    rw [hP]
    simp [mixedSelectedStarts, hA, hC]
  have hstarts : ClusterStarts m (m + d) ({0, d} : Finset ℕ) :=
    clusterStarts_twoWindowZeroShift hdpos hdproper
  have hcard : ({0, d} : Finset ℕ).card = 2 := by
    exact Finset.card_pair_eq_two_iff.mpr (by omega)
  have hirrMixed : ∀ p : Fin (m + d), ¬ MixedWindowPosetLess P p p :=
    mixedTwoWindowSharedCompatible_irrefl
      A C hoverlap hoverlapEnd hcompat
  have hirrWindow : ∀ p : Fin (m + d),
      ¬ WindowPosetLess σ ({0, d} : Finset ℕ) p p := by
    intro p hp
    have hpMixed : MixedWindowPosetLess P p p := by
      rw [← hPstarts] at hp
      exact (singleton_mixedWindowPosetLess_iff σ P p p).mpr hp
    exact hirrMixed p hpMixed
  have hchainWindow :=
    twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough_oriented
      σ hm htest hfirst hstarts hcard hirrWindow
  have hlocalized : MixedTwoWindowLocalizedChain (N := m + d) A C := by
    intro p q hp hq hpq
    have hchainP : MixedWindowPosetIsChain (n := m + d) P := by
      intro r s hrs
      rcases hchainWindow r s hrs with h | h
      · refine Or.inl ?_
        have hwindow : WindowPosetLess σ (mixedSelectedStarts P) r s := by
          rw [hPstarts]
          exact h
        exact (singleton_mixedWindowPosetLess_iff σ P r s).mpr hwindow
      · refine Or.inr ?_
        have hwindow : WindowPosetLess σ (mixedSelectedStarts P) s r := by
          rw [hPstarts]
          exact h
        exact (singleton_mixedWindowPosetLess_iff σ P s r).mpr hwindow
    exact hchainP p q hpq
  exact (mixed_gapTest_twoWindow_localized_compatible_iff
    A C hm hoverlap hoverlapEnd (by omega) (by omega)
    hBfirst hBlast hcompat).mp hlocalized

/-- Single-pattern endpoint of manuscript `cor:moments`. -/
theorem isChainPattern_of_secondMomentTestThrough
    {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (htest : SatisfiesSecondMomentTestThrough σ (2 * m - 1)) :
    IsChainPattern σ := by
  rcases endpoint_orientation_of_secondMomentTestThrough σ hm htest with
    horiented | hreversed
  · have hgap :=
      singleton_sharedGapTestFamily_of_secondMomentTestThrough_oriented
        σ hm htest horiented.1 horiented.2
    have hmixed : IsMixedChainFamily ({σ} : Finset (Pattern m)) :=
      (mixed_chainFamily_iff_sharedGapTestFamily hm
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternFirst hm) =
              σ (patternFirst hm) :=
            congrArg (fun τ : Pattern m => τ (patternFirst hm)) hpattern
          rw [hvalue]
          exact horiented.1)
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternLast hm) =
              σ (patternLast hm) :=
            congrArg (fun τ : Pattern m => τ (patternLast hm)) hpattern
          rw [hvalue]
          exact horiented.2)).mpr hgap
    intro N S hstarts hirr
    exact (singleton_mixedChainFamily_iff σ).mp hmixed hstarts hirr
  · have htestComplement :
      SatisfiesSecondMomentTestThrough
        (complementPattern σ) (2 * m - 1) :=
      satisfiesSecondMomentTestThrough_complement htest
    have hfirstComplement :
        complementPattern σ (patternFirst hm) = patternFirst hm :=
      complementPattern_first_eq_first_of_reversed_endpoints
        σ hm hreversed.1
    have hlastComplement :
        complementPattern σ (patternLast hm) = patternLast hm := by
      rw [complementPattern_apply, hreversed.2]
      apply Fin.ext
      simp [patternFirst, patternLast]
    have hgapComp :=
      singleton_sharedGapTestFamily_of_secondMomentTestThrough_oriented
        (complementPattern σ) hm htestComplement
        hfirstComplement hlastComplement
    have hmixedComp : IsMixedChainFamily
        ({complementPattern σ} : Finset (Pattern m)) :=
      (mixed_chainFamily_iff_sharedGapTestFamily hm
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = complementPattern σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternFirst hm) =
              complementPattern σ (patternFirst hm) :=
            congrArg
              (fun τ : Pattern m => τ (patternFirst hm)) hpattern
          rw [hvalue]
          exact hfirstComplement)
        (fun τ => by
          have hpattern : (τ.1 : Pattern m) = complementPattern σ :=
            Finset.mem_singleton.mp τ.2
          have hvalue : τ.1 (patternLast hm) =
              complementPattern σ (patternLast hm) :=
            congrArg
              (fun τ : Pattern m => τ (patternLast hm)) hpattern
          rw [hvalue]
          exact hlastComplement)).mpr hgapComp
    intro N S hstarts hirr
    have hirrComp : ∀ p : Fin N,
        ¬ WindowPosetLess (complementPattern σ) S p p := by
      intro p hp
      exact hirr p
        ((windowPosetLess_complement_iff σ S p p).mp hp)
    have hchainComp : WindowPosetIsChain
        (n := N) (complementPattern σ) S :=
      (singleton_mixedChainFamily_iff (complementPattern σ)).mp
        hmixedComp hstarts hirrComp
    exact (windowPosetIsChain_complement_iff σ S).mp hchainComp

/-- Exact mixed-moment hypothesis of `cor:moments` for a finite family:
each pattern's second factorial moment, and each distinct pair's mixed
moment, on one-double contents through the paper length bound. -/
def SatisfiesFamilySecondMomentTestsThrough
    {m : ℕ} (B : Finset (Pattern m)) (L : ℕ) : Prop :=
  (∀ σ : PatternMember B, SatisfiesSecondMomentTestThrough σ.1 L) ∧
    (∀ σ τ : PatternMember B, σ ≠ τ →
      SatisfiesMixedSecondMomentTestThrough B σ τ L)

theorem mixedMarkCounts_pair_of_ne
    {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (hAC : A ≠ C) :
    mixedMarkCounts ({A, C} : Finset (MixedMark B)) =
      fun ρ =>
        (if ρ = A.1 then 1 else 0) + (if ρ = C.1 then 1 else 0) := by
  classical
  funext ρ
  unfold mixedMarkCounts
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases hA : A.1 = ρ
  · rw [ite_eq_left hA]
    by_cases hC : C.1 = ρ
    · rw [ite_eq_left hC, Finset.card_insert_of_notMem (by simpa using hAC)]
      simp [Finset.card_singleton]
      rw [ite_eq_left hA.symm, ite_eq_left hC.symm]
    · rw [ite_eq_right hC]
      simp
      rw [ite_eq_left hA.symm, ite_eq_right (mt Eq.symm hC)]
  · rw [ite_eq_right hA]
    by_cases hC : C.1 = ρ
    · rw [ite_eq_left hC]
      simp [Finset.card_singleton]
      rw [ite_eq_right (mt Eq.symm hA), ite_eq_left hC.symm]
    · rw [ite_eq_right hC]
      simp [Finset.card_empty]
      rw [ite_eq_right (mt Eq.symm hA), ite_eq_right (mt Eq.symm hC)]

theorem mixedMarkCounts_pair_offDiagonal
    {m : ℕ} {B : Finset (Pattern m)}
    (A C : MixedMark B) (hpattern : A.1 ≠ C.1) :
    mixedMarkCounts ({A, C} : Finset (MixedMark B)) =
      offDiagonalMarkVector A.1 C.1 := by
  have hAC : A ≠ C := fun h => hpattern (congrArg Prod.fst h)
  funext ρ
  rw [mixedMarkCounts_pair_of_ne A C hAC]
  unfold offDiagonalMarkVector
  by_cases hA : ρ = A.1
  · subst hA
    simp [hpattern]
  · by_cases hC : ρ = C.1
    · subst hC
      simp [hpattern, eq_comm]
    · simp [hA, hC]

/-- Distinct-pattern two-window clusters are forced to be chains by the
mixed second-moment test. -/
theorem mixed_windowPosetIsChain_of_mixedSecondMomentTestThrough
    {m N : ℕ} {B : Finset (Pattern m)} {L : ℕ}
    (hm : 2 ≤ m)
    (σ τ : PatternMember B) (hστ : σ ≠ τ)
    (htest : SatisfiesMixedSecondMomentTestThrough B σ τ L)
    (hfirst : ∀ ρ : PatternMember B,
      ρ.1 (patternFirst hm) = patternFirst hm)
    (hNL : N ≤ L) {M : Finset (MixedMark B)}
    (hM : M ∈ mixedClusterMarkSets B N (offDiagonalMarkVector σ τ)) :
    MixedWindowPosetIsChain (n := N) M := by
  rcases Nat.lt_or_ge N 2 with hNlt | hN
  · intro p q hpq
    exact absurd (fun h => hpq (Fin.ext h)) (by
      have hp := p.isLt
      have hq := q.isLt
      omega)
  · by_contra hnot
    rcases mixedClusterCoefficient_pos_of_nonchain_markSet
        B hm hfirst (offDiagonalMarkVector σ τ) hM hnot with
      ⟨c, _hc0, hcpos⟩
    let zero : Fin (N - 1) := ⟨0, by omega⟩
    have hsymm :=
      mixedSecondMomentTestThrough_mixedClusterCoefficient_offDiagonal_singleRepeat
        (by omega) σ τ hστ htest hNL c zero
    have hzero :=
      mixedClusterCoefficient_singleRepeat_zero_eq_zero_of_oriented_clusters
        (N := N) B hm hN hfirst (offDiagonalMarkVector σ τ)
    change mixedClusterCoefficient B N (N - 1)
        (singleRepeatContent zero) (offDiagonalMarkVector σ τ) = 0 at hzero
    rw [hzero] at hsymm
    omega

/-- With the family first-value orientation, each pattern's second-moment
test forces the common last-value orientation. -/
theorem patternLast_of_familySecondMomentTestsThrough
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesFamilySecondMomentTestsThrough B (2 * m - 1))
    (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (τ : PatternMember B) :
    τ.1 (patternLast hm) = patternLast hm := by
  have hchain :=
    twoWindowStarts_windowPosetIsChain_of_secondMomentTestThrough
      τ.1 hm (htest.1 τ)
  rcases twoWindow_chain_endpoint_max τ.1 hm hchain with hfirstLast | hlast
  · have hne : patternFirst hm ≠ patternLast hm := by
      intro h
      have hval := congrArg Fin.val h
      simp [patternFirst, patternLast] at hval
      omega
    exact absurd ((hfirst τ).symm.trans hfirstLast) hne
  · exact hlast

/-- Family structural test from the mixed and diagonal second-moment
hypotheses of `cor:moments`. -/
theorem sharedGapTestFamily_of_familySecondMomentTestsThrough
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesFamilySecondMomentTestsThrough B (2 * m - 1))
    (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm)
    (hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm) :
    SatisfiesMixedSharedGapTestFamily B := by
  classical
  intro A C d hA hC hdpos hdproper hoverlap hcompat
  have hoverlapEnd : C.2 < A.2 + m := by omega
  set P : Finset (MixedMark B) := {A, C} with hP
  have hPstarts : mixedSelectedStarts P = {0, d} := by
    rw [hP, mixedSelectedStarts]
    simp [hA, hC]
  have hPcluster : ClusterStarts m (m + d) (mixedSelectedStarts P) := by
    rw [hPstarts]
    exact clusterStarts_twoWindowZeroShift hdpos hdproper
  have hPirr : ∀ p : Fin (m + d), ¬ MixedWindowPosetLess P p p :=
    mixedTwoWindowSharedCompatible_irrefl
      A C hoverlap hoverlapEnd hcompat
  have hlocalized : MixedTwoWindowLocalizedChain (N := m + d) A C := by
    intro p q hp hq hpq
    by_cases hpat : A.1 = C.1
    · have hPsingle : ∀ z ∈ P, z.1 = A.1 := by
        intro z hz
        simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rfl
        · exact hpat.symm
      have hcard : ({0, d} : Finset ℕ).card = 2 :=
        Finset.card_pair_eq_two_iff.mpr (by omega)
      have hirrWindow : ∀ r : Fin (m + d),
          ¬ WindowPosetLess A.1.1 ({0, d} : Finset ℕ) r r := by
        intro r hr
        have hrM : MixedWindowPosetLess P r r :=
          (singletonMember_mixedWindowPosetLess_iff A.1 P hPsingle r r).mpr
            (by
              rw [hPstarts]
              exact hr)
        exact hPirr r hrM
      have hchainWindow :=
        twoWindowOverlap_windowPosetIsChain_of_secondMomentTestThrough_oriented
          A.1.1 hm (htest.1 A.1) (hfirst A.1)
          (by
            rw [← hPstarts]
            exact hPcluster) hcard hirrWindow
      have hPchain : MixedWindowPosetIsChain (n := m + d) P := by
        intro r s hrs
        rcases hchainWindow r s hrs with h | h
        · refine Or.inl ?_
          exact (singletonMember_mixedWindowPosetLess_iff A.1 P hPsingle r s).mpr
            (by
              rw [hPstarts]
              exact h)
        · refine Or.inr ?_
          exact (singletonMember_mixedWindowPosetLess_iff A.1 P hPsingle s r).mpr
            (by
              rw [hPstarts]
              exact h)
      exact hPchain p q hpq
    · have hcounts := mixedMarkCounts_pair_offDiagonal A C hpat
      have hPmem : P ∈ mixedClusterMarkSets B (m + d)
          (offDiagonalMarkVector A.1 C.1) := by
        refine (mem_mixedClusterMarkSets_iff B (m + d)
          (offDiagonalMarkVector A.1 C.1) P).mpr
          ⟨?_, hPcluster, hcounts, hPirr⟩
        intro z hz
        rw [mem_mixedAvailableMarks_iff, mem_availableStarts_iff]
        simp only [hP, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · omega
        · omega
      have hN : m + d ≤ 2 * m - 1 := by
        have htwo : (mixedSelectedStarts P).card = 2 := by
          rw [hPstarts]
          exact Finset.card_pair_eq_two_iff.mpr (by omega)
        exact clusterStarts_card_two_le_twoWindowLength hPcluster htwo
      have hPchain :=
        mixed_windowPosetIsChain_of_mixedSecondMomentTestThrough
          hm A.1 C.1 hpat (htest.2 A.1 C.1 hpat) hfirst hN hPmem
      exact hPchain p q hpq
  exact (mixed_gapTest_twoWindow_localized_compatible_iff
    A C hm hoverlap hoverlapEnd (by omega) (by omega)
    hfirst hlast hcompat).mp hlocalized

/-- Family endpoint of manuscript `cor:moments`: bounded second moments of
each pattern, together with mixed moments of each distinct pair, imply
literal joint stability. -/
theorem isJointlyStable_of_familySecondMomentTestsThrough
    {m : ℕ} {B : Finset (Pattern m)}
    (htest : SatisfiesFamilySecondMomentTestsThrough B (2 * m - 1))
    (hm : 2 ≤ m)
    (hfirst : ∀ τ : PatternMember B,
      τ.1 (patternFirst hm) = patternFirst hm) :
    IsJointlyStable B := by
  have hlast : ∀ τ : PatternMember B,
      τ.1 (patternLast hm) = patternLast hm :=
    patternLast_of_familySecondMomentTestsThrough htest hm hfirst
  have hgap : SatisfiesMixedSharedGapTestFamily B :=
    sharedGapTestFamily_of_familySecondMomentTestsThrough
      htest hm hfirst hlast
  have hchain : IsMixedChainFamily B :=
    (mixed_chainFamily_iff_sharedGapTestFamily hm hfirst hlast).mpr hgap
  exact hchain.isJointlyStable (by omega)

end

section

/-! ## Proposition 6.4, swapping the last two values -/

def sharpBoundLeftIndex (m : ℕ) (hm : 2 ≤ m) : Fin m :=
  ⟨m - 2, by omega⟩

def sharpBoundRightIndex (m : ℕ) (hm : 2 ≤ m) : Fin m :=
  ⟨m - 1, by omega⟩

/-- Literal zero-based form of the manuscript pattern `ρ_m`. -/
def sharpBoundPattern (m : ℕ) (hm : 2 ≤ m) : Pattern m :=
  Equiv.swap (sharpBoundLeftIndex m hm) (sharpBoundRightIndex m hm)

@[simp] theorem sharpBoundPattern_apply_left
    (m : ℕ) (hm : 2 ≤ m) :
    sharpBoundPattern m hm (sharpBoundLeftIndex m hm) =
      sharpBoundRightIndex m hm :=
  Equiv.swap_apply_left _ _

@[simp] theorem sharpBoundPattern_apply_right
    (m : ℕ) (hm : 2 ≤ m) :
    sharpBoundPattern m hm (sharpBoundRightIndex m hm) =
      sharpBoundLeftIndex m hm :=
  Equiv.swap_apply_right _ _

theorem sharpBoundPattern_apply_of_ne
    (m : ℕ) (hm : 2 ≤ m) (p : Fin m)
    (hleft : p ≠ sharpBoundLeftIndex m hm)
    (hright : p ≠ sharpBoundRightIndex m hm) :
    sharpBoundPattern m hm p = p :=
  Equiv.swap_apply_of_ne_of_ne hleft hright

theorem sharpBoundPattern_val
    (m : ℕ) (hm : 2 ≤ m) (p : Fin m) :
    (sharpBoundPattern m hm p).val =
      if p.val = m - 2 then m - 1
      else if p.val = m - 1 then m - 2
      else p.val := by
  by_cases hleft : p.val = m - 2
  · have hp : p = sharpBoundLeftIndex m hm := Fin.ext hleft
    rw [ite_eq_left hleft, hp, sharpBoundPattern_apply_left]
    rfl
  · by_cases hright : p.val = m - 1
    · have hp : p = sharpBoundRightIndex m hm := Fin.ext hright
      rw [ite_eq_right hleft, ite_eq_left hright, hp, sharpBoundPattern_apply_right]
      rfl
    · have hpLeft : p ≠ sharpBoundLeftIndex m hm := by
        intro hp
        exact hleft (congrArg Fin.val hp)
      have hpRight : p ≠ sharpBoundRightIndex m hm := by
        intro hp
        exact hright (congrArg Fin.val hp)
      unfold sharpBoundPattern
      rw [Equiv.swap_apply_of_ne_of_ne hpLeft hpRight]
      simp [hleft, hright]

/-- The unique descent is the last two letters `m(m-1)`. -/
theorem sharpBoundPattern_last_descent
    (m : ℕ) (hm : 2 ≤ m) :
    sharpBoundPattern m hm (sharpBoundRightIndex m hm) <
      sharpBoundPattern m hm (sharpBoundLeftIndex m hm) := by
  change (sharpBoundPattern m hm (sharpBoundRightIndex m hm)).val <
    (sharpBoundPattern m hm (sharpBoundLeftIndex m hm)).val
  rw [sharpBoundPattern_apply_right, sharpBoundPattern_apply_left]
  simp [sharpBoundLeftIndex, sharpBoundRightIndex]
  omega

/-- On every proper prefix the pattern is strictly increasing in physical
order. -/
theorem sharpBoundPattern_prefix_lt_iff
    (m : ℕ) (hm : 2 ≤ m) {a b : Fin m}
    (ha : a.val < m - 1) (hb : b.val < m - 1) :
    sharpBoundPattern m hm a < sharpBoundPattern m hm b ↔ a.val < b.val := by
  have haval := sharpBoundPattern_val m hm a
  have hbval := sharpBoundPattern_val m hm b
  have haLast : ¬ a.val = m - 1 := by omega
  have hbLast : ¬ b.val = m - 1 := by omega
  constructor
  · intro hlt
    have hval : (sharpBoundPattern m hm a).val <
        (sharpBoundPattern m hm b).val := hlt
    rw [haval, hbval] at hval
    split_ifs at hval <;> omega
  · intro hlt
    change (sharpBoundPattern m hm a).val < (sharpBoundPattern m hm b).val
    rw [haval, hbval]
    split_ifs <;> omega

/-- Overlap length one, equivalently shift `m-1`, always agrees. -/
theorem sharpBoundPattern_lastShift_compatible
    (m : ℕ) (hm : 2 ≤ m) :
    IsCompatibleOverlapShift (sharpBoundPattern m hm) (m - 1) := by
  refine ⟨by omega, ?_⟩
  refine ⟨by omega, ?_⟩
  intro a b
  have ha0 : a.val = 0 := by omega
  have hb0 : b.val = 0 := by omega
  have hab : a = b := Fin.ext (ha0.trans hb0.symm)
  subst b
  simp

/-- Every smaller positive shift exposes the last-two descent in the suffix
while the corresponding prefix pair remains increasing. -/
theorem sharpBoundPattern_not_compatible_of_lt_last
    {m shift : ℕ} (hm : 2 ≤ m) (hpos : 0 < shift)
    (hlt : shift < m - 1) :
    ¬ IsCompatibleOverlapShift (sharpBoundPattern m hm) shift := by
  intro hcompatible
  have hagree := hcompatible.2.2
  let a : Fin (m - shift) := ⟨m - 2 - shift, by omega⟩
  let b : Fin (m - shift) := ⟨m - 1 - shift, by omega⟩
  have hab := hagree a b
  have hOldA :
      (sharpBoundPattern m hm ⟨shift + a.val, by omega⟩).val = m - 1 := by
    rw [sharpBoundPattern_val]
    dsimp [a]
    split_ifs <;> omega
  have hOldB :
      (sharpBoundPattern m hm ⟨shift + b.val, by omega⟩).val = m - 2 := by
    rw [sharpBoundPattern_val]
    dsimp [b]
    split_ifs <;> omega
  have hNew :
      sharpBoundPattern m hm ⟨a.val, by omega⟩ <
        sharpBoundPattern m hm ⟨b.val, by omega⟩ := by
    have ha : (⟨a.val, by omega⟩ : Fin m).val < m - 1 := by
      dsimp [a]; omega
    have hb : (⟨b.val, by omega⟩ : Fin m).val < m - 1 := by
      dsimp [b]; omega
    exact (sharpBoundPattern_prefix_lt_iff m hm ha hb).mpr (by
      dsimp [a, b]; omega)
  have hOldNot :
      ¬ sharpBoundPattern m hm ⟨shift + a.val, by omega⟩ <
          sharpBoundPattern m hm ⟨shift + b.val, by omega⟩ := by
    intro hltOld
    have hval :
        (sharpBoundPattern m hm ⟨shift + a.val, by omega⟩).val <
          (sharpBoundPattern m hm ⟨shift + b.val, by omega⟩).val := hltOld
    omega
  exact hOldNot (hab.mpr hNew)

/-- Two occurrences can overlap only in one position. -/
theorem sharpBoundPattern_compatible_iff
    {m shift : ℕ} (hm : 2 ≤ m) (hpos : 0 < shift) (hshift : shift < m) :
    IsCompatibleOverlapShift (sharpBoundPattern m hm) shift ↔
      shift = m - 1 := by
  constructor
  · intro hcompatible
    rcases lt_trichotomy shift (m - 1) with hlt | heq | hgt
    · exact (sharpBoundPattern_not_compatible_of_lt_last hm hpos hlt
        hcompatible).elim
    · exact heq
    · have : ¬ shift < m := by omega
      exact (this hshift).elim
  · intro hshiftEq
    rw [hshiftEq]
    exact sharpBoundPattern_lastShift_compatible m hm

end

section

/-! ### Occurrence bounds for the sharpness example -/

theorem occurrenceAt_overlap_suffix_prefix_agrees
    {m n d i j : ℕ} {σ : Pattern m} {w : Word n d}
    (hi : OccurrenceAt σ w i) (hj : OccurrenceAt σ w j)
    (hij : i < j) (hoverlap : j < i + m) :
    SuffixPrefixOrderAgrees σ (j - i) := by
  have hshift : j - i < m := by omega
  have hpos : 0 < j - i := by omega
  refine ⟨hshift, ?_⟩
  intro a b
  rcases hi with ⟨hiBound, hicmp⟩
  rcases hj with ⟨hjBound, hjcmp⟩
  have hji : i + (j - i) = j := by omega
  have hOld := hicmp ⟨j - i + a.val, by omega⟩ ⟨j - i + b.val, by omega⟩
  have hNew := hjcmp ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hposA : i + (j - i + a.val) = j + a.val := by omega
  have hposB : i + (j - i + b.val) = j + b.val := by omega
  calc
    σ ⟨j - i + a.val, by omega⟩ < σ ⟨j - i + b.val, by omega⟩ ↔
        w ⟨i + (j - i + a.val), by omega⟩ <
          w ⟨i + (j - i + b.val), by omega⟩ := hOld.symm
    _ ↔ w ⟨j + a.val, by omega⟩ < w ⟨j + b.val, by omega⟩ := by
      simp [hposA, hposB]
    _ ↔ σ ⟨a.val, by omega⟩ < σ ⟨b.val, by omega⟩ := hNew

theorem occurrenceAt_overlap_compatible
    {m n d i j : ℕ} {σ : Pattern m} {w : Word n d}
    (hi : OccurrenceAt σ w i) (hj : OccurrenceAt σ w j)
    (hij : i < j) (hoverlap : j < i + m) :
    IsCompatibleOverlapShift σ (j - i) := by
  refine ⟨by omega, occurrenceAt_overlap_suffix_prefix_agrees hi hj hij hoverlap⟩

theorem sharpBoundPattern_occurrence_gap
    {m n d i j : ℕ} (hm : 2 ≤ m) {w : Word n d}
    (hi : OccurrenceAt (sharpBoundPattern m hm) w i)
    (hj : OccurrenceAt (sharpBoundPattern m hm) w j)
    (hij : i < j) :
    m - 1 ≤ j - i := by
  rcases lt_or_ge j (i + m) with hoverlap | hdisj
  · have hcompat :=
      occurrenceAt_overlap_compatible hi hj hij hoverlap
    have hshift : j - i < m := by omega
    have hpos : 0 < j - i := by omega
    have heq : j - i = m - 1 :=
      (sharpBoundPattern_compatible_iff hm hpos hshift).mp hcompat
    omega
  · omega

/-- On a word of length
 < 2m-1 there is at most one occurrence. -/
theorem sharpBoundPattern_occurrenceCount_le_one_of_lt
    {m n d : ℕ} (hm : 2 ≤ m) (hn : n < 2 * m - 1)
    (w : Word n d) :
    occurrenceCount (sharpBoundPattern m hm) w ≤ 1 := by
  classical
  by_contra hmany
  have hcard : 2 ≤ (occurrenceStarts (sharpBoundPattern m hm) w).card := by
    unfold occurrenceCount at hmany
    omega
  rcases Finset.one_lt_card_iff.mp hcard with ⟨i, j, hi, hj, hij⟩
  have hiOcc : OccurrenceAt (sharpBoundPattern m hm) w i :=
    (mem_occurrenceStarts_iff _ w).mp hi
  have hjOcc : OccurrenceAt (sharpBoundPattern m hm) w j :=
    (mem_occurrenceStarts_iff _ w).mp hj
  have hijNe : i ≠ j := hij
  rcases lt_trichotomy i j with hijlt | hiej | hji
  · have hgap := sharpBoundPattern_occurrence_gap hm hiOcc hjOcc hijlt
    have hiBound := hiOcc.choose
    have hjBound := hjOcc.choose
    have : 2 * m - 1 ≤ n := by omega
    exact absurd hn (Nat.not_lt.mpr this)
  · exact absurd hiej hijNe
  · have hgap := sharpBoundPattern_occurrence_gap hm hjOcc hiOcc hji
    have hiBound := hiOcc.choose
    have hjBound := hjOcc.choose
    have : 2 * m - 1 ≤ n := by omega
    exact absurd hn (Nat.not_lt.mpr this)

/-- At length 2m-1, two occurrences occupy exactly the endpoint windows. -/
theorem sharpBoundPattern_two_starts_eq_twoWindow
    {m n d i j : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m - 1) {w : Word n d}
    (hi : OccurrenceAt (sharpBoundPattern m hm) w i)
    (hj : OccurrenceAt (sharpBoundPattern m hm) w j)
    (hij : i < j) :
    i = 0 ∧ j = m - 1 := by
  have hgap := sharpBoundPattern_occurrence_gap hm hi hj hij
  have hiBound := hi.choose
  have hjBound := hj.choose
  have hi0 : i = 0 := by omega
  have hjLast : j = m - 1 := by omega
  exact ⟨hi0, hjLast⟩

theorem sharpBoundPattern_occurrenceCount_le_two
    {m n d : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m - 1) (w : Word n d) :
    occurrenceCount (sharpBoundPattern m hm) w ≤ 2 := by
  classical
  by_contra hmany
  have hcard : 1 < (occurrenceStarts (sharpBoundPattern m hm) w).card := by
    unfold occurrenceCount at hmany
    omega
  rcases Finset.one_lt_card_iff.mp hcard with ⟨i, j, hi, hj, hij⟩
  have hiOcc := (mem_occurrenceStarts_iff (sharpBoundPattern m hm) w).mp hi
  have hjOcc := (mem_occurrenceStarts_iff (sharpBoundPattern m hm) w).mp hj
  have hge : 2 < (occurrenceStarts (sharpBoundPattern m hm) w).card := by
    unfold occurrenceCount at hmany
    omega
  -- fallback: pick a start distinct from both 0 and m-1
  have hex : ∃ k, k ∈ occurrenceStarts (sharpBoundPattern m hm) w ∧
      k ≠ 0 ∧ k ≠ m - 1 := by
    have hss :
        ¬ (occurrenceStarts (sharpBoundPattern m hm) w ⊆ ({0, m - 1} : Finset ℕ)) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hpair : ({0, m - 1} : Finset ℕ).card ≤ 2 := by
        simpa using (Finset.card_insert_le (0 : ℕ) {m - 1})
      omega
    rcases Finset.not_subset.mp hss with ⟨k, hk, hknotin⟩
    refine ⟨k, hk, ?_⟩
    simp [Finset.mem_insert, Finset.mem_singleton] at hknotin
    exact hknotin
  rcases hex with ⟨k, hk, hk0, hklast⟩
  have hkOcc := (mem_occurrenceStarts_iff (sharpBoundPattern m hm) w).mp hk
  rcases lt_trichotomy i j with hijlt | hiej | hji
  · obtain ⟨hi0, hjlast⟩ :=
      sharpBoundPattern_two_starts_eq_twoWindow hm hn hiOcc hjOcc hijlt
    rcases lt_trichotomy k j with hklt | hkeq | hkgt
    · obtain ⟨hkzero, _⟩ :=
        sharpBoundPattern_two_starts_eq_twoWindow hm hn hkOcc hjOcc hklt
      exact absurd hkzero hk0
    · exact absurd (hkeq.trans hjlast) hklast
    · have hkBound := hkOcc.choose
      omega
  · exact absurd hiej hij
  · obtain ⟨hjzero, hilast⟩ :=
      sharpBoundPattern_two_starts_eq_twoWindow hm hn hjOcc hiOcc hji
    rcases lt_trichotomy k i with hklt | hkeq | hkgt
    · obtain ⟨hkzero, _⟩ :=
        sharpBoundPattern_two_starts_eq_twoWindow hm hn hkOcc hiOcc hklt
      exact absurd hkzero hk0
    · exact absurd (hkeq.trans hilast) hklast
    · have hkBound := hkOcc.choose
      omega

end

section

/-! ### Short-word enumerators -/

/-- A single local factor contributes an elementary coefficient whenever its
literal selected-window poset is a chain; no global pattern-chain premise is
used. -/
theorem card_factorRelabelingContent_eq_elementary_of_windowChain
    {m e d : ℕ} {σ : Pattern m} (F : LocalFactor e σ)
    (hchain : WindowPosetIsChain (n := F.length) σ F.selected)
    (k : Fin d → ℕ) :
    Fintype.card (FactorRelabelingContent F d k) =
      elementaryContentCoefficient F.length k := by
  rw [card_factorRelabelingContent_eq_selectedConstraintContentCount]
  rw [selectedConstraintContentCount_eq_strictWindowLabelContentCount
    σ F.selected k (by
      intro i hi
      exact (F.selected_occurs i hi).1)]
  exact strictWindowLabelContentCount_eq_elementary σ F.selected
    (localFactor_windowPosetLess_irrefl F) hchain k

/-- Exact-content convolution for an arbitrary local-factor sequence whose
individual factor posets are chains.  This is the literal paper route for the
short sharp-bound enumerator. -/
theorem card_factorSequenceRelabelingContent_eq_elementaryProduct_of_windowChains
    {m e d : ℕ} {σ : Pattern m} (Fs : List (LocalFactor e σ))
    (hchains : ∀ F ∈ Fs,
      WindowPosetIsChain (n := F.length) σ F.selected)
    (k : Fin d → ℕ) :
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
      rw [card_factorRelabelingContent_eq_elementary_of_windowChain F
        (hchains F List.mem_cons_self) h.toContent]
      rw [ih (fun G hG =>
        hchains G (List.mem_cons_of_mem F hG))]

/-- Singleton factors are trivially chains. -/
theorem windowPosetIsChain_singleton
    {m d : ℕ} {σ : Pattern m} (letter : Fin d) :
    WindowPosetIsChain (n := 1) σ
      (LocalFactor.singleton (σ := σ) (d := d) letter).selected := by
  intro p q hpq
  exact absurd (Subsingleton.elim p q) hpq

/-- A sequence of singleton factors contributes no selected start. -/
theorem localFactorSequenceSelected_replicate_singleton
    {m d : ℕ} {σ : Pattern m} (letter : Fin d) (count : ℕ) :
    localFactorSequenceSelected
      (List.replicate count
        (LocalFactor.singleton (σ := σ) (d := d) letter)) = ∅ := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, localFactorSequenceSelected,
        LocalFactor.selected, ih]
      rfl

/-- A sequence of singleton factors has exactly its physical length. -/
theorem length_sum_replicate_singleton
    {m d : ℕ} {σ : Pattern m} (letter : Fin d) (count : ℕ) :
    ((List.replicate count
        (LocalFactor.singleton (σ := σ) (d := d) letter)).map
      LocalFactor.length).sum = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, List.map_cons, List.sum_cons,
        LocalFactor.length, ih]
      omega

/-- All words of fixed content are the elementary coefficient of `e_1^n`. -/
theorem wordsWithContent_card_eq_elementaryProduct_ones
    {d n : ℕ} (hd : 0 < d) (k : Fin d → ℕ) :
    (wordsWithContent n d k).card =
      elementaryProductCoefficient (List.replicate n 1) k := by
  classical
  let letter : Fin d := ⟨0, hd⟩
  let τ : Pattern n := Equiv.refl (Fin n)
  let Fs : List (LocalFactor d τ) :=
    List.replicate n (LocalFactor.singleton (σ := τ) letter)
  have hselected :
      localFactorSequenceSelected Fs = ∅ :=
    localFactorSequenceSelected_replicate_singleton letter n
  have hlength :
      (Fs.map LocalFactor.length).sum = n :=
    length_sum_replicate_singleton letter n
  have hlist : Fs.map LocalFactor.length = List.replicate n 1 := by
    simp [Fs, LocalFactor.length]
  have hchains : ∀ F ∈ Fs,
      WindowPosetIsChain (n := F.length) τ F.selected := by
    intro F hF
    rcases List.mem_replicate.mp hF with ⟨_, rfl⟩
    exact windowPosetIsChain_singleton letter
  have hcard :=
    card_factorSequenceRelabelingContent_eq_selectedConstraintContentCount
      Fs k
  have hbase :
      selectedConstraintContentCount τ ∅ n d k =
        Fintype.card (FactorSequenceRelabelingContent Fs d k) :=
    (congrArg
      (fun N => selectedConstraintContentCount τ ∅ N d k) hlength).symm.trans
    ((congrArg
      (fun S => selectedConstraintContentCount τ S
        (Fs.map LocalFactor.length).sum d k) hselected.symm).trans
      hcard.symm)
  calc
    (wordsWithContent n d k).card =
        selectedConstraintContentCount τ ∅ n d k := by
      unfold wordsWithContent selectedConstraintContentCount
      unfold selectedConstraintWords
      simp
    _ = Fintype.card (FactorSequenceRelabelingContent Fs d k) := hbase
    _ = elementaryProductCoefficient (Fs.map LocalFactor.length) k :=
      card_factorSequenceRelabelingContent_eq_elementaryProduct_of_windowChains
        Fs hchains k
    _ = elementaryProductCoefficient (List.replicate n 1) k :=
      congrArg (fun L => elementaryProductCoefficient L k) hlist

/-- Embed the actual pattern values into an alphabet of at least `m`
letters.  This is only a canonical local factor carrier; host words are not
being replaced by this embedding. -/
def patternWindowWord {m d : ℕ} (hmd : m ≤ d) (σ : Pattern m) :
    Word m d := fun p => Fin.castLE hmd (σ p)

theorem occurrenceAt_patternWindowWord_zero
    {m d : ℕ} (hmd : m ≤ d) (σ : Pattern m) :
    OccurrenceAt σ (patternWindowWord hmd σ) 0 := by
  refine ⟨by omega, fun a b => ?_⟩
  simp only [patternWindowWord, Nat.zero_add]
  rw [Fin.castLE_lt_castLE_iff hmd]

/-- The one-window local factor for any pattern: its literal selected start
is zero and its word is the pattern itself, embedded without relabeling. -/
def oneWindowLocalFactor {m d : ℕ} (_hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) : LocalFactor d σ :=
  .cluster m {0}
    (clusterStarts_at_pattern_length_iff.mpr rfl)
    (patternWindowWord hmd σ)
    (by
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst i
      exact occurrenceAt_patternWindowWord_zero hmd σ)

theorem oneWindowLocalFactor_length
    {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) (σ : Pattern m) :
    (oneWindowLocalFactor hm hmd σ).length = m := rfl

/-- A single literal pattern window is a chain for every pattern, not only
for global chain patterns. -/
theorem windowPosetIsChain_oneWindowLocalFactor
    {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) (σ : Pattern m) :
    WindowPosetIsChain (n := m) σ
      (oneWindowLocalFactor hm hmd σ).selected := by
  change WindowPosetIsChain (n := m) σ ({0} : Finset ℕ)
  intro p q hpq
  have hne : σ p ≠ σ q := fun heq => hpq (σ.injective heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    exact Relation.TransGen.single
      ⟨0, by simp, p, q, by simp, by simp, hlt⟩
  · right
    exact Relation.TransGen.single
      ⟨0, by simp, q, p, by simp, by simp, hgt⟩

/-- The physical local-factor list for one prescribed occurrence at start
`i`: `i` unconstrained positions, the actual window, then the remaining
unconstrained positions. -/
def oneStartLocalFactors {m n d i : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) (_hi : i + m ≤ n) :
    List (LocalFactor d σ) :=
  List.replicate i
    (LocalFactor.singleton (σ := σ) ⟨0, by omega⟩) ++
  oneWindowLocalFactor hm hmd σ ::
    List.replicate (n - i - m)
      (LocalFactor.singleton (σ := σ) ⟨0, by omega⟩)

/-- The one-start factor sequence has the full physical length. -/
theorem length_sum_oneStartLocalFactors
    {m n d i : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) (hi : i + m ≤ n) :
    ((oneStartLocalFactors hm hmd σ hi).map
      LocalFactor.length).sum = n := by
  simp only [oneStartLocalFactors, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  rw [oneWindowLocalFactor_length hm hmd σ,
    length_sum_replicate_singleton (σ := σ) (⟨0, by omega⟩ : Fin d) i,
    length_sum_replicate_singleton (σ := σ) (⟨0, by omega⟩ : Fin d)
      (n - i - m)]
  omega

/-- Moving any number of leading singleton factors shifts the retained
selected starts but changes no local selected occurrence. -/
theorem localFactorSequenceSelected_replicate_append
    {m d : ℕ} {σ : Pattern m} (letter : Fin d)
    (count : ℕ) (tail : List (LocalFactor d σ)) :
    localFactorSequenceSelected
      (List.replicate count (LocalFactor.singleton (σ := σ) letter) ++ tail) =
    shiftStarts count (localFactorSequenceSelected tail) := by
  induction count generalizing tail with
  | zero => simp [shiftStarts]
  | succ count ih =>
      simp only [List.replicate_succ, List.cons_append,
        localFactorSequenceSelected, LocalFactor.selected, ih]
      simp only [LocalFactor.length, shiftStarts, Finset.image_image]
      rw [Finset.empty_union]
      apply Finset.image_congr
      intro z hz
      simp only [Function.comp]
      omega

/-- The one-start factor sequence retains exactly the physical start `i`. -/
theorem localFactorSequenceSelected_oneStartLocalFactors
    {m n d i : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) (hi : i + m ≤ n) :
    localFactorSequenceSelected (oneStartLocalFactors hm hmd σ hi) =
      {i} := by
  have htail :
      localFactorSequenceSelected
        (oneWindowLocalFactor hm hmd σ ::
          List.replicate (n - i - m)
            (LocalFactor.singleton (σ := σ) ⟨0, by omega⟩)) = {0} := by
    have hright :=
      localFactorSequenceSelected_replicate_singleton
        (σ := σ) (⟨0, by omega⟩ : Fin d) (n - i - m)
    simp only [localFactorSequenceSelected, oneWindowLocalFactor,
      LocalFactor.selected, hright]
    simp [shiftStarts]
  rw [oneStartLocalFactors, localFactorSequenceSelected_replicate_append,
    htail]
  simp [shiftStarts]

/-- Every factor in the one-start sequence has a chain poset. -/
theorem windowChains_oneStartLocalFactors
    {m n d i : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) (hi : i + m ≤ n) :
    ∀ F ∈ oneStartLocalFactors hm hmd σ hi,
      WindowPosetIsChain (n := F.length) σ F.selected := by
  intro F hF
  rcases List.mem_append.mp hF with hF | hF
  · rcases List.mem_replicate.mp hF with ⟨_, rfl⟩
    exact windowPosetIsChain_singleton _
  · rcases List.mem_cons.mp hF with rfl | hF
    · exact windowPosetIsChain_oneWindowLocalFactor hm hmd σ
    · rcases List.mem_replicate.mp hF with ⟨_, rfl⟩
      exact windowPosetIsChain_singleton _

/-- Prescribing one occurrence contributes the elementary product with one
degree-`m` factor and `n-m` degree-one factors, in the actual physical
factor order. -/
theorem selectedConstraintContentCount_one_start
    {m n d i : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (σ : Pattern m) (hi : i + m ≤ n) (k : Fin d → ℕ) :
    selectedConstraintContentCount σ {i} n d k =
      elementaryProductCoefficient
        (List.replicate i 1 ++ m :: List.replicate (n - i - m) 1) k := by
  classical
  let Fs := oneStartLocalFactors hm hmd σ hi
  have hcard :=
    card_factorSequenceRelabelingContent_eq_selectedConstraintContentCount
      Fs k
  have hbase :
      selectedConstraintContentCount σ {i} n d k =
        Fintype.card (FactorSequenceRelabelingContent Fs d k) :=
    (congrArg
      (fun N => selectedConstraintContentCount σ {i} N d k)
      (length_sum_oneStartLocalFactors hm hmd σ hi)).symm.trans
    ((congrArg
      (fun S => selectedConstraintContentCount σ S
        (Fs.map LocalFactor.length).sum d k)
      (localFactorSequenceSelected_oneStartLocalFactors hm hmd σ hi).symm).trans
      hcard.symm)
  have hlist :
      Fs.map LocalFactor.length =
        List.replicate i 1 ++ m :: List.replicate (n - i - m) 1 := by
    simp only [Fs, oneStartLocalFactors, oneWindowLocalFactor,
      List.map_append, List.map_cons, List.map_replicate, LocalFactor.length]
  calc
    selectedConstraintContentCount σ {i} n d k =
        Fintype.card (FactorSequenceRelabelingContent Fs d k) := hbase
    _ = elementaryProductCoefficient
        (Fs.map LocalFactor.length) k :=
      card_factorSequenceRelabelingContent_eq_elementaryProduct_of_windowChains
        Fs (windowChains_oneStartLocalFactors hm hmd σ hi) k
    _ = elementaryProductCoefficient
        (List.replicate i 1 ++ m :: List.replicate (n - i - m) 1) k :=
      congrArg (fun L => elementaryProductCoefficient L k) hlist

/-- If every word has at most one occurrence, prescribing one physical start
+already fixes the entire occurrence-start set.  This is the short-word
+exactness step in the proof of manuscript `prop:sharpbound`. -/
theorem exactOccurrenceContentCount_singleton_eq_selected
    {m n d i : ℕ} (σ : Pattern m)
    (hle : ∀ w : Word n d, occurrenceCount σ w ≤ 1)
    (k : Fin d → ℕ) :
    exactOccurrenceContentCount σ {i} n d k =
      selectedConstraintContentCount σ {i} n d k := by
  classical
  unfold exactOccurrenceContentCount selectedConstraintContentCount
  have hset :
      exactOccurrenceContentWords σ {i} n d k =
        ((selectedConstraintWords σ {i} n d).filter fun w =>
          ∀ j, content w j = k j) := by
    ext w
    simp only [exactOccurrenceContentWords, Finset.mem_filter,
      Finset.mem_univ, selectedConstraintWords]
    constructor
    · rintro ⟨_, hcontent, hstarts⟩
      refine ⟨⟨trivial, ?_⟩, hcontent⟩
      intro j hj
      have hij : j = i := Finset.mem_singleton.mp hj
      subst j
      have hiStart : i ∈ occurrenceStarts σ w := by
        rw [hstarts]
        simp
      exact (mem_occurrenceStarts_iff σ w).mp hiStart
    · rintro ⟨⟨_, hsel⟩, hcontent⟩
      have hiOcc : OccurrenceAt σ w i := hsel i (by simp)
      have hiStart : i ∈ occurrenceStarts σ w :=
        (mem_occurrenceStarts_iff σ w).mpr hiOcc
      have hfull : occurrenceStarts σ w = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hne
          have hpair : ({i, j} : Finset ℕ) ≤ occurrenceStarts σ w := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hiStart
            · exact hj
          have hpaircard : ({i, j} : Finset ℕ).card = 2 := by
            exact Finset.card_pair (Ne.symm hne)
          have hcard := Finset.card_le_card hpair
          rw [hpaircard] at hcard
          have hw := hle w
          unfold occurrenceCount at hw
          omega
        · intro hj
          subst j
          exact hiStart
      exact ⟨trivial, hcontent, hfull⟩
  exact congrArg Finset.card hset

/-- Under the same short-word hypothesis, each exact one-start fiber has the
+already-proved prescribed-start enumerator, before permuting content. -/
theorem sharpBoundPattern_exactOneStart_eq_selected
    {m n d i : ℕ} (hm : 2 ≤ m) (hn : n < 2 * m - 1)
    (k : Fin d → ℕ) :
    exactOccurrenceContentCount (sharpBoundPattern m hm) {i} n d k =
      selectedConstraintContentCount (sharpBoundPattern m hm) {i} n d k :=
  exactOccurrenceContentCount_singleton_eq_selected _
    (fun w => sharpBoundPattern_occurrenceCount_le_one_of_lt hm hn w) k

/-- Every one-start exact fiber of the sharp-bound pattern is content
+symmetric on a short host.  The physical location of the degree-`m` factor
+is retained; only the elementary-product coefficient is permuted. -/
theorem sharpBoundPattern_exactOneStart_permute_of_lt
    {m n d i : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    (hn : n < 2 * m - 1) (hi : i + m ≤ n)
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    exactOccurrenceContentCount (sharpBoundPattern m hm) {i} n d
        (permuteContent π k) =
      exactOccurrenceContentCount (sharpBoundPattern m hm) {i} n d k := by
  have hmpos : 0 < m := by omega
  rw [
    sharpBoundPattern_exactOneStart_eq_selected
      (m := m) (n := n) (d := d) (i := i)
      (by omega) hn (permuteContent π k),
    sharpBoundPattern_exactOneStart_eq_selected
      (m := m) (n := n) (d := d) (i := i)
      (by omega) hn k,
    selectedConstraintContentCount_one_start hmpos hmd
      (sharpBoundPattern m hm) hi (permuteContent π k),
    selectedConstraintContentCount_one_start hmpos hmd
      (sharpBoundPattern m hm) hi k]
  exact elementaryProductCoefficient_permute π
    (List.replicate i 1 ++ m :: List.replicate (n - i - m) 1) k

/-- The one-occurrence distribution of the sharp-bound pattern is symmetric
+on every short host, by summing the literal singleton-start fibers. -/
theorem sharpBoundPattern_occurrenceContentCount_one_permute_of_lt
    {m n d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    (hn : n < 2 * m - 1)
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    occurrenceContentCount (sharpBoundPattern m hm) n d
        (permuteContent π k) 1 =
      occurrenceContentCount (sharpBoundPattern m hm) n d k 1 := by
  rw [
    occurrenceContentCount_eq_sum_exactOccurrenceContentCount,
    occurrenceContentCount_eq_sum_exactOccurrenceContentCount]
  apply Finset.sum_congr rfl
  intro T hT
  rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2 with ⟨i, rfl⟩
  have hi : i + m ≤ n := (mem_availableStarts_iff (n := n) (m := m)).mp
    ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_singleton.mpr rfl))
  exact sharpBoundPattern_exactOneStart_permute_of_lt hm hmd hn hi π k

/-- On a carrier where every word has at most one occurrence, the zero- and
+one-occurrence fibers partition all words of the fixed content. -/
theorem occurrenceContentCount_zero_add_one_eq_wordsWithContent_card
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ)
    (hle : ∀ w ∈ wordsWithContent n d k, occurrenceCount σ w ≤ 1) :
    occurrenceContentCount σ n d k 0 + occurrenceContentCount σ n d k 1 =
      (wordsWithContent n d k).card := by
  classical
  unfold occurrenceContentCount
  have hpartition :
      ((wordsWithContent n d k).filter
          fun w => occurrenceCount σ w = 0).card +
        ((wordsWithContent n d k).filter
            fun w => ¬ occurrenceCount σ w = 0).card =
      (wordsWithContent n d k).card :=
    Finset.card_filter_add_card_filter_not
      (fun w => occurrenceCount σ w = 0)
  have hnot :
      (wordsWithContent n d k).filter
          (fun w => ¬ occurrenceCount σ w = 0) =
        (wordsWithContent n d k).filter
          (fun w => occurrenceCount σ w = 1) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hne⟩
      have hbound := hle w hw
      exact ⟨hw, by omega⟩
    · rintro ⟨hw, hone⟩
      exact ⟨hw, by omega⟩
  rw [← hnot]
  exact hpartition

/-- Short-word half of manuscript `prop:sharpbound`: every exact occurrence
+count fiber of `ρ_m` is invariant under permuting the content vector. -/
theorem sharpBoundPattern_occurrenceContentCount_permute_of_lt_aux
    {m n d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d) (hd : 0 < d)
    (hn : n < 2 * m - 1)
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount (sharpBoundPattern m hm) n d
        (permuteContent π k) s =
    occurrenceContentCount (sharpBoundPattern m hm) n d k s := by
  have hle : ∀ w : Word n d,
      occurrenceCount (sharpBoundPattern m hm) w ≤ 1 :=
    fun w => sharpBoundPattern_occurrenceCount_le_one_of_lt
      hm hn w
  have hone := sharpBoundPattern_occurrenceContentCount_one_permute_of_lt
    hm hmd hn π k
  match s with
  | .zero =>
      have hpairPerm := occurrenceContentCount_zero_add_one_eq_wordsWithContent_card
        (sharpBoundPattern m hm) (permuteContent π k)
        (fun w hw => hle w)
      have hpair := occurrenceContentCount_zero_add_one_eq_wordsWithContent_card
        (sharpBoundPattern m hm) k (fun w hw => hle w)
      have htotalPerm := wordsWithContent_card_eq_elementaryProduct_ones (n := n) hd
        (permuteContent π k)
      have htotal := wordsWithContent_card_eq_elementaryProduct_ones (n := n) hd k
      have hcoeff := elementaryProductCoefficient_permute π
        (List.replicate n 1) k
      have htotalEq :
          (wordsWithContent n d (permuteContent π k)).card =
            (wordsWithContent n d k).card := by
        rw [htotalPerm, hcoeff, htotal]
      have hsum :
          occurrenceContentCount (sharpBoundPattern m hm) n d
              (permuteContent π k) 0 +
            occurrenceContentCount (sharpBoundPattern m hm) n d k 1 =
            occurrenceContentCount (sharpBoundPattern m hm) n d k 0 +
            occurrenceContentCount (sharpBoundPattern m hm) n d k 1 := by
        calc
          occurrenceContentCount (sharpBoundPattern m hm) n d
              (permuteContent π k) 0 +
            occurrenceContentCount (sharpBoundPattern m hm) n d k 1 =
              occurrenceContentCount (sharpBoundPattern m hm) n d
                (permuteContent π k) 0 +
              occurrenceContentCount (sharpBoundPattern m hm) n d
                (permuteContent π k) 1 := by rw [hone]
          _ = (wordsWithContent n d (permuteContent π k)).card :=
              hpairPerm
          _ = (wordsWithContent n d k).card := htotalEq
          _ = occurrenceContentCount (sharpBoundPattern m hm) n d k 0 +
              occurrenceContentCount (sharpBoundPattern m hm) n d k 1 :=
              hpair.symm
      exact Nat.add_right_cancel hsum
  | .succ .zero =>
      exact hone
  | .succ (.succ s) =>
      unfold occurrenceContentCount
      have hleft :
          ((wordsWithContent n d (permuteContent π k)).filter
              fun w =>
                occurrenceCount (sharpBoundPattern m hm) w = s.succ.succ).card =
            0 := by
        apply Finset.card_eq_zero.mpr
        ext w
        simp only [Finset.mem_filter]
        constructor
        · intro hw
          have heq := hw.2
          have hbound := hle w
          have hs : 1 < s.succ.succ := by omega
          exact False.elim (by omega)
        · intro hempty
          exact absurd hempty (by simp)
      have hright :
          ((wordsWithContent n d k).filter
              fun w =>
                occurrenceCount (sharpBoundPattern m hm) w = s.succ.succ).card =
            0 := by
        apply Finset.card_eq_zero.mpr
        ext w
        simp only [Finset.mem_filter]
        constructor
        · intro hw
          have heq := hw.2
          have hbound := hle w
          have hs : 1 < s.succ.succ := by omega
          exact False.elim (by omega)
        · intro hempty
          exact absurd hempty (by simp)
      rw [hleft, hright]

/-- Paper-facing short-word endpoint of `prop:sharpbound`, retaining the
manuscript range `m ≥ 3`. -/
theorem sharpBoundPattern_occurrenceContentCount_permute_of_lt
    {m n d : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (hd : 0 < d)
    (hn : n < 2 * m - 1)
    (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount (sharpBoundPattern m (by omega)) n d
        (permuteContent π k) s =
      occurrenceContentCount (sharpBoundPattern m (by omega)) n d k s :=
  sharpBoundPattern_occurrenceContentCount_permute_of_lt_aux
    (by omega) hmd hd hn π k s

end

section

/-! ### An explicit doubled letter at the threshold -/

/-- A strict occurrence of an `m`-letter pattern needs `m` distinct host
letters.  This is the only small-alphabet boundary needed by the manuscript's
“every alphabet” quantifier. -/
theorem occurrenceAt_false_of_card_lt {m n d i : ℕ}
    (hdm : d < m) (σ : Pattern m) (w : Word n d) :
    ¬ OccurrenceAt σ w i := by
  rintro ⟨hib, hcmp⟩
  have hinj : Function.Injective
      fun a : Fin m => w ⟨i + a.val, by omega⟩ := by
    intro a b hwab
    by_contra hab
    have hσne : σ a ≠ σ b := by
      intro hσ
      exact hab (σ.injective hσ)
    rcases lt_or_gt_of_ne hσne with hlt | hgt
    · exact occurrenceAt_window_distinct σ w ⟨hib, hcmp⟩ a b hab hib hwab
    · exact occurrenceAt_window_distinct σ w ⟨hib, hcmp⟩ b a (Ne.symm hab) hib
        hwab.symm
  have hcard :=
    Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem occurrenceCount_eq_zero_of_card_lt {m n d : ℕ}
    (hdm : d < m) (σ : Pattern m) (w : Word n d) :
    occurrenceCount σ w = 0 := by
  have hempty : occurrenceStarts σ w = ∅ := by
    ext i
    constructor
    · intro hi
      exact (occurrenceAt_false_of_card_lt hdm σ w
        ((mem_occurrenceStarts_iff σ w).mp hi)).elim
    · intro hfalse
      exact absurd hfalse (by simp)
  unfold occurrenceCount
  rw [hempty]
  rfl

theorem occurrenceContentCount_zero_eq_wordsWithContent_card
    {m n d : ℕ} (σ : Pattern m) (k : Fin d → ℕ)
    (hzero : ∀ w : Word n d, occurrenceCount σ w = 0) :
    occurrenceContentCount σ n d k 0 =
      (wordsWithContent n d k).card := by
  unfold occurrenceContentCount
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter]
  constructor
  · intro hw
    exact hw.1
  · intro hw
    exact ⟨hw, hzero w⟩

theorem occurrenceContentCount_pos_eq_zero_of_occurrenceCount_zero
    {m n d s : ℕ} (σ : Pattern m) (k : Fin d → ℕ)
    (hzero : ∀ w : Word n d, occurrenceCount σ w = 0) (hs : 0 < s) :
    occurrenceContentCount σ n d k s = 0 := by
  unfold occurrenceContentCount
  apply Finset.card_eq_zero.mpr
  ext w
  simp only [Finset.mem_filter]
  constructor
  · intro hcount
    rw [hzero w] at hcount
    omega
  · intro hfalse
    exact absurd hfalse (by simp)

/-- The short-word symmetry half of manuscript `prop:sharpbound`, now for
every nonempty alphabet, including alphabets smaller than the pattern. -/
theorem sharpBoundPattern_occurrenceContentCount_permute_of_lt_all
    {m n d : ℕ} (hm : 3 ≤ m) (hd : 0 < d)
    (hn : n < 2 * m - 1) (π : Equiv.Perm (Fin d))
    (k : Fin d → ℕ) (s : ℕ) :
    occurrenceContentCount (sharpBoundPattern m (by omega)) n d
        (permuteContent π k) s =
      occurrenceContentCount (sharpBoundPattern m (by omega)) n d k s := by
  rcases Nat.lt_or_ge d m with hdm | hmd
  · have hzero : ∀ w : Word n d,
        occurrenceCount (sharpBoundPattern m (by omega)) w = 0 :=
      fun w => occurrenceCount_eq_zero_of_card_lt hdm _ w
    have hcardEq :
        (wordsWithContent n d (permuteContent π k)).card =
          (wordsWithContent n d k).card := by
      have htotalPerm :=
        wordsWithContent_card_eq_elementaryProduct_ones (n := n) hd
          (permuteContent π k)
      have htotal :=
        wordsWithContent_card_eq_elementaryProduct_ones (n := n) hd k
      rw [htotalPerm,
        elementaryProductCoefficient_permute π (List.replicate n 1) k,
        ← htotal]
    match s with
    | 0 =>
      rw [
        occurrenceContentCount_zero_eq_wordsWithContent_card _
          (permuteContent π k) hzero,
        occurrenceContentCount_zero_eq_wordsWithContent_card _ k hzero,
        hcardEq]
    | s + 1 =>
      rw [
        occurrenceContentCount_pos_eq_zero_of_occurrenceCount_zero _
          (permuteContent π k) hzero (by omega),
        occurrenceContentCount_pos_eq_zero_of_occurrenceCount_zero _ k hzero
          (by omega)]
  · exact sharpBoundPattern_occurrenceContentCount_permute_of_lt
      hm hmd hd hn π k s

/-- The manuscript map `φ` in zero-based letters. -/
def sharpBoundFailureMapValue (m v : ℕ) : ℕ :=
  if v = 0 then m - 2 else m - 2 + v

theorem sharpBoundFailureMapValue_lt_iff {m a b : ℕ} (_hm : 2 ≤ m) :
    sharpBoundFailureMapValue m a < sharpBoundFailureMapValue m b ↔ a < b := by
  unfold sharpBoundFailureMapValue
  split_ifs <;> omega

theorem sharpBoundFailureMapValue_lt {m v : ℕ} (hm : 2 ≤ m) (hv : v < m) :
    sharpBoundFailureMapValue m v < 2 * m - 2 := by
  unfold sharpBoundFailureMapValue
  split_ifs <;> omega

/-- The explicit label values of the manuscript's two-window strict labeling. -/
def sharpBoundFailureWordValue {m : ℕ} (hm : 3 ≤ m) :
    Fin (twoWindowLength m) → ℕ := fun p =>
  if hleft : p.val < m - 1 then
    (sharpBoundPattern m (by omega) ⟨p.val, by omega⟩).val
  else
    sharpBoundFailureMapValue m
      (sharpBoundPattern m (by omega)
        ⟨p.val - (m - 1), by
          have hp : p.val < 2 * m - 1 := p.isLt
          omega⟩).val

theorem sharpBoundFailureWordValue_lt {m : ℕ} (hm : 3 ≤ m)
    (p : Fin (twoWindowLength m)) :
    sharpBoundFailureWordValue hm p < 2 * m - 2 := by
  unfold sharpBoundFailureWordValue
  split_ifs
  · have hmle : m ≤ 2 * m - 2 := by omega
    exact Nat.lt_of_lt_of_le (Fin.isLt _) hmle
  · exact sharpBoundFailureMapValue_lt (by omega) (Fin.isLt _)

/-- The literal word written in the proof of `prop:sharpbound`. -/
def sharpBoundFailureWord {m : ℕ} (hm : 3 ≤ m) :
    Word (twoWindowLength m) (twoWindowLength m - 1) := fun p =>
  ⟨sharpBoundFailureWordValue hm p, sharpBoundFailureWordValue_lt hm p⟩

theorem sharpBoundFailureWord_val {m : ℕ} (hm : 3 ≤ m)
    (p : Fin (twoWindowLength m)) :
    (sharpBoundFailureWord hm p).val =
      sharpBoundFailureWordValue hm p := rfl

/-- The unique physical position carrying any alphabet letter other than
the doubled letter `m-1`.  The branch order matters when `m=3`. -/
def sharpBoundFailureUniquePosition {m : ℕ} (_hm : 3 ≤ m)
    (j : Fin (twoWindowLength m - 1)) : Fin (twoWindowLength m) :=
  if j.val < m - 2 then
    ⟨j.val, by
      have hj := j.isLt
      simp only [twoWindowLength] at hj ⊢
      omega⟩
  else if j.val = m - 2 then
    ⟨m - 1, by simp only [twoWindowLength]; omega⟩
  else if j.val = m - 1 then
    ⟨m - 2, by simp only [twoWindowLength]; omega⟩
  else if j.val = 2 * m - 3 then
    ⟨2 * m - 3, by simp only [twoWindowLength]; omega⟩
  else if j.val = 2 * m - 4 then
    ⟨2 * m - 2, by simp only [twoWindowLength]; omega⟩
  else
    ⟨j.val + 1, by
      have hj := j.isLt
      simp only [twoWindowLength] at hj ⊢
      omega⟩

theorem sharpBoundFailureWordValue_left {m : ℕ} (hm : 3 ≤ m)
    (a : Fin m) :
    sharpBoundFailureWordValue hm
      ⟨a.val, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        have ha := a.isLt
        omega⟩ =
    (sharpBoundPattern m (by omega) a).val := by
  unfold sharpBoundFailureWordValue
  have ha := a.isLt
  by_cases hleft : a.val < m - 1
  · rw [dite_eq_left (by simpa using hleft)]
  · have hlast : a.val = m - 1 := by omega
    rw [dite_eq_right (by simpa using hleft)]
    have hpatA :
        (sharpBoundPattern m (by omega) a).val = m - 2 := by
      rw [sharpBoundPattern_val]
      rw [ite_eq_right (by omega), ite_eq_left hlast]
    have hpatZero : (sharpBoundPattern m (by omega)
      (⟨0, by omega⟩ : Fin m)).val = 0 := by
      have hzero : (⟨0, by omega⟩ : Fin m).val = 0 := rfl
      rw [sharpBoundPattern_val, hzero]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hpatA]
    have hfin :
        (⟨a.val - (m - 1), by omega⟩ : Fin m) =
        (⟨0, by omega⟩ : Fin m) :=
      Fin.ext (by show a.val - (m - 1) = 0; omega)
    rw [hfin]
    show sharpBoundFailureMapValue m
        (sharpBoundPattern m (by omega)
          (⟨0, by omega⟩ : Fin m)).val = m - 2
    rw [hpatZero]
    rfl

theorem sharpBoundFailureWordValue_right {m : ℕ} (hm : 3 ≤ m)
    (a : Fin m) :
    sharpBoundFailureWordValue hm
      ⟨m - 1 + a.val, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        have ha := a.isLt
        omega⟩ =
    sharpBoundFailureMapValue m (sharpBoundPattern m (by omega) a).val := by
  unfold sharpBoundFailureWordValue
  have ha := a.isLt
  rw [dite_eq_right (by show ¬ (m - 1 + a.val < m - 1); omega)]
  simp only [Nat.add_sub_cancel_left]

/-- The value at every physical position, without pretending that the two
windows have a global inverse table.  The only repeated value is `m-1`. -/
theorem sharpBoundFailureWordValue_classify {m : ℕ} (hm : 3 ≤ m)
    (p : Fin (twoWindowLength m)) :
    sharpBoundFailureWordValue hm p =
      if p.val < m - 1 then
        if p.val = m - 2 then m - 1 else p.val
      else if p.val = m - 1 then m - 2
      else if p.val - (m - 1) = m - 2 then 2 * m - 3
      else if p.val - (m - 1) = m - 1 then 2 * m - 4
      else if p.val - (m - 1) = 1 then m - 1
      else m - 2 + (p.val - (m - 1)) := by
  unfold sharpBoundFailureWordValue
  have hp : p.val < 2 * m - 1 := p.isLt
  have hlen : twoWindowLength m = 2 * m - 1 := rfl
  by_cases hleft : p.val < m - 1
  · rw [dite_eq_left hleft]
    simp only [sharpBoundPattern_val]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_right hleft]
    have hpat :
        (sharpBoundPattern m (by omega)
          (⟨p.val - (m - 1), by omega⟩ : Fin m)).val =
        if p.val - (m - 1) = m - 2 then m - 1
        else if p.val - (m - 1) = m - 1 then m - 2
        else p.val - (m - 1) :=
      sharpBoundPattern_val m (by omega) _
    by_cases hoffLeft : p.val - (m - 1) = m - 2
    · rw [ite_eq_left hoffLeft] at hpat
      rw [hpat]
      simp only [sharpBoundFailureMapValue]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right hoffLeft] at hpat
      by_cases hoffRight : p.val - (m - 1) = m - 1
      · rw [ite_eq_left hoffRight] at hpat
        rw [hpat]
        simp only [sharpBoundFailureMapValue]
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right hoffRight] at hpat
        rw [hpat]
        simp only [sharpBoundFailureMapValue]
        split_ifs <;> first | rfl | omega

theorem sharpBoundFailureWord_uniquePosition {m : ℕ} (hm : 3 ≤ m)
    (j : Fin (twoWindowLength m - 1)) (hj : j.val ≠ m - 1) :
    (sharpBoundFailureWord hm
      (sharpBoundFailureUniquePosition hm j)).val = j.val := by
  rw [sharpBoundFailureWord_val]
  have hjlt := j.isLt
  simp only [twoWindowLength] at hjlt
  have hlen : twoWindowLength m = 2 * m - 1 := rfl
  unfold sharpBoundFailureUniquePosition
  split_ifs
  · have hp :
        (⟨j.val, by omega⟩ : Fin (twoWindowLength m)).val = j.val := rfl
    rw [sharpBoundFailureWordValue_classify, hp]
    split_ifs <;> omega

  · have hp :
        (⟨m - 1, by omega⟩ : Fin (twoWindowLength m)).val = m - 1 := rfl
    rw [sharpBoundFailureWordValue_classify, hp]
    split_ifs <;> omega
  · have hp :
        (⟨2 * m - 3, by omega⟩ : Fin (twoWindowLength m)).val =
          2 * m - 3 := rfl
    rw [sharpBoundFailureWordValue_classify, hp]
    split_ifs <;> omega
  · have hp :
        (⟨2 * m - 2, by omega⟩ : Fin (twoWindowLength m)).val =
          2 * m - 2 := rfl
    rw [sharpBoundFailureWordValue_classify, hp]
    split_ifs <;> omega
  · have hp :
        (⟨j.val + 1, by omega⟩ : Fin (twoWindowLength m)).val =
          j.val + 1 := rfl
    rw [sharpBoundFailureWordValue_classify, hp]
    split_ifs <;> omega

/-- The repeated zero-based letter `m-1` occurs at exactly the two physical
positions prescribed by the manuscript construction. -/
theorem sharpBoundFailureWordValue_eq_repeat_iff
    {m : ℕ} (hm : 3 ≤ m) (p : Fin (twoWindowLength m)) :
    sharpBoundFailureWordValue hm p = m - 1 ↔
      p.val = m - 2 ∨
        ((m = 3 ∧ p.val = 2 * m - 2) ∨ (4 ≤ m ∧ p.val = m)) := by
  constructor
  · intro hval
    have hp := p.isLt
    simp only [twoWindowLength] at hp
    have hcl := sharpBoundFailureWordValue_classify hm p
    rw [hcl] at hval
    by_cases hleft : p.val < m - 1
    · rw [ite_eq_left hleft] at hval
      by_cases hp : p.val = m - 2
      · exact Or.inl hp
      · rw [ite_eq_right hp] at hval
        omega
    · rw [ite_eq_right hleft] at hval
      by_cases hp1 : p.val = m - 1
      · rw [ite_eq_left hp1] at hval
        omega
      · rw [ite_eq_right hp1] at hval
        by_cases hrleft : p.val - (m - 1) = m - 2
        · rw [ite_eq_left hrleft] at hval
          omega
        · rw [ite_eq_right hrleft] at hval
          by_cases hrright : p.val - (m - 1) = m - 1
          · rw [ite_eq_left hrright] at hval
            refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> omega
          · rw [ite_eq_right hrright] at hval
            by_cases hrone : p.val - (m - 1) = 1
            · rw [ite_eq_left hrone] at hval
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · rw [ite_eq_right hrone] at hval
              omega
  · rintro (hp | ⟨hm3, hpLast⟩ | ⟨hm4, hpMiddle⟩)
    · have hcl := sharpBoundFailureWordValue_classify hm p
      rw [hcl]
      split_ifs <;> omega
    · have hcl := sharpBoundFailureWordValue_classify hm p
      rw [hcl]
      split_ifs <;> omega
    · have hcl := sharpBoundFailureWordValue_classify hm p
      rw [hcl]
      split_ifs <;> omega

/-- Away from the two repeated-letter positions, the manuscript value table
is injective. -/
theorem sharpBoundFailureWordValue_injective_away_repeat
    {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m)
    {p q : Fin (twoWindowLength m)}
    (hp1 : p.val ≠ m - 2) (hp2 : p.val ≠ m)
    (hval : sharpBoundFailureWordValue hm p =
      sharpBoundFailureWordValue hm q) :
    p = q := by
  have hp := p.isLt
  have hq := q.isLt
  simp only [twoWindowLength] at hp hq
  have hlen : twoWindowLength m = 2 * m - 1 := rfl
  apply Fin.ext
  rw [sharpBoundFailureWordValue_classify,
    sharpBoundFailureWordValue_classify] at hval
  split_ifs at hval <;> omega

theorem sharpBoundFailureWord_left {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    (sharpBoundFailureWord hm
      ⟨0 + a.val, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        have ha := a.isLt
        omega⟩).val =
    (sharpBoundPattern m (by omega) a).val := by
  rw [sharpBoundFailureWord_val]
  simp only [Nat.zero_add]
  exact sharpBoundFailureWordValue_left hm a

theorem sharpBoundFailureWord_right {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    (sharpBoundFailureWord hm
      ⟨m - 1 + a.val, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        have ha := a.isLt
        omega⟩).val =
    sharpBoundFailureMapValue m (sharpBoundPattern m (by omega) a).val := by
  rw [sharpBoundFailureWord_val]
  exact sharpBoundFailureWordValue_right hm a

theorem sharpBoundFailure_start_bound {m : ℕ} (hm : 3 ≤ m)
    {i : ℕ} (hi : i = 0 ∨ i = m - 1) :
    i + m ≤ twoWindowLength m := by
  have hlen : twoWindowLength m = 2 * m - 1 := rfl
  rcases hi with rfl | rfl <;> omega

theorem sharpBoundFailureWord_occurrenceAt {m : ℕ} (hm : 3 ≤ m)
    {i : ℕ} (hi : i ∈ twoWindowStarts m) :
    OccurrenceAt (sharpBoundPattern m (by omega)) (sharpBoundFailureWord hm) i := by
  have hior : i = 0 ∨ i = m - 1 := by
    simpa [twoWindowStarts] using hi
  have hbound : i + m ≤ twoWindowLength m :=
    sharpBoundFailure_start_bound hm hior
  refine ⟨hbound, ?_⟩
  intro a b
  rcases hior with rfl | rfl
  · constructor
    · intro hlt
      have hA := sharpBoundFailureWord_left hm a
      have hB := sharpBoundFailureWord_left hm b
      have hval :
          (sharpBoundFailureWord hm ⟨0 + a.val, by omega⟩).val <
          (sharpBoundFailureWord hm ⟨0 + b.val, by omega⟩).val := hlt
      simp only [hA, hB] at hval
      exact hval
    · intro hlt
      have hA := sharpBoundFailureWord_left hm a
      have hB := sharpBoundFailureWord_left hm b
      show (sharpBoundFailureWord hm ⟨0 + a.val, by omega⟩).val <
        (sharpBoundFailureWord hm ⟨0 + b.val, by omega⟩).val
      rw [hA, hB]
      exact hlt
  · constructor
    · intro hlt
      have hA := sharpBoundFailureWord_right hm a
      have hB := sharpBoundFailureWord_right hm b
      have hval :
          (sharpBoundFailureWord hm ⟨m - 1 + a.val, by omega⟩).val <
          (sharpBoundFailureWord hm ⟨m - 1 + b.val, by omega⟩).val := hlt
      simp only [hA, hB] at hval
      exact (sharpBoundFailureMapValue_lt_iff (by omega)).mp hval
    · intro hlt
      have hA := sharpBoundFailureWord_right hm a
      have hB := sharpBoundFailureWord_right hm b
      have hval :
          sharpBoundFailureMapValue m
            (sharpBoundPattern m (by omega) a).val <
          sharpBoundFailureMapValue m
            (sharpBoundPattern m (by omega) b).val :=
        (sharpBoundFailureMapValue_lt_iff (by omega)).mpr hlt
      show (sharpBoundFailureWord hm ⟨m - 1 + a.val, by omega⟩).val <
        (sharpBoundFailureWord hm ⟨m - 1 + b.val, by omega⟩).val
      rw [hA, hB]
      exact hval

theorem sharpBoundFailureWord_strict_labeling {m : ℕ} (hm : 3 ≤ m) :
    IsStrictWindowLabeling (sharpBoundPattern m (by omega))
      (twoWindowStarts m) (sharpBoundFailureWord hm) :=
  selected_occurrences_strict_labeling _ _ _
    (fun _ hi => sharpBoundFailureWord_occurrenceAt hm hi)

/-- If prescribing `S` already bounds the total occurrence count by the
cardinality of `S`, then every selected word has exactly `S` as its start
set.  This is the endpoint analogue of the short-word exactness step. -/
theorem exactOccurrenceContentCount_eq_selected_of_count_le_card
    {m n d : ℕ} (σ : Pattern m) (S : Finset ℕ) (k : Fin d → ℕ)
    (hle : ∀ w : Word n d, occurrenceCount σ w ≤ S.card) :
    exactOccurrenceContentCount σ S n d k =
      selectedConstraintContentCount σ S n d k := by
  classical
  unfold exactOccurrenceContentCount selectedConstraintContentCount
  have hset :
      exactOccurrenceContentWords σ S n d k =
        ((selectedConstraintWords σ S n d).filter fun w =>
          ∀ j, content w j = k j) := by
    ext w
    simp only [exactOccurrenceContentWords, Finset.mem_filter,
      Finset.mem_univ, true_and, selectedConstraintWords]
    constructor
    · rintro ⟨hcontent, hstarts⟩
      refine ⟨?_, hcontent⟩
      intro i hi
      have hmem : i ∈ occurrenceStarts σ w := by
        rw [hstarts]
        exact hi
      exact (mem_occurrenceStarts_iff σ w).mp hmem
    · rintro ⟨hsel, hcontent⟩
      refine ⟨hcontent, ?_⟩
      have hsub : S ⊆ occurrenceStarts σ w := by
        intro i hi
        exact (mem_occurrenceStarts_iff σ w).mpr (hsel i hi)
      have hcards := Finset.card_le_card hsub
      have hw := hle w
      have hSe : S = occurrenceStarts σ w :=
        Finset.eq_of_subset_of_card_le hsub (by
          unfold occurrenceCount at hw
          simpa using hw)
      rw [← hSe]
  exact congrArg Finset.card hset

/-- At the sharp endpoint, the literal exact `{0,m-1}` fiber is the same
finite set as the manuscript's selected two-window strict-label fiber. -/
theorem sharpBoundFailure_exactTwo_eq_strict
    {m : ℕ} (hm : 3 ≤ m) (k : Fin (twoWindowLength m - 1) → ℕ) :
    exactOccurrenceContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1) k =
    strictWindowLabelContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1) k := by
  have hcard : (twoWindowStarts m).card = 2 := by
    have hne : 0 ≠ m - 1 := by omega
    simp [twoWindowStarts, hne]
  rw [exactOccurrenceContentCount_eq_selected_of_count_le_card
    (sharpBoundPattern m (by omega)) (twoWindowStarts m) k
    (fun w => le_trans
      (sharpBoundPattern_occurrenceCount_le_two (by omega)
        (rfl : twoWindowLength m = 2 * m - 1) w)
      (by rw [hcard]))]
  exact selectedConstraintContentCount_eq_strictWindowLabelContentCount
    (sharpBoundPattern m (by omega)) (twoWindowStarts m) k
    (fun i hi => sharpBoundFailure_start_bound hm
      (by simpa [twoWindowStarts] using hi))

/-- The literal two-window poset for `ρ_m` has its first physical position
as unique minimum, because `ρ_m` fixes its first pattern value. -/
theorem sharpBoundFailure_twoWindow_uniqueMinimum {m : ℕ} (hm : 3 ≤ m) :
    WindowPosetHasUniqueMinimum (n := twoWindowLength m)
      (sharpBoundPattern m (by omega)) (twoWindowStarts m) := by
  have hfirst :
      sharpBoundPattern m (by omega) (patternFirst (by omega)) =
        patternFirst (by omega) :=
    sharpBoundPattern_apply_of_ne m (by omega) _
      (by
        intro h
        have hv := congrArg Fin.val h
        simp [patternFirst, sharpBoundLeftIndex] at hv
        omega)
      (by
        intro h
        have hv := congrArg Fin.val h
        simp [patternFirst, sharpBoundRightIndex] at hv
        omega)
  exact cluster_firstPosition_uniqueMinimum
    (σ := sharpBoundPattern m (by omega)) (by omega) hfirst
    (twoWindowStarts_clusterStarts
      (sharpBoundPattern m (by omega)) (by omega))

/-- The doubled-minimum half of manuscript `prop:sharpbound`. -/
theorem sharpBoundFailure_strict_singleRepeat_zero_eq_zero
    {m : ℕ} (hm : 3 ≤ m) :
    strictWindowLabelContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨0, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) = 0 :=
  strictWindowLabelContentCount_singleRepeat_zero_eq_zero_of_uniqueMinimum
    (sharpBoundPattern m (by omega)) (twoWindowStarts m)
    (by simp [twoWindowLength]; omega)
    (sharpBoundFailure_twoWindow_uniqueMinimum hm)

/-- Transported to the literal exact-two-occurrence carrier. -/
theorem sharpBoundFailure_exactTwo_singleRepeat_zero_eq_zero
    {m : ℕ} (hm : 3 ≤ m) :
    exactOccurrenceContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨0, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) = 0 := by
  exact (sharpBoundFailure_exactTwo_eq_strict hm
    (singleRepeatContent (⟨0, by
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega⟩ :
      Fin (twoWindowLength m - 1)))).trans
    (sharpBoundFailure_strict_singleRepeat_zero_eq_zero hm)

/-- At the sharp endpoint, a two-occurrence word has the unique start set
`{0,m-1}`. -/
theorem sharpBoundPattern_occurrenceStarts_eq_twoWindow_of_count_two
    {m : ℕ} (hm : 3 ≤ m) {d : ℕ} {w : Word (twoWindowLength m) d}
    (hcount : occurrenceCount (sharpBoundPattern m (by omega)) w = 2) :
    occurrenceStarts (sharpBoundPattern m (by omega)) w =
      twoWindowStarts m := by
  classical
  have hlen : twoWindowLength m = 2 * m - 1 := rfl
  have hcardPair : (twoWindowStarts m).card = 2 := by
    have hne : 0 ≠ m - 1 := by omega
    simp [twoWindowStarts, hne]
  have htwo :
      1 < (occurrenceStarts (sharpBoundPattern m (by omega)) w).card := by
    unfold occurrenceCount at hcount
    omega
  have hpair :
      ∃ i j, i ∈ occurrenceStarts (sharpBoundPattern m (by omega)) w ∧
        j ∈ occurrenceStarts (sharpBoundPattern m (by omega)) w ∧ i < j := by
    rcases Finset.one_lt_card_iff.mp htwo with ⟨i, j, hi, hj, hij⟩
    rcases lt_trichotomy i j with hilt | hieq | higt
    · exact ⟨i, j, hi, hj, hilt⟩
    · exact absurd hieq hij
    · exact ⟨j, i, hj, hi, higt⟩
  rcases hpair with ⟨i, j, hi, hj, hij⟩
  have hiOcc := (mem_occurrenceStarts_iff _ w).mp hi
  have hjOcc := (mem_occurrenceStarts_iff _ w).mp hj
  obtain ⟨hi0, hjlast⟩ :=
    sharpBoundPattern_two_starts_eq_twoWindow (by omega) hlen hiOcc hjOcc hij
  have hsub :
      occurrenceStarts (sharpBoundPattern m (by omega)) w ⊆
        twoWindowStarts m := by
    intro k hk
    have hkOcc := (mem_occurrenceStarts_iff _ w).mp hk
    rcases lt_trichotomy k j with hklt | hkeq | hkgt
    · obtain ⟨hkzero, _⟩ :=
        sharpBoundPattern_two_starts_eq_twoWindow (by omega) hlen
          hkOcc hjOcc hklt
      simp [twoWindowStarts, hkzero]
    · simp [twoWindowStarts, hkeq, hjlast]
    · obtain ⟨hjzero, _⟩ :=
        sharpBoundPattern_two_starts_eq_twoWindow (by omega) hlen
          hjOcc hkOcc hkgt
      omega
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- The exact-two fiber over the unique physical start set is the whole
occurrence-count-two fiber at length `2m-1`. -/
theorem sharpBoundPattern_occurrenceContentCount_two_eq_exact
    {m : ℕ} (hm : 3 ≤ m) {d : ℕ}
    (k : Fin d → ℕ) :
    occurrenceContentCount (sharpBoundPattern m (by omega))
      (twoWindowLength m) d k 2 =
      exactOccurrenceContentCount (sharpBoundPattern m (by omega))
        (twoWindowStarts m) (twoWindowLength m) d k := by
  classical
  have hcardPair : (twoWindowStarts m).card = 2 := by
    have hne : 0 ≠ m - 1 := by omega
    simp [twoWindowStarts, hne]
  unfold occurrenceContentCount exactOccurrenceContentCount
    exactOccurrenceContentWords
  refine congrArg Finset.card ?_
  ext w
  simp only [wordsWithContent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcontent, hcount⟩
    exact ⟨hcontent,
      sharpBoundPattern_occurrenceStarts_eq_twoWindow_of_count_two hm hcount⟩
  · rintro ⟨hcontent, hstarts⟩
    refine ⟨hcontent, ?_⟩
    rw [occurrenceCount, hstarts]
    exact hcardPair

/-- For `m≥4`, the doubled letter has exactly the manuscript's two physical
positions.  The small case `m=3` is kept separate below. -/
theorem sharpBoundFailureWord_filter_repeat {m : ℕ}
    (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    (Finset.univ.filter fun p : Fin (twoWindowLength m) =>
      sharpBoundFailureWord hm p =
        (⟨m - 1, by
          have hlen : twoWindowLength m = 2 * m - 1 := rfl
          omega⟩ :
          Fin (twoWindowLength m - 1))) =
      {⟨m - 2, by
          have hlen : twoWindowLength m = 2 * m - 1 := rfl
          omega⟩,
        ⟨m, by
          have hlen : twoWindowLength m = 2 * m - 1 := rfl
          omega⟩} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hv := congrArg Fin.val hp
    rw [sharpBoundFailureWord_val] at hv
    rcases (sharpBoundFailureWordValue_eq_repeat_iff hm p).mp hv with
      h | ⟨hm3, _⟩ | ⟨_, h⟩
    · exact Or.inl (Fin.ext h)
    · omega
    · exact Or.inr (Fin.ext h)
  · rintro (hp | hp)
    · have hpv := congrArg Fin.val hp
      have hrep : sharpBoundFailureWordValue hm p = m - 1 :=
        (sharpBoundFailureWordValue_eq_repeat_iff hm p).mpr (Or.inl hpv)
      apply Fin.ext
      rw [sharpBoundFailureWord_val]
      exact hrep
    · have hpv := congrArg Fin.val hp
      have hrep : sharpBoundFailureWordValue hm p = m - 1 :=
        (sharpBoundFailureWordValue_eq_repeat_iff hm p).mpr
          (Or.inr (Or.inr ⟨hm4, hpv⟩))
      apply Fin.ext
      rw [sharpBoundFailureWord_val]
      exact hrep

/-- Every nondoubled letter has exactly one physical position in the literal
failure word. -/
theorem sharpBoundFailureWord_filter_unique {m : ℕ}
    (hm : 3 ≤ m) (hm4 : 4 ≤ m)
    (j : Fin (twoWindowLength m - 1)) (hj : j.val ≠ m - 1) :
    (Finset.univ.filter fun p : Fin (twoWindowLength m) =>
      sharpBoundFailureWord hm p = j) =
      {sharpBoundFailureUniquePosition hm j} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hp
    have hpval := congrArg Fin.val hp
    rw [sharpBoundFailureWord_val] at hpval
    have hne : sharpBoundFailureWordValue hm p ≠ m - 1 := by
      intro hrep
      omega
    have hp1 : p.val ≠ m - 2 := by
      intro h
      exact hne ((sharpBoundFailureWordValue_eq_repeat_iff hm p).mpr
        (Or.inl h))
    have hp2 : p.val ≠ m := by
      intro h
      exact hne ((sharpBoundFailureWordValue_eq_repeat_iff hm p).mpr
        (Or.inr (Or.inr ⟨hm4, h⟩)))
    have hqval := sharpBoundFailureWord_uniquePosition hm j hj
    rw [sharpBoundFailureWord_val] at hqval
    exact sharpBoundFailureWordValue_injective_away_repeat hm hm4
      hp1 hp2 (hpval.trans hqval.symm)
  · have hqval := sharpBoundFailureWord_uniquePosition hm j hj
    rw [sharpBoundFailureWord_val] at hqval
    intro hp
    subst p
    refine Fin.ext ?_
    exact hqval

/-- The small endpoint `m=3` is evaluated literally; its two repeated
positions degenerate to `1` and `4`, rather than the general `m≥4` positions. -/
theorem sharpBoundFailureWord_content_three :
    content (sharpBoundFailureWord (m := 3) (by omega)) =
      singleRepeatContent (⟨2, by simp [twoWindowLength]⟩ :
        Fin (twoWindowLength 3 - 1)) := by
  funext j
  revert j
  decide

/-- For `m≥4`, the literal failure word has the manuscript's single-repeat
content vector: every letter occurs once except `m-1`, which occurs twice. -/
theorem sharpBoundFailureWord_content_four_le {m : ℕ}
    (hm : 3 ≤ m) (hm4 : 4 ≤ m) :
    content (sharpBoundFailureWord hm) =
      singleRepeatContent (⟨m - 1, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1)) := by
  funext j
  by_cases hj : j =
    (⟨m - 1, by
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega⟩ :
      Fin (twoWindowLength m - 1))
  · subst j
    rw [content, sharpBoundFailureWord_filter_repeat hm hm4,
      singleRepeatContent_self]
    refine Finset.card_pair_eq_two_iff.mpr ?_
    intro h
    have hv : m - 2 = m := congrArg Fin.val h
    omega
  · rw [content,
      sharpBoundFailureWord_filter_unique hm hm4 j
        (by
          intro hval
          exact hj (Fin.ext hval)),
      singleRepeatContent_other hj]
    rw [Finset.card_singleton]

/-- The explicit sharp-bound failure word has the intended single-repeat
content for every `m≥3`, including the degenerate `m=3` endpoint. -/
theorem sharpBoundFailureWord_content {m : ℕ} (hm : 3 ≤ m) :
    content (sharpBoundFailureWord hm) =
      singleRepeatContent (⟨m - 1, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1)) := by
  rcases Nat.lt_or_ge m 4 with hm3 | hm4
  · have hmEq : m = 3 := by omega
    subst hmEq
    exact sharpBoundFailureWord_content_three
  · exact sharpBoundFailureWord_content_four_le (by omega) hm4

/-- The manuscript's explicit strict labeling witnesses positivity of the
doubled-letter coefficient. -/
theorem sharpBoundFailure_strict_singleRepeat_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < strictWindowLabelContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨m - 1, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) := by
  unfold strictWindowLabelContentCount strictWindowLabelWords
  refine Finset.card_pos.mpr ⟨sharpBoundFailureWord hm, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨sharpBoundFailureWord_strict_labeling hm,
    fun j => by rw [sharpBoundFailureWord_content hm]⟩

/-- Transported to the literal exact-two-occurrence carrier. -/
theorem sharpBoundFailure_exactTwo_singleRepeat_pos {m : ℕ}
    (hm : 3 ≤ m) :
    0 < exactOccurrenceContentCount
      (sharpBoundPattern m (by omega)) (twoWindowStarts m)
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨m - 1, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) := by
  rw [sharpBoundFailure_exactTwo_eq_strict hm
    (singleRepeatContent (⟨m - 1, by
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega⟩ :
      Fin (twoWindowLength m - 1)))]
  exact sharpBoundFailure_strict_singleRepeat_pos hm

/-- The literal occurrence-count-two fiber inherits positivity at the
doubled manuscript letter `m-1`. -/
theorem sharpBoundFailure_occurrenceContentCount_singleRepeat_pos
    {m : ℕ} (hm : 3 ≤ m) :
    0 < occurrenceContentCount (sharpBoundPattern m (by omega))
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨m - 1, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) 2 := by
  rw [sharpBoundPattern_occurrenceContentCount_two_eq_exact hm _]
  exact sharpBoundFailure_exactTwo_singleRepeat_pos hm

/-- The literal occurrence-count-two fiber vanishes after the same content
permutation moves the double to the minimum letter. -/
theorem sharpBoundFailure_occurrenceContentCount_singleRepeat_zero_eq_zero
    {m : ℕ} (hm : 3 ≤ m) :
    occurrenceContentCount (sharpBoundPattern m (by omega))
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent (⟨0, by
        have hlen : twoWindowLength m = 2 * m - 1 := rfl
        omega⟩ :
        Fin (twoWindowLength m - 1))) 2 = 0 := by
  rw [sharpBoundPattern_occurrenceContentCount_two_eq_exact hm _]
  exact sharpBoundFailure_exactTwo_singleRepeat_zero_eq_zero hm

/-- The endpoint half of manuscript `prop:sharpbound`: the sharp-bound
pattern is not stable at host length `2m-1`. -/
theorem sharpBoundFailure_not_isStable {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsStable (sharpBoundPattern m (by omega)) := by
  intro hstable
  let repeatLetter : Fin (twoWindowLength m - 1) :=
    ⟨m - 1, by
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega⟩
  let zeroLetter : Fin (twoWindowLength m - 1) :=
    ⟨0, by
      have hlen : twoWindowLength m = 2 * m - 1 := rfl
      omega⟩
  have hd : 1 ≤ twoWindowLength m - 1 := by
    have hlen : twoWindowLength m = 2 * m - 1 := rfl
    omega
  have hsymm := hstable
    (twoWindowLength m - 1) (twoWindowLength m) 2 hd
    (singleRepeatContent repeatLetter)
    (Equiv.swap repeatLetter zeroLetter)
  change occurrenceContentCount (sharpBoundPattern m (by omega))
      (twoWindowLength m) (twoWindowLength m - 1)
      (singleRepeatContent repeatLetter) 2 =
    occurrenceContentCount (sharpBoundPattern m (by omega))
      (twoWindowLength m) (twoWindowLength m - 1)
      (permuteContent (Equiv.swap repeatLetter zeroLetter)
        (singleRepeatContent repeatLetter)) 2 at hsymm
  rw [permuteContent_swap_singleRepeatContent repeatLetter zeroLetter] at hsymm
  rw [sharpBoundFailure_occurrenceContentCount_singleRepeat_zero_eq_zero hm]
    at hsymm
  have hpos :
      0 < occurrenceContentCount (sharpBoundPattern m (by omega))
        (twoWindowLength m) (twoWindowLength m - 1)
        (singleRepeatContent repeatLetter) 2 :=
    sharpBoundFailure_occurrenceContentCount_singleRepeat_pos hm
  omega

/-- The complete manuscript endpoint of `prop:sharpbound`: short-word
occurrence distributions are symmetric for every nonempty alphabet, while
stability itself fails at the sharp length `2m-1`. -/
theorem sharpBoundPattern_prop_sharpbound {m : ℕ} (hm : 3 ≤ m) :
    (∀ d n : ℕ, 1 ≤ d → n < 2 * m - 1 →
      ∀ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (s : ℕ),
        occurrenceContentCount (sharpBoundPattern m (by omega)) n d
          (permuteContent π k) s =
        occurrenceContentCount (sharpBoundPattern m (by omega)) n d k s) ∧
    ¬ IsStable (sharpBoundPattern m (by omega)) :=
  ⟨fun _d _n hd hn k π s =>
    sharpBoundPattern_occurrenceContentCount_permute_of_lt_all
      hm hd hn π k s,
    sharpBoundFailure_not_isStable hm⟩

end

/-! ## Joint distributions and the mixed inverse -/

noncomputable def literalMixedPrescribedPolynomial {m : ℕ}
    {B : Finset (Pattern m)} (M : Finset (MixedMark B)) (n d : ℕ) :
    MvPolynomial (Fin d) ℚ := by
  classical
  exact wordSetPolynomial (Finset.univ.filter fun w : Word n d =>
    ∀ z ∈ M, OccurrenceAt z.1.1 w z.2)

theorem literalMixedPrescribedPolynomial_coefficient {m n d : ℕ}
    {B : Finset (Pattern m)} (M : Finset (MixedMark B)) (v : Fin d →₀ ℕ) :
    (literalMixedPrescribedPolynomial M n d).coeff v =
      (mixedSelectedConstraintContentCount M n d v : ℚ) := by
  classical
  rw [literalMixedPrescribedPolynomial, wordSetPolynomial_coefficient]
  simp only [mixedSelectedConstraintContentCount, wordsWithContent,
    Finset.filter_filter, and_comm]

theorem IsMixedChainFamily.literalMixedPrescribedPolynomial_eq_product
    {m n e d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (W : MixedMarkedWord B n e) (hm : 0 < m) :
    literalMixedPrescribedPolynomial W.marks n d =
      literalElementaryProduct d
        ((orderedMixedLocalFactors W).map MixedLocalFactor.length) := by
  apply MvPolynomial.ext
  intro v
  rw [literalMixedPrescribedPolynomial_coefficient, literalElementaryProduct_coefficient,
    hchain.mixedSelectedConstraintContentCount_eq_product_of_markedWord W hm]

/-- A single list of component lengths works simultaneously for every alphabet. -/
theorem mixed_prescribed_zero_or_product {m n : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (hm : 0 < m) (M : Finset (MixedMark B)) :
    (∀ d, literalMixedPrescribedPolynomial M n d = 0) ∨
      ∃ ells : List ℕ, ells.sum = n ∧ ∀ d,
        literalMixedPrescribedPolynomial M n d = literalElementaryProduct d ells := by
  classical
  by_cases h : ∃ e, ∃ w : Word n e, ∀ z ∈ M, OccurrenceAt z.1.1 w z.2
  · obtain ⟨e, w, hw⟩ := h
    let W : MixedMarkedWord B n e :=
      ⟨w, M, fun z hz => (mem_mixedOccurrenceMarks_iff B w z).mpr (hw z hz)⟩
    exact Or.inr ⟨_, orderedMixedLocalFactors_lengths_sum_eq_host W hm,
      fun _ => hchain.literalMixedPrescribedPolynomial_eq_product W hm⟩
  · left
    intro d
    have he : (Finset.univ.filter fun w : Word n d =>
        ∀ z ∈ M, OccurrenceAt z.1.1 w z.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun w hw => h ⟨d, w, (Finset.mem_filter.mp hw).2⟩
    rw [literalMixedPrescribedPolynomial, he]
    simp [wordSetPolynomial]

theorem mixed_exact_symmetry {m n d : ℕ} {B : Finset (Pattern m)}
    (hchain : IsMixedChainFamily B) (hm : 0 < m)
    (π : Equiv.Perm (Fin d)) (T : Finset (MixedMark B)) (k : Fin d → ℕ) :
    exactMixedOccurrenceContentCount B T n d (permuteContent π k) =
      exactMixedOccurrenceContentCount B T n d k := by
  classical
  by_cases hT : T ⊆ availableMixedMarks B n
  · exact hchain.exactMixedOccurrenceContentCount_permute hm π T hT k
  have hempty : ∀ l, exactMixedOccurrenceContentWords B T n d l = ∅ := by
    intro l
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    apply hT
    rw [← (Finset.mem_filter.mp hw).2.2]
    exact mixedOccurrenceMarks_subset_availableMixedMarks B w
  simp [exactMixedOccurrenceContentCount, hempty]

/-- Equation (mixedGF), in the full pattern-indexed coefficient ring. -/
theorem mixed_cluster_decomposition {m : ℕ} (B : Finset (Pattern m))
    (hm : 2 ≤ m) (d : ℕ) :
    MvPowerSeries.map
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun τ => 1 + MvPolynomial.X τ))
        (literalJointOccurrenceSeries B d) =
      Ring.inverse (1 - literalMixedE1Series B d - literalMixedClusterSeries B d) := by
  rw [← literalJointMarkedSeries_substitution]
  let a := 1 - literalMixedE1Series B d - literalMixedClusterSeries B d
  let b := literalJointMarkedSeries B d
  have h : a * b = 1 := literalJointMarkedSeries_formal_inverse B hm
  let u : (MvPowerSeries (Fin d) (MvPolynomial (PatternMember B) ℚ))ˣ :=
    ⟨a, b, h, (mul_comm b a).trans h⟩
  exact (Ring.inverse_unit u).symm

/-- Theorem 5.1 with the marked decomposition and its exact-position consequences. -/
def JointStatement : Prop :=
  ∀ (m : ℕ) (B : Finset (Pattern m)) (hm : 2 ≤ m),
    (∀ τ : PatternMember B, τ.1 (patternFirst hm) = patternFirst hm) →
    (IsJointlyStable B ↔ SatisfiesJointSingleRepeatTest B) ∧
    (SatisfiesJointSingleRepeatTest B ↔ IsMixedChainFamily B) ∧
    (IsJointlyStable B ↔ IsMixedChainFamily B) ∧
    (∀ d, MvPowerSeries.map
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun τ => 1 + MvPolynomial.X τ))
        (literalJointOccurrenceSeries B d) =
      Ring.inverse (1 - literalMixedE1Series B d - literalMixedClusterSeries B d)) ∧
    (IsMixedChainFamily B →
      (∀ (n d : ℕ) (π : Equiv.Perm (Fin d)) (T : Finset (MixedMark B)) (k : Fin d → ℕ),
        exactMixedOccurrenceContentCount B T n d (permuteContent π k) =
          exactMixedOccurrenceContentCount B T n d k) ∧
      (∀ (n : ℕ) (M : Finset (MixedMark B)),
        (∀ d, literalMixedPrescribedPolynomial M n d = 0) ∨
          ∃ ells : List ℕ, ells.sum = n ∧ ∀ d,
            literalMixedPrescribedPolynomial M n d = literalElementaryProduct d ells))

theorem sc_thm_joint : JointStatement := by
  intro m B hm hf
  exact ⟨jointlyStable_iff_satisfiesJointSingleRepeatTest B hm hf,
    satisfiesJointSingleRepeatTest_iff_mixedChainFamily B hm hf,
    jointlyStable_iff_mixedChainFamily B hm hf, mixed_cluster_decomposition B hm,
    fun h => ⟨fun _ _ => mixed_exact_symmetry h (by omega),
      fun _ => mixed_prescribed_zero_or_product h (by omega)⟩⟩

/-- Proposition 5.2 on the two literal content fibers. -/
def JointFailureStatement : Prop :=
  IsStable pattern12435 ∧ IsStable pattern13245 ∧ ¬ IsJointlyStable jointFailureFamily ∧
    (∑ w ∈ wordsWithContent 8 7 (singleRepeatContent (3 : Fin 7)),
      occurrenceCount pattern12435 w * occurrenceCount pattern13245 w) = 42 ∧
    (∑ w ∈ wordsWithContent 8 7 (singleRepeatContent (0 : Fin 7)),
      occurrenceCount pattern12435 w * occurrenceCount pattern13245 w) = 41

theorem sc_prop_jointfailure : JointFailureStatement := by
  refine ⟨(short_classification.2 _).mpr (by simp [shortStablePatterns5]),
    (short_classification.2 _).mpr (by simp [shortStablePatterns5]), ?_,
    jointFailureMarkedCoefficient_eq_fourthDoubleMoment.symm.trans
      jointFailure_fourthDouble_mixedMoment,
    jointFailureMarkedCoefficient_eq_firstDoubleMoment.symm.trans
      jointFailure_firstDouble_mixedMoment⟩
  intro h
  have he := jointSingleRepeatTest_markedCoefficient (n := 8)
    h.satisfiesJointSingleRepeatTest (by decide : 1 ≤ 7) 3 0 jointFailureMarkDegree
  exact (by decide : (42 : ℕ) ≠ 41)
    (jointFailure_fourthDouble_mixedMoment.symm.trans
      (he.trans jointFailure_firstDouble_mixedMoment))

/-! ## Two-window and finite criteria -/

/-- Each ordered pair is tested at the positive proper shifts with matching
shared comparisons. The gap predicate uses consecutive ranks of shared positions. -/
def PairCriterionStatement : Prop :=
  ∀ (m : ℕ) (B : Finset (Pattern m)) (hm : 2 ≤ m),
    (∀ τ : PatternMember B, τ.1 (patternFirst hm) = patternFirst hm) →
    (∀ τ : PatternMember B, τ.1 (patternLast hm) = patternLast hm) →
    (IsMixedChainFamily B ↔ MixedAvailableTwoWindowLocalizedChainFamily B) ∧
    (MixedAvailableTwoWindowLocalizedChainFamily B ↔ SatisfiesMixedSharedGapTestFamily B) ∧
    (IsMixedChainFamily B ↔ SatisfiesMixedSharedGapTestFamily B)

theorem sc_lem_paircriterion : PairCriterionStatement := by
  intro m B hm hf hl
  exact ⟨(mixed_pairCriterion_twoWindow_iff hm hf hl).trans
      (mixed_localizedTwoWindow_iff_gapTestFamily hm hf hl),
    (mixed_familyGapTest_allPairs_iff hm hf hl).symm,
    mixed_chainFamily_iff_sharedGapTestFamily hm hf hl⟩

/-- Every full-support one-double fiber has degree exactly d+1. -/
theorem repeat_fiber_empty {n d : ℕ} (a : Fin d) (hn : n ≠ d + 1) :
    wordsWithContent n d (singleRepeatContent a) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hw' : ∀ j, content w j = singleRepeatContent a j :=
    (Finset.mem_filter.mp hw).2
  apply hn
  rw [← word_content_total w]
  have he : ∀ j, content w j = 1 + if j = a then 1 else 0 := by
    intro j
    rw [hw', singleRepeatContent]
    split <;> rfl
  simp only [he, Finset.sum_add_distrib]
  simp

/-- The bounded test with the host length fixed by the content. -/
def FiniteRepeat {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 2 * m - 2 → ∀ (a b : Fin d) (s : ℕ),
    occurrenceContentCount σ (d + 1) d (singleRepeatContent a) s =
      occurrenceContentCount σ (d + 1) d (singleRepeatContent b) s

def FiniteJointRepeat {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 2 * m - 2 → ∀ (a b : Fin d) (c : PatternMember B → ℕ),
    jointOccurrenceContentCount B (d + 1) d (singleRepeatContent a) c =
      jointOccurrenceContentCount B (d + 1) d (singleRepeatContent b) c

theorem finiteRepeat_iff_through {m : ℕ} (σ : Pattern m) :
    FiniteRepeat σ ↔ SatisfiesSingleRepeatTestThrough σ (2 * m - 1) := by
  constructor
  · intro h d n s hn hd a b
    by_cases he : n = d + 1
    · subst n
      exact h d hd (by omega) a b s
    simp [occurrenceContentCount, repeat_fiber_empty a he, repeat_fiber_empty b he]
  · intro h d hd hd' a b s
    exact h d (d + 1) s (by omega) hd a b

theorem finiteJointRepeat_iff_through {m : ℕ} (B : Finset (Pattern m)) :
    FiniteJointRepeat B ↔ SatisfiesJointSingleRepeatTestThrough B (2 * m - 1) := by
  constructor
  · intro h d n hn hd a b c
    by_cases he : n = d + 1
    · subst n
      exact h d hd (by omega) a b c
    simp [jointOccurrenceContentCount, repeat_fiber_empty a he, repeat_fiber_empty b he]
  · intro h d hd hd' a b c
    exact h d (d + 1) (by omega) hd a b c

/-- The two branches record the actual endpoint values before normalization. -/
def SingleStructuralTest {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) : Prop :=
  (σ (patternFirst hm) = patternFirst hm ∧ σ (patternLast hm) = patternLast hm ∧
    SatisfiesMixedSharedGapTestFamily {σ}) ∨
  (σ (patternFirst hm) = patternLast hm ∧ σ (patternLast hm) = patternFirst hm ∧
    SatisfiesMixedSharedGapTestFamily {complementPattern σ})

theorem oriented_self_gaps {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hf : σ (patternFirst hm) = patternFirst hm)
    (hl : σ (patternLast hm) = patternLast hm) :
    IsChainPattern σ ↔ SatisfiesMixedSharedGapTestFamily {σ} := by
  refine (singleton_mixedChainFamily_iff σ).symm.trans
    (mixed_chainFamily_iff_sharedGapTestFamily hm ?_ ?_)
  · intro τ
    rw [Finset.mem_singleton.mp τ.2]
    exact hf
  · intro τ
    rw [Finset.mem_singleton.mp τ.2]
    exact hl

theorem reversed_self_gaps {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m)
    (hf : σ (patternFirst hm) = patternLast hm)
    (hl : σ (patternLast hm) = patternFirst hm) :
    IsChainPattern σ ↔ SatisfiesMixedSharedGapTestFamily {complementPattern σ} := by
  refine (isChainPattern_complement_iff σ).symm.trans
    (oriented_self_gaps _ hm
      (complementPattern_first_eq_first_of_reversed_endpoints σ hm hf) ?_)
  rw [complementPattern_apply, hl]
  apply Fin.ext
  simp [patternFirst, patternLast]

theorem single_finite_iff {m : ℕ} (σ : Pattern m) (hm : 2 ≤ m) :
    (IsStable σ ↔ FiniteRepeat σ) ∧
    (IsStable σ ↔ SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) ∧
    (IsStable σ ↔ SingleStructuralTest σ hm) := by
  have ht : IsStable σ ↔ SatisfiesSingleRepeatTestThrough σ (2 * m - 1) :=
    ⟨fun h d n s _ => h.satisfiesSingleRepeatTest d n s,
      fun h => IsChainPattern.isStable
        (isChainPattern_of_boundedSingleRepeatTestThrough σ hm h) (by omega)⟩
  refine ⟨ht.trans (finiteRepeat_iff_through σ).symm, ht, ?_⟩
  constructor
  · intro h
    have hc : IsChainPattern σ := isChainPattern_of_boundedSingleRepeatTestThrough σ hm (ht.mp h)
    rcases endpoint_orientation_of_boundedSingleRepeatTest σ hm (ht.mp h) with
      ⟨hf, hl⟩ | ⟨hf, hl⟩
    · exact Or.inl ⟨hf, hl, (oriented_self_gaps σ hm hf hl).mp hc⟩
    · exact Or.inr ⟨hf, hl, (reversed_self_gaps σ hm hf hl).mp hc⟩
  · rintro (⟨hf, hl, hg⟩ | ⟨hf, hl, hg⟩)
    · exact IsChainPattern.isStable ((oriented_self_gaps σ hm hf hl).mpr hg) (by omega)
    · exact IsChainPattern.isStable ((reversed_self_gaps σ hm hf hl).mpr hg) (by omega)

theorem family_finite_iff {m : ℕ} (B : Finset (Pattern m)) (hm : 2 ≤ m)
    (hf : ∀ τ : PatternMember B, τ.1 (patternFirst hm) = patternFirst hm) :
    (IsJointlyStable B ↔ FiniteJointRepeat B) ∧
    (IsJointlyStable B ↔ SatisfiesJointSingleRepeatTestThrough B (2 * m - 1)) ∧
    (IsJointlyStable B ↔
      (∀ τ : PatternMember B, τ.1 (patternLast hm) = patternLast hm) ∧
      SatisfiesMixedSharedGapTestFamily B) := by
  have ht : IsJointlyStable B ↔ SatisfiesJointSingleRepeatTestThrough B (2 * m - 1) :=
    ⟨fun h d n _ => h.satisfiesJointSingleRepeatTest d n,
      fun h => isJointlyStable_of_jointSingleRepeatTestThrough h hm hf⟩
  refine ⟨ht.trans (finiteJointRepeat_iff_through B).symm, ht, ?_⟩
  constructor
  · intro h
    have hl := patternLast_of_jointSingleRepeatTestThrough (ht.mp h) hm le_rfl hf
    exact ⟨hl, sharedGapTestFamily_of_jointSingleRepeatTestThrough (ht.mp h) hm hf hl⟩
  · rintro ⟨hl, hg⟩
    exact IsMixedChainFamily.isJointlyStable
      ((mixed_chainFamily_iff_sharedGapTestFamily hm hf hl).mpr hg) (by omega)

/-- Theorem 6.2 in alphabet-size, word-length and structural forms. -/
def FiniteStatement : Prop :=
  (∀ (m : ℕ) (σ : Pattern m) (hm : 2 ≤ m),
    (IsStable σ ↔ FiniteRepeat σ) ∧
    (IsStable σ ↔ SatisfiesSingleRepeatTestThrough σ (2 * m - 1)) ∧
    (IsStable σ ↔ SingleStructuralTest σ hm)) ∧
  (∀ (m : ℕ) (B : Finset (Pattern m)) (hm : 2 ≤ m),
    (∀ τ : PatternMember B, τ.1 (patternFirst hm) = patternFirst hm) →
    (IsJointlyStable B ↔ FiniteJointRepeat B) ∧
    (IsJointlyStable B ↔ SatisfiesJointSingleRepeatTestThrough B (2 * m - 1)) ∧
    (IsJointlyStable B ↔
      (∀ τ : PatternMember B, τ.1 (patternLast hm) = patternLast hm) ∧
      SatisfiesMixedSharedGapTestFamily B))

theorem sc_thm_finite : FiniteStatement :=
  ⟨fun _ => single_finite_iff, fun _ => family_finite_iff⟩

/-! ## Second moments, sharpness and the whole-paper conjunction -/

/-- Only d+1 positions are needed for the test on d letters. -/
def FiniteMoment {m : ℕ} (σ : Pattern m) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 2 * m - 2 → ∀ a b : Fin d,
    (∑ w ∈ wordsWithContent (d + 1) d (singleRepeatContent a),
      Nat.choose (occurrenceCount σ w) 2) =
    (∑ w ∈ wordsWithContent (d + 1) d (singleRepeatContent b),
      Nat.choose (occurrenceCount σ w) 2)

def FiniteFamilyMoments {m : ℕ} (B : Finset (Pattern m)) : Prop :=
  (∀ σ : PatternMember B, FiniteMoment σ.1) ∧
  (∀ σ τ : PatternMember B, σ ≠ τ →
    ∀ d, 1 ≤ d → d ≤ 2 * m - 2 → ∀ a b : Fin d,
      (∑ w ∈ wordsWithContent (d + 1) d (singleRepeatContent a),
        occurrenceCount σ.1 w * occurrenceCount τ.1 w) =
      (∑ w ∈ wordsWithContent (d + 1) d (singleRepeatContent b),
        occurrenceCount σ.1 w * occurrenceCount τ.1 w))

theorem FiniteMoment.through {m : ℕ} {σ : Pattern m} (h : FiniteMoment σ) :
    SatisfiesSecondMomentTestThrough σ (2 * m - 1) := by
  intro d n hn hd a b
  by_cases he : n = d + 1
  · subst n
    exact h d hd (by omega) a b
  simp [secondMomentContentCount, repeat_fiber_empty a he, repeat_fiber_empty b he]

theorem FiniteFamilyMoments.through {m : ℕ} {B : Finset (Pattern m)}
    (h : FiniteFamilyMoments B) :
    SatisfiesFamilySecondMomentTestsThrough B (2 * m - 1) := by
  refine ⟨fun σ => (h.1 σ).through, ?_⟩
  intro σ τ hne d n hn hd a b
  by_cases he : n = d + 1
  · subst n
    exact h.2 σ τ hne d hd (by omega) a b
  simp [mixedSecondMomentContentCount, repeat_fiber_empty a he, repeat_fiber_empty b he]

theorem secondMoment_diagonal {m n d : ℕ} {B : Finset (Pattern m)}
    (σ : PatternMember B) (k : Fin d → ℕ) :
    secondMomentContentCount σ.1 n d k =
      jointMarkedCoefficient B n d k (fun τ => if τ = σ then 2 else 0) := by
  unfold secondMomentContentCount jointMarkedCoefficient
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_eq_single_of_mem σ (Finset.mem_univ σ)]
  · simp
  · intro τ _ hne
    simp [hne]

theorem joint_moment_necessity {m : ℕ} {B : Finset (Pattern m)}
    (h : IsJointlyStable B) : FiniteFamilyMoments B := by
  constructor
  · intro σ d hd _ a b
    change secondMomentContentCount σ.1 (d + 1) d (singleRepeatContent a) =
      secondMomentContentCount σ.1 (d + 1) d (singleRepeatContent b)
    rw [secondMoment_diagonal σ, secondMoment_diagonal σ]
    exact jointSingleRepeatTest_markedCoefficient h.satisfiesJointSingleRepeatTest hd a b _
  · intro σ τ hne d hd _ a b
    change mixedSecondMomentContentCount B σ τ (d + 1) d (singleRepeatContent a) =
      mixedSecondMomentContentCount B σ τ (d + 1) d (singleRepeatContent b)
    rw [mixedSecondMomentContentCount_eq_jointMarkedCoefficient_offDiagonal σ τ hne,
      mixedSecondMomentContentCount_eq_jointMarkedCoefficient_offDiagonal σ τ hne]
    exact jointSingleRepeatTest_markedCoefficient h.satisfiesJointSingleRepeatTest hd a b _

/-- Corollary 6.3. Necessity is included for both tests. -/
def MomentsStatement : Prop :=
  (∀ (m : ℕ) (σ : Pattern m), 2 ≤ m → (IsStable σ ↔ FiniteMoment σ)) ∧
  (∀ (m : ℕ) (B : Finset (Pattern m)) (hm : 2 ≤ m),
    (∀ τ : PatternMember B, τ.1 (patternFirst hm) = patternFirst hm) →
    (IsJointlyStable B ↔ FiniteFamilyMoments B))

theorem sc_cor_moments : MomentsStatement := by
  constructor
  · intro m σ hm
    constructor
    · intro h d hd _ a b
      change secondMomentContentCount σ (d + 1) d (singleRepeatContent a) =
        secondMomentContentCount σ (d + 1) d (singleRepeatContent b)
      rw [secondMomentContentCount_eq_markedCoefficient,
        secondMomentContentCount_eq_markedCoefficient]
      exact singleRepeatTest_markedCoefficient h.satisfiesSingleRepeatTest hd a b 2
    · intro h
      exact IsChainPattern.isStable (isChainPattern_of_secondMomentTestThrough σ hm h.through) (by omega)
  · intro m B hm hf
    exact ⟨joint_moment_necessity,
      fun h => isJointlyStable_of_familySecondMomentTestsThrough h.through hm hf⟩

/-- Proposition 6.4. At the threshold, exactly two occurrences have positive
count with repeated letter m and zero count with repeated letter 1 (paper ranks). -/
def SharpBoundStatement : Prop :=
  ∀ (m : ℕ) (hm : 3 ≤ m),
    (∀ d n : ℕ, 1 ≤ d → n < 2 * m - 1 →
      ∀ (k : Fin d → ℕ) (π : Equiv.Perm (Fin d)) (s : ℕ),
        occurrenceContentCount (sharpBoundPattern m (by omega)) n d (permuteContent π k) s =
          occurrenceContentCount (sharpBoundPattern m (by omega)) n d k s) ∧
    ¬ IsStable (sharpBoundPattern m (by omega)) ∧
    0 < occurrenceContentCount (sharpBoundPattern m (by omega)) (2 * m - 1) (2 * m - 2)
      (singleRepeatContent ⟨m - 1, by omega⟩) 2 ∧
    occurrenceContentCount (sharpBoundPattern m (by omega)) (2 * m - 1) (2 * m - 2)
      (singleRepeatContent ⟨0, by omega⟩) 2 = 0

theorem sc_prop_sharpbound : SharpBoundStatement := by
  intro m hm
  obtain ⟨hs, hf⟩ := sharpBoundPattern_prop_sharpbound hm
  exact ⟨hs, hf, sharpBoundFailure_occurrenceContentCount_singleRepeat_pos hm,
    sharpBoundFailure_occurrenceContentCount_singleRepeat_zero_eq_zero hm⟩

universe u

/-- The complete type of SC_A1.sc_a1_main, including the universe-polymorphic
finite-poset assertion. -/
def SectionsOneToFour : Prop :=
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
    (∀ σ : Pattern 5, IsStable σ ↔ σ ∈ shortStablePatterns5)

/-- Stable chain patterns, Sections 1–6. -/
theorem sc_main :
    SectionsOneToFour.{u} ∧ JointStatement ∧ JointFailureStatement ∧
    PairCriterionStatement ∧ FiniteStatement ∧ MomentsStatement ∧ SharpBoundStatement :=
  ⟨SC_A1.sc_a1_main.{u}, sc_thm_joint, sc_prop_jointfailure, sc_lem_paircriterion,
    sc_thm_finite, sc_cor_moments, sc_prop_sharpbound⟩

end Proofs.StableChainPatterns.SC_ASM
