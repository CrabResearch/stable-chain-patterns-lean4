# stable-chain-patterns-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Stable Consecutive Permutation Patterns on Multiset Words* (Concept DOI `10.5281/zenodo.22568329`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `StableChainPatterns.VerifyRoot`
- **Audited endpoints** (`StableChainPatterns/AxiomAudit.lean`):
  - `Proofs.StableChainPatterns.SC_ASM.sc_thm_joint`
  - `Proofs.StableChainPatterns.SC_ASM.sc_prop_jointfailure`
  - `Proofs.StableChainPatterns.SC_ASM.sc_lem_paircriterion`
  - `Proofs.StableChainPatterns.SC_ASM.sc_thm_finite`
  - `Proofs.StableChainPatterns.SC_ASM.sc_cor_moments`
  - `Proofs.StableChainPatterns.SC_ASM.sc_prop_sharpbound`
  - `Proofs.StableChainPatterns.SC_ASM.sc_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
