-- Prove2me | Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
-- name    : StableMatching_Lattice_Lattice
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:51:16.066559+00:00
-- url     : https://prove2.me/theorems/53e1cfa3-ca9f-5c67-bc24-cb713e604280
-- title:
--   Meet and join of stable matchings
-- statement:
--   Proves the greatest-lower-bound and least-upper-bound properties of the pointwise stability constructions, and defines the lattice instance. Meet gives each man the better partner and join the worse one. The partner formulas make these operations available to downstream proofs.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Lattice.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Lattice.lean#L7-L38, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Lattice.lean#L40-L61, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Lattice.lean#L63-L120, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Lattice.lean#L122-L125
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

theorem menBetter_isGLB
    {smp : SMP n}
    (M₁ M₂ : StableMatching smp) :
    IsGLB {M₁, M₂} (menBetter M₁ M₂) := by
  have h_better1 := menBetterPartner_is_better_or_equal_first M₁ M₂
  have h_better2 := menBetterPartner_is_better_or_equal_second M₁ M₂
  constructor
  .
    intro M hM m
    cases hM with
    | inl hM₁ =>
      rw [hM₁]
      exact h_better1 m
    | inr hM₂ =>
      rw [hM₂]
      exact h_better2 m
  .
    intro M hM m
    simp at hM
    -- menBetterのeigherを使う
    have eigher := menBetterPartner_eq_first_or_second M₁ M₂ m
    cases eigher with
    | inl h_eq =>
      have left := hM.left m
      change M.matching.partnerOfMan m ≼[m] menBetterPartner M₁ M₂ m
      rw [h_eq]
      exact left
    | inr h_eq =>
      have right := hM.right m
      change M.matching.partnerOfMan m ≼[m] menBetterPartner M₁ M₂ m
      rw [h_eq]
      exact right

theorem menWorse_isLUB
    {smp : SMP n}
    (M₁ M₂ : StableMatching smp) :
    IsLUB {M₁, M₂} (womenBetter M₁ M₂) := by
  constructor
  · intro M hM m
    cases hM with
    | inl hM₁ =>
      rw [hM₁, womenBetterMatching_partnerOfMan]
      exact menWorsePartner_is_worse_or_equal_first M₁ M₂ m
    | inr hM₂ =>
      rw [hM₂, womenBetterMatching_partnerOfMan]
      exact menWorsePartner_is_worse_or_equal_second M₁ M₂ m
  · intro M hM m
    simp at hM
    rw [womenBetterMatching_partnerOfMan]
    unfold menWorsePartner
    by_cases h : M₁.matching.partnerOfMan m ≺[m] M₂.matching.partnerOfMan m
    · simp [h]
      exact hM.right m
    · simp [h]
      exact hM.left m

instance stableMatchingLattice : Lattice (StableMatching smp) := by
  let partialOrder : PartialOrder (StableMatching smp) := inferInstance
  let supSemilattice : SemilatticeSup (StableMatching smp) :=
    { toPartialOrder := partialOrder
      sup := womenBetter
      le_sup_left := by
        intro M₁ M₂
        apply (menWorse_isLUB M₁ M₂).left
        simp
      le_sup_right := by
        intro M₁ M₂
        apply (menWorse_isLUB M₁ M₂).left
        simp
      sup_le := by
        intro M₁ M₂ M h₁ h₂
        apply (menWorse_isLUB M₁ M₂).right
        intro M' hM' m
        cases hM' with
        | inl hM₁ =>
          rw [hM₁]
          exact h₁ m
        | inr hM₂ =>
          rw [hM₂]
          exact h₂ m
      }
  let infSemiLattice : SemilatticeInf (StableMatching smp) :=
    { inf := menBetter
      inf_le_left := by
        intro M₁ M₂
        apply (menBetter_isGLB M₁ M₂).left
        simp
      inf_le_right := by
        intro M₁ M₂
        apply (menBetter_isGLB M₁ M₂).left
        simp
      le_inf := by
        intro M₁ M₂ M h₁ h₂
        apply (menBetter_isGLB M₂ M).right
        intro M' hM' m
        cases hM' with
        | inl hM₁ =>
          rw [hM₁]
          exact h₁ m
        | inr hM₂ =>
          rw [hM₂]
          exact h₂ m
    }
  exact
    {
      sup := womenBetter
      inf := menBetter
      le_sup_left := supSemilattice.le_sup_left
      le_sup_right := supSemilattice.le_sup_right
      sup_le := supSemilattice.sup_le
      inf_le_left := infSemiLattice.inf_le_left
      inf_le_right := infSemiLattice.inf_le_right
      le_inf := infSemiLattice.le_inf
    }

@[simp]
theorem inf_eq_menBetter
    (M₁ M₂ : StableMatching smp) :
    M₁ ⊓ M₂ = menBetter M₁ M₂ := rfl

@[simp]
theorem sup_eq_womenBetter
    (M₁ M₂ : StableMatching smp) :
    M₁ ⊔ M₂ = womenBetter M₁ M₂ := rfl

@[simp]
theorem inf_partnerOfMan
    (M₁ M₂ : StableMatching smp) (m : smp.Man) :
    (M₁ ⊓ M₂).matching.partnerOfMan m
      = menBetterPartner M₁ M₂ m := by
  rfl

@[simp]
theorem sup_partnerOfMan
    (M₁ M₂ : StableMatching smp) (m : smp.Man) :
    (M₁ ⊔ M₂).matching.partnerOfMan m
      = menWorsePartner M₁ M₂ m := by
  simp [womenBetterMatching_partnerOfMan]

end Lattice

end SMP

end StableMatching


