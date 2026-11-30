-- Prove2me | Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:56:34.988533+00:00
-- url     : https://prove2.me/theorems/96ccbaf8-fb51-4280-925b-a47cea1f6bb7
-- title:
--   Monomial Mem Ge
-- statement:
--   Definitions and structural lemmas for Monomial Mem Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
def Ge (w : σ → ℕ) (d : ℕ) : Submodule K (MvPolynomial σ K) where
  carrier := {F | ∀ m, Finsupp.weight w m < d → coeff m F = 0}
  add_mem' := by
    intro F G hF hG
    rw [Set.mem_setOf_eq] at hF hG ⊢
    intro m hm
    rw [coeff_add, hF m hm, hG m hm, add_zero]
  zero_mem' := by
    rw [Set.mem_setOf_eq]
    intro m _
    rw [coeff_zero]
  smul_mem' := by
    intro c F hF
    rw [Set.mem_setOf_eq] at hF ⊢
    intro m hm
    rw [coeff_smul, hF m hm, smul_zero]
def sc (w : σ → ℕ) (c : K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v => C (c ^ w v) * X v
end PI.HwFix.UnitaryGroupMassFormula


