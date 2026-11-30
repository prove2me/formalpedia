-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.sc_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:01.170041+00:00
-- url     : https://prove2.me/submissions/7ce189ae-a823-4ebc-81c1-c30db9e2d951

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_d4.hex_7f.Thm_PI_HwFix_UnitaryGroupMassFormula_coeff_sc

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
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution (w : σ → ℕ) (c : K) (F : MvPolynomial σ K) (N : ℕ)
    (hN : ∀ m ∈ F.support, Finsupp.weight w m < N) :
    sc w c F = ∑ k ∈ Finset.range N, c ^ k • weightedHomogeneousComponent w k F := by
  classical
  ext m
  rw [coeff_sc, coeff_sum]
  simp only [coeff_smul, coeff_weightedHomogeneousComponent, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_cases hm : m ∈ F.support
    · exact absurd (Finset.mem_range.mpr (hN m hm)) h
    · rw [notMem_support_iff.mp hm, mul_zero]
end PI.HwFix.UnitaryGroupMassFormula
