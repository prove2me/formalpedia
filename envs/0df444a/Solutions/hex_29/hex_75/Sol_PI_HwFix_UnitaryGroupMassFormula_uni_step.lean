-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.uni_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:14.100778+00:00
-- url     : https://prove2.me/submissions/118c22de-ad98-4acd-b5fb-a276acf89563

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_48.hex_14.Thm_PI_HwFix_UnitaryGroupMassFormula_mem_Ge
import Theorems.hex_ae.hex_87.Thm_PI_HwFix_UnitaryGroupMassFormula_Ge_mono
import Theorems.hex_cc.hex_ba.Thm_PI_HwFix_UnitaryGroupMassFormula_monomial_step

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
theorem _root_.solution (w : σ → ℕ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hφ : ∀ v, φ (X v) - X v ∈ Ge w (w v + 1)) (d : ℕ) (F : MvPolynomial σ K) (hF : F ∈ Ge w d) :
    φ F - F ∈ Ge w (d + 1) := by
  have key : ∀ m ∈ F.support, φ (monomial m (coeff m F)) - monomial m (coeff m F) ∈ Ge w (d + 1) := by
    intro m hm
    have hd : d ≤ Finsupp.weight w m := by
      by_contra h
      exact (mem_support_iff.mp hm) (mem_Ge.1 hF m (by omega))
    have e : monomial m (coeff m F) = coeff m F • monomial m (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (Ge_mono (by omega) (monomial_step w φ hφ m))
  have h := Submodule.sum_mem _ key
  rwa [Finset.sum_sub_distrib, ← map_sum, ← F.as_sum] at h
end PI.HwFix.UnitaryGroupMassFormula
