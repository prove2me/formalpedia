-- Prove2me | solution 1 for intervalIntegral_deriv_circleMap_smul_resolvent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:38:44.135478+00:00
-- url     : https://prove2.me/submissions/804ac1f3-aac2-4e9d-8f00-8cd6705649cc

import Definitions.hex_b2.hex_68.Def_Operator_Crouzeix_CircleKernel
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_0d.hex_d6.Def_Operator_Crouzeix_VonNeumann
import Definitions.hex_f3.hex_5e.Def_Operator_Crouzeix_CircleCauchy
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_03.hex_b8.Def_Operator_Crouzeix_CircleProduct
import Definitions.hex_75.hex_74.Def_Operator_Crouzeix_Palencia
import Definitions.hex_8b.hex_e8.Def_Operator_Crouzeix_CircleAuxiliary
import Definitions.hex_c6.hex_81.Def_Operator_Crouzeix_CircleSymmetrized
import Theorems.hex_c2.hex_d0.Thm_Polynomial_aeval_affineComposition
import Theorems.hex_af.hex_fe.Thm_Polynomial_eval_affineComposition
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_fb.hex_ab.Thm_normalized_circleIntegral_resolvent_eq_one
attribute [local simp] Polynomial.aeval_affineComposition
attribute [local simp] Polynomial.eval_affineComposition
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (A : E →L[ℂ] E) {R : ℝ}
    (hR : ‖A‖ < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 R) t • resolvent A (circleMap 0 R t)) =
        (2 * (Real.pi : ℂ) * I) • (1 : E →L[ℂ] E) := by
  have h := normalized_circleIntegral_resolvent_eq_one A hR
  have h2πi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero, I_ne_zero,
      or_self, not_false_eq_true]
  rw [inv_smul_eq_iff₀ h2πi] at h
  exact h
