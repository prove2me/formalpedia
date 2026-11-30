-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsChi4E2Twist_coeff_qExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:24:21.370607+00:00
-- url     : https://prove2.me/submissions/8fddedbe-c5dc-4732-aeb6-a1423b14637d

import Definitions.hex_97.hex_26.Def_QEC_Coding_ExpanderCodes_LPSQuadraticEisensteinCuspGeneral
import Definitions.hex_58.hex_7a.Def_QEC_Coding_ExpanderCodes_LPSChi4Eisenstein
import Theorems.hex_b0.hex_97.Thm_QEC_Coding_TannerLiftedProduct_lpsChi4E2Twist_hasSum
import Theorems.hex_a6.hex_75.Thm_QEC_Coding_TannerLiftedProduct_lpsChi4E2Twist_isBoundedAtImInfty
import Theorems.hex_58.hex_36.Thm_QEC_Coding_TannerLiftedProduct_lpsChi4E2Twist_add_one
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_9b.hex_41.Thm_QEC_Coding_TannerLiftedProduct_lpsFunction_periodic_comp_ofComplex
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (fun z : ℍ => lpsChi4E2Twist z)) =
      -24*(ArithmeticFunction.sigma 1 n:ℂ)*lpsChi4E2Character (n:ZMod 4) := by
  have hp := lpsFunction_periodic_comp_ofComplex _ (lpsChi4E2Twist_add_one)
  have hm := lpsChi4E2Twist_mdifferentiable
  have hb := lpsChi4E2Twist_isBoundedAtImInfty
  have ha := UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num : (0:ℝ)<1) hp hm hb
  let f : C(ℍ,ℂ) := ⟨fun z => lpsChi4E2Twist z,hm.continuous⟩
  symm
  exact UpperHalfPlane.qExpansion_coeff_unique f (by norm_num : (0:ℝ)<1) ha
    (fun z => by simpa only [smul_eq_mul,f,ContinuousMap.coe_mk] using lpsChi4E2Twist_hasSum z) n
end QEC.Coding.TannerLiftedProduct
