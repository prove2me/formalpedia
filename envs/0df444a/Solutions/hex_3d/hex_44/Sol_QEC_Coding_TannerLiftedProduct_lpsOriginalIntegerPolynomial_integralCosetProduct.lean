-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerPolynomial_integralCosetProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:45:56.725534+00:00
-- url     : https://prove2.me/submissions/e9e07817-5896-41da-9580-dbea0ba9c603

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_7b.hex_64.Def_QEC_Coding_ExpanderCodes_LPSOriginalCosetCuspSeries
import Definitions.hex_10.hex_e3.Def_QEC_Coding_ExpanderCodes_LPSOriginalAnalyticCuspLocalization
import Definitions.hex_5f.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalCoprimeModularReduction
import Theorems.hex_9d.hex_73.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerPolynomial_actualCosetTaylorProduct
import Theorems.hex_73.hex_81.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCosetIntegralCuspSeries_complex
import Theorems.hex_df.hex_c8.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegralLevelCoefficientEval_complex
import Theorems.hex_bf.hex_ba.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegralCuspComplexMap_injective
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] lpsOriginalLevelPhaseResidue_field
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 0 < N) :
    letI := Fintype.ofFinite (LPSOriginalCuspIndex N)
    (lpsOriginalIntegerPolynomial N hN).map
      (lpsOriginalIntegralLevelCoefficientEval N hN) =
      ∏ x : LPSOriginalCuspIndex N,
        (Polynomial.X - Polynomial.C (lpsOriginalCosetIntegralCuspSeries N hN x)) := by
  classical
  let := Fintype.ofFinite (LPSOriginalCuspIndex N)
  apply Polynomial.map_injective
    (lpsOriginalCuspCoefficientMap (lpsOriginalLevelPhaseRing N).val.toRingHom)
    (lpsOriginalIntegralCuspComplexMap_injective N)
  rw [Polynomial.map_map,lpsOriginalIntegralLevelCoefficientEval_complex,
    ← Polynomial.map_map,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    lpsOriginalCosetIntegralCuspSeries_complex]
  exact lpsOriginalIntegerPolynomial_actualCosetTaylorProduct N hN
end QEC.Coding.TannerLiftedProduct
