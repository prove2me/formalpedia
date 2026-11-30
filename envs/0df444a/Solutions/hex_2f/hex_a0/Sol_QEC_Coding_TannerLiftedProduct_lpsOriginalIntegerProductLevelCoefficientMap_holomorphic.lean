-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProductLevelCoefficientMap_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:09:09.861185+00:00
-- url     : https://prove2.me/submissions/5cdf02bd-f872-45bd-9e5a-552abe63fb04

import Definitions.hex_27.hex_ac.Def_QEC_Coding_ExpanderCodes_LPSOriginalRationalHeckePullback
import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_29.hex_a1.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeKronecker
import Definitions.hex_74.hex_75.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralFricke
import Definitions.hex_5f.hex_86.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerLevelMorphism
import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation
import Theorems.hex_37.hex_64.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJNIntegerFractionEval_X
import Theorems.hex_2e.hex_bc.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalJN_coe
import Theorems.hex_e2.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerProductLevelCoefficientMap_X
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_22.hex_a9.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalZeroLevelPullback_coe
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
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)]
    (h4N : 4 ∣ N) (hN : 0 < N) (hp : 0 < p) :
    (lpsOriginalIntegerNormalToHolomorphic (N*p) (Nat.mul_pos hN hp)).comp
      (lpsOriginalIntegerProductLevelCoefficientMap N p h4N hN hp) =
      lpsOriginalJNIntegerFractionEval N hN := by
  apply Polynomial.ringHom_ext
  · intro z
    have hz : Polynomial.C z = (z : Polynomial ℤ) := by
      simp
    rw [hz, map_intCast, map_intCast]
  · rw [RingHom.comp_apply, lpsOriginalIntegerProductLevelCoefficientMap_X,
      lpsOriginalJNIntegerFractionEval_X]
    change (((lpsOriginalIntegerNormalZeroLevelPullback N (N*p)
      (dvd_mul_right N p) h4N hN (Nat.mul_pos hN hp)
        (lpsOriginalIntegerNormalJN N hN)).val.val)) =
      lpsOriginalJNInFractionField N hN
    exact (lpsOriginalIntegerNormalZeroLevelPullback_coe N (N*p)
      (dvd_mul_right N p) h4N hN (Nat.mul_pos hN hp)
        (lpsOriginalIntegerNormalJN N hN)).trans
      (lpsOriginalIntegerNormalJN_coe N hN)
end QEC.Coding.TannerLiftedProduct
