-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerPolynomial_normalDualRoot_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:09:13.122103+00:00
-- url     : https://prove2.me/submissions/029e14b1-b22f-4697-a5c8-2fd5f6f3d0af

import Definitions.hex_0a.hex_39.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeIntegralHeckeRelation
import Definitions.hex_c5.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussSpecialFiber
import Definitions.hex_9d.hex_37.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegralDualRelation
import Theorems.hex_a5.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerPolynomial_normalDualRoot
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
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 0 < N)
    (K : Type*) [CommRing K]
    (f : lpsOriginalIntegerNormalZeroChart N hN →+* K) :
    (lpsOriginalIntegerPolynomial N hN).eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom K)
        (f (lpsOriginalIntegerNormalJN N hN)))
      (f (lpsOriginalIntegerNormalJ N hN)) = 0 := by
  have h := congrArg f (lpsOriginalIntegerPolynomial_normalDualRoot N hN)
  have hc : f.comp (lpsOriginalIntegerFrickeCoefficientMap N hN) =
      Polynomial.eval₂RingHom (Int.castRingHom K)
        (f (lpsOriginalIntegerNormalJN N hN)) := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [lpsOriginalIntegerFrickeCoefficientMap]
    · simp [lpsOriginalIntegerFrickeCoefficientMap,lpsOriginalIntegerNormalJN]
  rw [Polynomial.hom_eval₂,map_zero,hc] at h
  exact h
end QEC.Coding.TannerLiftedProduct
