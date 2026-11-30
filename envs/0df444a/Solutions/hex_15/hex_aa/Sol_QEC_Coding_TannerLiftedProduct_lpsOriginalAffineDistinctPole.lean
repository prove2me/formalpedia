-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalAffineDistinctPole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:20:53.007898+00:00
-- url     : https://prove2.me/submissions/9d19cad0-2b18-42b6-9f0c-d1e931dbd558

import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Definitions.hex_2c.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalExactStabilizer
import Theorems.hex_55.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalAffineSmallerPoleLimit
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_4e.hex_9a.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJDilated_q_limit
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
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (m k : ℕ) (hm : 0<m)
    (hk : 0<k) (hmk : m<k) (r : ℝ) :
    ¬∀ τ : ℍ, lpsOriginalJInvariant (lpsE2AffineMatrix m hm r • τ)=
      lpsOriginalJDilated k hk τ := by
  intro he
  have h0 := lpsOriginalAffineSmallerPoleLimit m k hm hmk r
  simp only [he] at h0
  have h1 := lpsOriginalJDilated_q_limit k hk
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
end QEC.Coding.TannerLiftedProduct
