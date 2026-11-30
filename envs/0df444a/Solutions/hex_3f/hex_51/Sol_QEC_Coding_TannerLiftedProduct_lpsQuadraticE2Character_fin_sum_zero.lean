-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsQuadraticE2Character_fin_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:50:15.93748+00:00
-- url     : https://prove2.me/submissions/bafee12c-944c-4296-910b-fe8520b12faa

import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
import Definitions.hex_b1.hex_11.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinCusps
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_39.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsFin_cast_finEquiv
import Theorems.hex_b5.hex_dd.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2Character_ne_one
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) [Fact q.Prime] (hq2 : q≠2) :
    (∑ r : Fin q,lpsQuadraticE2Character q (r.val:ZMod q))=0 := by
  have hs := (ZMod.finEquiv q).sum_comp (lpsQuadraticE2Character q)
  have hc := MulChar.sum_eq_zero_of_ne_one (lpsQuadraticE2Character_ne_one q hq2)
  rw [hc] at hs
  change (∑ r : Fin q,lpsQuadraticE2Character q (ZMod.finEquiv q r))=0 at hs
  simpa only [←lpsFin_cast_finEquiv] using hs
end QEC.Coding.TannerLiftedProduct
