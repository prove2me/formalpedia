-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalFilled_cusp_cusp_analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:23:40.540558+00:00
-- url     : https://prove2.me/submissions/7279c57a-a6ce-427e-ab8d-3a51b5e371eb

import Definitions.hex_33.hex_2e.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledCharts
import Definitions.hex_d1.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Definitions.hex_ff.hex_d4.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledAnalytic
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_dc.hex_29.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspRepresentative_orbit
import Theorems.hex_56.hex_b0.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFilledCuspPartialEquiv_sources_disjoint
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
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular
noncomputable section
open scoped Classical
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) [NeZero N]
    (c d : CuspOrbits (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))
    (z : ℂ) (hz : letI := lpsOriginalFilledTopology N
      z∈((lpsOriginalFilledCuspChart N c).symm.trans
        (lpsOriginalFilledCuspChart N d)).source) :
    letI := lpsOriginalFilledTopology N
    AnalyticAt ℂ ((lpsOriginalFilledCuspChart N c).symm.trans
      (lpsOriginalFilledCuspChart N d)) z := by
  let := lpsOriginalFilledTopology N
  by_cases hcd : c=d
  · subst d
    apply analyticAt_id.congr
    have hn : ∀ᶠ w in 𝓝 z, w∈(lpsOriginalFilledCuspChart N c).target :=
      (lpsOriginalFilledCuspChart N c).open_target.mem_nhds hz.1
    filter_upwards [hn] with w hw
    exact ((lpsOriginalFilledCuspChart N c).right_inv hw).symm
  · have hd := lpsOriginalFilledCuspPartialEquiv_sources_disjoint N
      (lpsOriginalCuspRepresentative N c) (lpsOriginalCuspRepresentative N d)
      (by simpa only [lpsOriginalCuspRepresentative_orbit] using hcd)
    exact False.elim (Set.disjoint_left.mp hd
      ((lpsOriginalFilledCuspChart N c).map_target hz.1) hz.2)
end QEC.Coding.TannerLiftedProduct
