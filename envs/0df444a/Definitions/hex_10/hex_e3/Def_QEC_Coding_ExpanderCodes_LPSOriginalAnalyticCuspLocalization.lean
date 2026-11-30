-- Prove2me | Definitions.hex_10.hex_e3.Def_QEC_Coding_ExpanderCodes_LPSOriginalAnalyticCuspLocalization
-- name    : QEC_Coding_ExpanderCodes_LPSOriginalAnalyticCuspLocalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T01:23:33.581628+00:00
-- url     : https://prove2.me/theorems/10e3bd02-f0f6-4202-bf92-11373290041e
-- title:
--   LPSOriginal Analytic Cusp Localization
-- statement:
--   Definitions and structural lemmas for LPSOriginal Analytic Cusp Localization, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalAnalyticCuspLocalization.lean

import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Definitions.hex_2f.hex_db.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspSeriesReduction
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_35.hex_3c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalClearedAffineCusp_analytic
import Theorems.hex_af.hex_0c.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalTaylorSeries_qpow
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
namespace QEC.Coding.TannerLiftedProduct
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
abbrev lpsOriginalAnalyticCuspLaurentParameter : lpsOriginalCuspAnalyticSubring :=
  ⟨fun q : ℂ=>q,analyticAt_id⟩
abbrev lpsOriginalAnalyticCuspLaurentRing : Type :=
  Localization.Away lpsOriginalAnalyticCuspLaurentParameter
abbrev lpsOriginalComplexCuspLaurentRing : Type :=
  Localization.Away (PowerSeries.X : PowerSeries ℂ)
lemma lpsOriginalAnalyticCuspLaurentParameter_taylor :
    lpsOriginalCuspTaylorRingHom lpsOriginalAnalyticCuspLaurentParameter=
      PowerSeries.X := by
  change lpsOriginalTaylorSeries (fun q : ℂ=>q)=PowerSeries.X
  simpa only [pow_one] using lpsOriginalTaylorSeries_qpow 1
def lpsOriginalAnalyticCuspLocalizedTaylor :
    lpsOriginalAnalyticCuspLaurentRing →+* lpsOriginalComplexCuspLaurentRing :=
  IsLocalization.Away.lift lpsOriginalAnalyticCuspLaurentParameter
    (g:=(algebraMap (PowerSeries ℂ) lpsOriginalComplexCuspLaurentRing).comp
      lpsOriginalCuspTaylorRingHom)
    (by
      change IsUnit (algebraMap (PowerSeries ℂ) lpsOriginalComplexCuspLaurentRing
        (lpsOriginalCuspTaylorRingHom lpsOriginalAnalyticCuspLaurentParameter))
      rw [lpsOriginalAnalyticCuspLaurentParameter_taylor]
      exact IsLocalization.Away.algebraMap_isUnit PowerSeries.X)
def lpsOriginalAnalyticCuspLocalizedNomeEval (τ : ℍ) :
    lpsOriginalAnalyticCuspLaurentRing →+* ℂ :=
  IsLocalization.Away.lift lpsOriginalAnalyticCuspLaurentParameter
    (g:=lpsOriginalCuspEvaluateRingHom (Function.Periodic.qParam 1 (τ:ℂ)))
    (by
      change IsUnit (Function.Periodic.qParam 1 (τ:ℂ))
      exact isUnit_iff_ne_zero.mpr (Function.Periodic.qParam_ne_zero _))
def lpsOriginalAnalyticClearedAffineBranch (m : ℕ) (hm : 0<m) (r : ℚ) :
    lpsOriginalCuspAnalyticSubring :=
  ⟨lpsOriginalClearedAffineCusp m m r,
    lpsOriginalClearedAffineCusp_analytic m m hm.ne' r⟩
def lpsOriginalAnalyticCuspAffineBranch (m : ℕ) (hm : 0<m) (r : ℚ) :
    lpsOriginalAnalyticCuspLaurentRing :=
  (IsLocalization.Away.invSelf (S:=lpsOriginalAnalyticCuspLaurentRing)
      lpsOriginalAnalyticCuspLaurentParameter)^m *
    algebraMap lpsOriginalCuspAnalyticSubring lpsOriginalAnalyticCuspLaurentRing
      (lpsOriginalAnalyticClearedAffineBranch m hm r)
end
end QEC.Coding.TannerLiftedProduct


