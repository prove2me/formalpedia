-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfIntPR.w_im_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:22:28.37706+00:00
-- url     : https://prove2.me/submissions/35c52de4-f59b-497c-ba25-43b2ac9c11eb

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
theorem solution (z : ℍ) : (-1 / (z : ℂ)).im ≤ z.im⁻¹ := by
  have him : 0 < (z : ℂ).im := z.im_pos
  have hsq : (z : ℂ).im ^ 2 ≤ Complex.normSq (z : ℂ) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z : ℂ).re]
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  calc
    (z : ℂ).im / Complex.normSq (z : ℂ) ≤ (z : ℂ).im / (z : ℂ).im ^ 2 :=
      div_le_div_of_nonneg_left him.le (sq_pos_of_pos him) hsq
    _ = (z : ℂ).im⁻¹ := by field_simp
