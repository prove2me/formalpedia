-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.w_im_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:53.825425+00:00
-- url     : https://prove2.me/submissions/f2e4b0c8-cfeb-4019-a756-00ae79b3f391

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_8c.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_HalfIntPR_normSq_pos__a62d00773dab
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_CompanionTheory_HalfIntPR_im_le_norm
import Theorems.hex_b5.hex_74.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im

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
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution (z : ℍ) : (-1 / (z : ℂ)).im ≤ z.im⁻¹ := by
  have hy := z.im_pos
  have hn := im_le_norm z
  have hsq : z.im ^ 2 ≤ ‖(z : ℂ)‖ ^ 2 := by gcongr
  rw [w_im, inv_eq_one_div, div_le_div_iff₀ (normSq_pos' z) hy]
  nlinarith
end GlobalTheory.CompanionTheory.HalfIntPR
