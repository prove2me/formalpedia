-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsLog_pointOf_le_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:27.472481+00:00
-- url     : https://prove2.me/submissions/d3c7bb02-7d3d-4363-a953-50e1cbabc52e

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNorm
import Theorems.hex_eb.hex_11.Thm_P2M_GroundTheory_Heights__Heights_fsLog_le_a8984c2e2088


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton
theorem _root_.solution : ∀ (n : ℕ) (h : HermNorm n) (u : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)), y ≠ 0 →
  ∑ j, u j * h.pointOf y j ≠ 0 → fsLog h u (h.pointOf y) ≤ Real.log (h.norm u) :=
  fun _ h _ _ _ hne => fsLog_le h hne
end GlobalTheory.CompanionTheory.Ar.Short.Crofton
