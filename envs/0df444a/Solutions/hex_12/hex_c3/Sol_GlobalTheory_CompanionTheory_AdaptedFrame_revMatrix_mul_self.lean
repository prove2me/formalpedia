-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:44:27.446403+00:00
-- url     : https://prove2.me/submissions/eb30513f-110e-4860-bfb3-38519e9b1d93

import Mathlib
import Definitions.hex_72.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChange
import Theorems.hex_01.hex_da.Thm_GlobalTheory_CompanionTheory_AdaptedFrame_mul_revMatrix_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdaptedFrame
variable {Φ : Type} [Field Φ] {r : ℕ}
namespace GlobalTheory.CompanionTheory.AdaptedFrame
theorem _root_.solution : revMatrix Φ r * revMatrix Φ r = 1 := by
  ext a b
  rw [mul_revMatrix_apply]
  simp [revMatrix, Matrix.one_apply, Fin.rev_rev]
end GlobalTheory.CompanionTheory.AdaptedFrame
