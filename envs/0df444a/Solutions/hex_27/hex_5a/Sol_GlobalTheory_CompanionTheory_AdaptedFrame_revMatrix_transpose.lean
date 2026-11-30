-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdaptedFrame.revMatrix_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:44:33.512525+00:00
-- url     : https://prove2.me/submissions/d31d5621-dad0-4a48-9e3c-5321162b9047

import Mathlib
import Definitions.hex_72.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChange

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
theorem _root_.solution : (revMatrix Φ r)ᵀ = revMatrix Φ r := by
  ext a b
  simp only [revMatrix, Matrix.transpose_apply, Matrix.of_apply]
  have : (b = Fin.rev a) ↔ (a = Fin.rev b) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [this]
end GlobalTheory.CompanionTheory.AdaptedFrame
