-- Prove2me | solution 1 for GlobalTheory.PinchPoints.spec_nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:43.293803+00:00
-- url     : https://prove2.me/submissions/987aea17-5df9-44e4-8cef-7c0c458629d2

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.PinchPoints
namespace GlobalTheory.PinchPoints
theorem _root_.solution (R : CommRingCat.{0}) : Nonempty (Spec R) ↔ Nontrivial R := by
  rw [← not_isEmpty_iff, ← not_subsingleton_iff_nontrivial]
  exact not_congr (PrimeSpectrum.isEmpty_iff_subsingleton (R := R))
end GlobalTheory.PinchPoints
