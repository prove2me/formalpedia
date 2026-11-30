-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.ar1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:05.632407+00:00
-- url     : https://prove2.me/submissions/3b4c302b-5a71-40a3-917a-4f22ebdf6c70

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ * (a * c) * b = c := by
  rw [mul_inv]
  calc a⁻¹ * b⁻¹ * (a * c) * b = (a⁻¹ * a) * (b⁻¹ * b) * c := by ring
    _ = c := by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]; ring
end Formalism.MainNotions.FrameBoundFromBesselTorus
