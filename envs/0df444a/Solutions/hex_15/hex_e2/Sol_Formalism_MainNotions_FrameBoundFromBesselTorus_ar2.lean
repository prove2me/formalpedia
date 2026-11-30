-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.ar2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:18.334984+00:00
-- url     : https://prove2.me/submissions/f10ca86d-1fdd-43c4-a722-ec65e902d7e2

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
theorem _root_.solution {a b c : ℝ} (hb : b ≠ 0) : a * b * c * b⁻¹ = a * c := by
  calc a * b * c * b⁻¹ = a * c * (b * b⁻¹) := by ring
    _ = a * c := by rw [mul_inv_cancel₀ hb, mul_one]
end Formalism.MainNotions.FrameBoundFromBesselTorus
