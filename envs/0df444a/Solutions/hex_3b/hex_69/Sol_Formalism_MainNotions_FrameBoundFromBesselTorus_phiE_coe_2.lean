-- Prove2me | solution 2 for Formalism.MainNotions.FrameBoundFromBesselTorus.phiE_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:34.571067+00:00
-- url     : https://prove2.me/submissions/5e341254-9521-45a0-9e22-a29dc6fd05f2

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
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
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
theorem solution (hκ : 0 < κ) (hτ : 0 < τ) : ⇑(phiE (k := k) (r := r) hκ hτ) = phiP k r κ τ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
