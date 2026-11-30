-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:13.010295+00:00
-- url     : https://prove2.me/submissions/999e2a96-cd74-40de-b810-780e553098d0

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
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution : Continuous (fun X : Mx k r => NormedSpace.exp X) := NormedSpace.exp_continuous
end Formalism.MainNotions.FrameBoundFromBesselTorus
