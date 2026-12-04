-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.bumpQ_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:49.127489+00:00
-- url     : https://prove2.me/submissions/c634e33f-e43a-4824-b728-df15e7d33d21

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (r : ℝ) (m : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ bumpQ r m := Real.smoothTransition.nonneg _
end Formalism.IndefR.Eqv.KerDiag
