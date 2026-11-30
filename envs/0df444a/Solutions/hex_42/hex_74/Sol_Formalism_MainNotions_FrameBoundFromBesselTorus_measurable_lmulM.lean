-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.measurable_lmulM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:47.138973+00:00
-- url     : https://prove2.me/submissions/60fe83a4-80a6-47a0-a075-1da82f1ab573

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
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (s : Mx k r) : Measurable (lmulM (k := k) (r := r) s) := by
  have : Continuous (lmulM (k := k) (r := r) s) := by
    show Continuous fun x : Mt k r => (s * (Matrix.of x : Mx k r) : Mx k r)
    exact continuous_const.matrix_mul (continuous_id : Continuous fun x : Mt k r => x)
  exact this.measurable
end Formalism.MainNotions.FrameBoundFromBesselTorus
