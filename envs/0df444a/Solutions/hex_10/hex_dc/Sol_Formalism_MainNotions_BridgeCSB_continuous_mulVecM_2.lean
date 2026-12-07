-- Prove2me | solution 2 for Formalism.MainNotions.BridgeCSB.continuous_mulVecM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:34.257756+00:00
-- url     : https://prove2.me/submissions/4f956207-31e1-4909-b9da-5a715a43a286

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
theorem solution (v : Fin (2 * r + k + 1) → ℂ) : Continuous fun x : Mt k r => Matrix.of x *ᵥ v := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
