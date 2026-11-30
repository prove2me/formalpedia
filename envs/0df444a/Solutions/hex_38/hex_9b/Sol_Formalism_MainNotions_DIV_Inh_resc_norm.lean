-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.resc_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:37:38.525044+00:00
-- url     : https://prove2.me/submissions/03d4cbf2-619d-44de-89e2-9a04a917c614

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (x : WithAbs (rescAbs K s hs)) : ‖x‖ = ‖x.ofAbs‖ ^ s := rfl
end Formalism.MainNotions.DIV.Inh
