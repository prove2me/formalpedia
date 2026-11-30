-- Prove2me | solution 1 for Formalism.DimensionVariation.stepDi6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:26:43.418078+00:00
-- url     : https://prove2.me/submissions/3e0aac08-0e49-4229-a8a9-2458918c113e

import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_77.hex_2a.Def_Formalism_ThetaSupremumBounds_FinalJ
import Definitions.hex_58.hex_22.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_GlobalBoundRefinements
import Definitions.hex_4e.hex_3c.Def_Formalism_ThetaSupremumBounds_DivIneqRecordTwoConst6
import Theorems.hex_17.hex_d9.Thm_Formalism_DimensionVariation_first_descent_explicit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped Real
open Formalism Formalism.DimensionVariation
open Formalism.LatticeIndexTer (ph)
namespace Formalism.DimensionVariation
theorem _root_.solution : StepDi6 := first_descent_explicit
end Formalism.DimensionVariation
