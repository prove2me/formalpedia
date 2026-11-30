-- Prove2me | solution 1 for Formalism.DimensionVariation.weightSize6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:25:53.451521+00:00
-- url     : https://prove2.me/submissions/7874ee56-21b1-47e2-b515-37cebe47274b

import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_77.hex_2a.Def_Formalism_ThetaSupremumBounds_FinalJ
import Definitions.hex_58.hex_22.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_GlobalBoundRefinements
import Definitions.hex_4e.hex_3c.Def_Formalism_ThetaSupremumBounds_DivIneqRecordTwoConst6
import Theorems.hex_27.hex_58.Thm_Formalism_DimensionVariation_weight_size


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
theorem _root_.solution : WeightSize6 := weight_size
end Formalism.DimensionVariation
