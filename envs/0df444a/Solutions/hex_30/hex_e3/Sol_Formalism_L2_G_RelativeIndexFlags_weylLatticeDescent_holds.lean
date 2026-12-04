-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.weylLatticeDescent_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:37:27.272651+00:00
-- url     : https://prove2.me/submissions/1c5583f9-bceb-4b2a-b706-09649964b398

import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Definitions.hex_f5.hex_8e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OddDualWeyl
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Theorems.hex_2d.hex_c7.Thm_Formalism_L2_G_RelativeIndexFlags_oddFact_pf
import Theorems.hex_7c.hex_89.Thm_Formalism_L2_G_RelativeIndexFlags_weylLatticeDescent_of_integral_models


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution : WeylLatticeDescent := weylLatticeDescent_of_integral_models fun m lam _ => oddFact_pf ℤ m lam
end Formalism.L2.G.RelativeIndexFlags
