-- Prove2me | solution 1 for CompanionTheory.D.LK.low_K_type_multiplicity_one_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:04:25.181406+00:00
-- url     : https://prove2.me/submissions/d48d9649-70d2-42a8-99a9-54ce808a316b

import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_b1.hex_77.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DiscreteSeriesUnitary
import Definitions.hex_cf.hex_a7.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_Bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.LK
namespace CompanionTheory.D.LK
theorem _root_.solution (h : LowKMultOneP) : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne := h
end CompanionTheory.D.LK
