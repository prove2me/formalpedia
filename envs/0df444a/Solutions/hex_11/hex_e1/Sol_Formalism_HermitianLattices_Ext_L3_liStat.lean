-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.liStat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:00:04.370439+00:00
-- url     : https://prove2.me/submissions/01ded6a2-1829-46b6-a0a9-2689a2ad091c

import Definitions.hex_9c.hex_9f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RepRatioEqZero
import Definitions.hex_b3.hex_68.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LiPin
import Definitions.hex_7e.hex_a7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityRatioHolds
import Definitions.hex_7e.hex_f0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LiStatOf
import Theorems.hex_97.hex_81.Thm_Formalism_HermitianLattices_Ext_L3_liStat_of
import Theorems.hex_ab.hex_c9.Thm_Formalism_HermitianLattices_Ext_L3_liPin
import Theorems.hex_3f.hex_cd.Thm_Formalism_HermitianLattices_Ext_L3_liRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
namespace Formalism.HermitianLattices.Ext.L3
theorem _root_.solution : LIStat := liStat_of liRatio liPin
end Formalism.HermitianLattices.Ext.L3
