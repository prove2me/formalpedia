-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restSegCore_of_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:13.507207+00:00
-- url     : https://prove2.me/submissions/33824623-cd58-4d4c-8de9-2362db506978

import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum
import Theorems.hex_15.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_segCoreAt_of_num
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : RestNumCore) : RestSegCore :=
  TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ h => segCoreAt_of_num h) h
end Formalism.MainNotions.ColumnSystems.Pf
