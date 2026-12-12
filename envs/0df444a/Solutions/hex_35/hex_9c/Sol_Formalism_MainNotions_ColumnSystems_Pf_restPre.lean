-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:02.995832+00:00
-- url     : https://prove2.me/submissions/be8bf86f-c10d-45a1-b14e-6e28a001cbca

import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Theorems.hex_b7.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_preAt_of
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_6f.hex_12.Thm_Formalism_MainNotions_ColumnSystems_Pf_restRoom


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
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : RestPre := TransportedAlt.mono (fun _ _ _ _ _ _ _ _ _ _ h => preAt_of h) restRoom
end Formalism.MainNotions.ColumnSystems.Pf
