-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_restSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:37:56.021195+00:00
-- url     : https://prove2.me/submissions/44dd951f-10ea-4fe3-a4b8-4f5c00c7688a

import Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
import Definitions.hex_22.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Theorems.hex_0e.hex_8c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSExpV_of
import Theorems.hex_99.hex_a3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSU_of
import Theorems.hex_4e.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restBeta
import Theorems.hex_86.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_restGcV_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p) (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hG : RestGc p) : ea_RestSU X Y :=
  ea_restSU_of X Y (ea_restSExpV_of X (restBeta p) (th_restGcV_of X hG))
end Formalism.MainNotions.FormalGroupSystem.Pf
