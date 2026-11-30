-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.second_lemma_place_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:05:54.602523+00:00
-- url     : https://prove2.me/submissions/b30a0965-9aef-4824-9bd3-f779295c84e5

import Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
import Definitions.hex_22.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSU
import Theorems.hex_d7.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_A2U
import Theorems.hex_4e.hex_45.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brClass
import Theorems.hex_a8.hex_36.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brNum
import Theorems.hex_8f.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_restNorm_of_place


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hG : RestGc p) (hJ : ea_BrJet X) : PlacewiseLowerBoundEvenShift X Y D :=
  fun hA v j hj =>
    ea_A2U D Y (nm_restNorm_of_place Y v) (ea_restSU X Y hG) hJ (ea_brClass X) (ea_brNum X) hA v j hj
end Formalism.MainNotions.FormalGroupSystem.Pf
