-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.second_lemma_place_of_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:41:12.330353+00:00
-- url     : https://prove2.me/submissions/46d1be88-a8e7-40c5-96dd-3ddd7563fd4a

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_e9.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_low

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
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hS : ea_RestSU X Y) (hK : SeriesGaussValuationSecond X) : PlacewiseLowerBoundEvenShift X Y D :=
  fun hA v j hj => ea_low D Y hS hA v j (fun I => X.PIv j I v) _ (hK v j hj)
end Formalism.MainNotions.FormalGroupSystem.Pf
