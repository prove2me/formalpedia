-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_restBU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:58.248401+00:00
-- url     : https://prove2.me/submissions/a45ce35f-c7e4-46e0-bdda-8509a47de23c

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hS : ea_RestSU X Y) (hK : ea_RestKerB X) : RestBU X Y D :=
  fun hA v j hj i hi => ea_low D Y hS hA v j (fun I => PIvS X j I (fun _ => i) v) _ (hK v j hj i hi)
end Formalism.MainNotions.FormalGroupSystem.Pf
