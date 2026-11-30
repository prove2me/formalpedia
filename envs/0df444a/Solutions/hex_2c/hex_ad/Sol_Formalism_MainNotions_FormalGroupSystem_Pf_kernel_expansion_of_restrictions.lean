-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.kernel_expansion_of_restrictions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:28.080368+00:00
-- url     : https://prove2.me/submissions/4dc2b359-6b57-41ff-8d4e-ebc4f9f77d3b

import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
import Theorems.hex_2f.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_SConcl_of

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
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X) (hA : admitted D X Y)
    (hE : RestSExp p) (hI : RestSInt p) : Conclusion1 D X Y := by
  intro v j hj La La' h1 h2 φ
  exact SConcl_of (X.std v).five_le (hA.1 p) hE hI (X.std v).two_le (X.std v).even (X.om v) Y.Kc Y.Oc Y.be _
    (hA.2.1 v j hj La La' h1 h2 φ)
end Formalism.MainNotions.FormalGroupSystem.Pf
