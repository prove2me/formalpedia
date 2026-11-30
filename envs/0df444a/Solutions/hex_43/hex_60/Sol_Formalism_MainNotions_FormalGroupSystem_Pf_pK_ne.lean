-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.pK_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:04.316211+00:00
-- url     : https://prove2.me/submissions/89d24159-c6ee-408c-96e4-9094563faf94

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_2f.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pKc_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
include Y
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : (p : X.G.Kf) ≠ 0 := by
  intro h
  apply pKc_ne Y
  rw [← map_natCast (algebraMap X.G.Kf Y.Kc), h, map_zero]
end Formalism.MainNotions.FormalGroupSystem.Pf
