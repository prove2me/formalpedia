-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.exists_pi_unim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:31:17.658916+00:00
-- url     : https://prove2.me/submissions/77dc661a-7494-4bf8-b389-ecc17ae993e3

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution (v : ι) (La : (L v).Unim) : ∃ La' : (Loc.pi L).Unim, La' v = La := by
  classical
  exact ⟨Function.update (β := fun w => (L w).Unim) (fun w => (L w).latStd 0) v La, Function.update_self ..⟩
end Loc
end GlobalTheory.LocM
