-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aNorm_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:38.582076+00:00
-- url     : https://prove2.me/submissions/373e9a94-c30a-4c3b-9df3-8114ec62dde7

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
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (H : ∀ v, (G v).aNorm) : (ExtA.pi G).aNorm := fun Z F hF f =>
  ⟨fun h v _ => (H v (Z v) (F v) (hF v) (f v)).1 fun η => h ⟨v, η⟩,
    fun B h y => (H y.1 (Z y.1) (F y.1) (hF y.1) (f y.1)).2 B (fun η => h ⟨y.1, η⟩) y.2⟩
end ExtA
end GlobalTheory.LocM
