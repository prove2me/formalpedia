-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aOrd3_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:07.146935+00:00
-- url     : https://prove2.me/submissions/6b63f21f-911a-41e4-b070-e843d5dd3b8f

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
theorem _root_.solution (H : ∀ v, (G v).aOrd3) : (ExtA.pi G).aOrd3 := fun Z F hF et i φ h y =>
  H y.1 (Z y.1) (F y.1) (hF y.1) (et y.1) i (φ y.1) (fun y' => h ⟨y.1, y'⟩) y.2
end ExtA
end GlobalTheory.LocM
