-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pHTc_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:24.515587+00:00
-- url     : https://prove2.me/submissions/ecdd5c19-d003-429c-9e35-b9c197ca1f94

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
theorem _root_.solution (H : ∀ v, (G v).pHTc) : (ExtA.pi G).pHTc := fun n hn Z' hZ =>
  ⟨fun l hl => ⟨fun v => ((H v n hn (Z' v) (hZ v)).1 l hl).1, fun v => ((H v n hn (Z' v) (hZ v)).1 l hl).2⟩,
    fun y => (H y.1 n hn (Z' y.1) (hZ y.1)).2.1 y.2, fun v => (H v n hn (Z' v) (hZ v)).2.2⟩
end ExtA
end GlobalTheory.LocM
