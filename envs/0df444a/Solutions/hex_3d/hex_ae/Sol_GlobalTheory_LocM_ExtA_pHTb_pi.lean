-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pHTb_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:21.772948+00:00
-- url     : https://prove2.me/submissions/25a1db04-7d34-40bd-bbc1-75bb2141480b

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_af.hex_90.Thm_GlobalTheory_LocM_ExtA_zz_of_isHTBlowup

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
theorem _root_.solution (HI : ∀ v, (G v).aHTI) (H : ∀ v, (G v).pHTb) : (ExtA.pi G).pHTb := fun n hn =>
  ⟨fun h hh y => (H y.1 n hn).1 (h y.1) (fun y' => hh ⟨y.1, y'⟩) y.2, fun Z' hZ =>
    ⟨ExtA.zz_of_isHTBlowup G HI hn hZ, .flag _ (ExtA.zz_of_isHTBlowup G HI hn hZ),
      fun y => ((H y.1 n hn).2 (Z' y.1) (hZ y.1)).2.2.1 y.2,
      fun v => ((H v n hn).2 (Z' v) (hZ v)).2.2.2.1,
      fun s τ v => ((H v n hn).2 (Z' v) (hZ v)).2.2.2.2.1 s τ,
      fun τ v => ((H v n hn).2 (Z' v) (hZ v)).2.2.2.2.2 τ⟩⟩
end ExtA
end GlobalTheory.LocM
