-- Prove2me | solution 1 for GlobalTheory.LocM.LocB.vthF_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:31.881394+00:00
-- url     : https://prove2.me/submissions/ac966800-b62f-406f-8c7a-84090adab1ad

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)
namespace GlobalTheory.LocM
namespace LocB
theorem _root_.solution : (LocB.pi B α hα).VthF ↔ ∀ v, (B v).VthF := by
  constructor
  · intro H v y
    obtain rfl := hα v
    exact H ⟨v, y⟩
  · rintro H ⟨v, y⟩
    obtain rfl := hα v
    exact H v y
end LocB
end GlobalTheory.LocM
