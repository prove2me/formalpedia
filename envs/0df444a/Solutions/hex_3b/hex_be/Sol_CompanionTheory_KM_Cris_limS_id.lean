-- Prove2me | solution 1 for CompanionTheory.KM.Cris.limS_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:45:53.249772+00:00
-- url     : https://prove2.me/submissions/82c82564-6640-47e6-ab6d-6e40d876a7a3

import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
import Theorems.hex_69.hex_44.Thm_CompanionTheory_KM_Cris_pullMor_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison GlobalTheory.LogCris DividedPowers
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] (ρ : O →+* k)
namespace CompanionTheory.KM.Cris
theorem _root_.solution (F : B.Fn O) (j : ℕ) : (Wc.pullS l ρ (mapId F) j).lim = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (funext fun m => pullMor_id l ρ F m j (x.1 m))
end CompanionTheory.KM.Cris
