-- Prove2me | solution 1 for GlobalTheory.T.injective_resolution_lift_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:17:59.378422+00:00
-- url     : https://prove2.me/submissions/5795f0ab-cd28-4851-a106-57ac8a427937

import Mathlib
import Definitions.hex_60.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveResolutionLiftPushforward
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_ba.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveResolutionLiftPushforwardStatement
import Theorems.hex_82.hex_69.Thm_GlobalTheory_CompanionTheory_CechLift_exists_injectiveSequence_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) {G : AbSheaf Y} {G' : AbSheaf X}
    (φ : G ⟶ (push f).obj G'), ∃ α : injectiveSequence G ⟶ (injectiveSequence G').map (push f), α.τ₁ = φ := by
  first | exact @GlobalTheory.CompanionTheory.CechLift.exists_injectiveSequence_lift | exact GlobalTheory.CompanionTheory.CechLift.exists_injectiveSequence_lift | (intros; apply GlobalTheory.CompanionTheory.CechLift.exists_injectiveSequence_lift <;> assumption)
end _root_.GlobalTheory.T
