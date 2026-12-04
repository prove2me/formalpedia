-- Prove2me | solution 1 for GlobalTheory.T.ramificationJumpSum_mono_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:27.934302+00:00
-- url     : https://prove2.me/submissions/7329e221-414a-47f9-a317-64d9e20a08cc

import Mathlib
import Definitions.hex_1a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLe
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLeStatement
import Theorems.hex_44.hex_38.Thm_GlobalTheory_PMon_Ram_jumpSum_mono_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B C : Subgroup G), Antitone R → (∃ m, R m = ⊥) → (∀ t, A ⊓ R t ≤ C → A ⊓ R t ≤ B) → jumpSum R A B ≤ jumpSum R A C := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_mono_of_le | exact GlobalTheory.PMon.Ram.jumpSum_mono_of_le | (intros; apply GlobalTheory.PMon.Ram.jumpSum_mono_of_le <;> assumption)
end _root_.GlobalTheory.T
