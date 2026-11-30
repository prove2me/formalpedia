-- Prove2me | solution 1 for GlobalTheory.LKCx.points_nonempty_unitaryRankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:35.93608+00:00
-- url     : https://prove2.me/submissions/c0533cae-afac-4360-980b-97d92ef1540a

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Theorems.hex_68.hex_d5.Thm_GlobalTheory_LKCx_nonempty_posV_of_mark
import Theorems.hex_aa.hex_16.Thm_GlobalTheory_LKMid_Example_exPair_mark


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example
namespace GlobalTheory.LKCx
theorem _root_.solution : ∃ v, sigPosH ((ex 1 one_ne_zero).gram_herm v) = 1 ∧
    ∀ x t hx Kf K', Nonempty (Pts (ex 1 one_ne_zero) v exPair.β x t hx Kf K') := by
  obtain ⟨μ, hμ⟩ := exPair_mark
  obtain ⟨v, hv, ⟨z⟩⟩ := nonempty_posV_of_mark _ μ hμ
  exact ⟨v, hv, fun x t hx Kf K' => ⟨Quot.mk _ (1, z)⟩⟩
end GlobalTheory.LKCx
