-- Prove2me | solution 1 for GlobalTheory.T.log_ncard_unitBall_le_of_independent_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:30.474753+00:00
-- url     : https://prove2.me/submissions/9c2caf82-ff40-49f7-929b-7d7e8ed7a205

import Mathlib
import Definitions.hex_27.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNcardUnitBallLeOfIndependentLevelBound
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_e3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNcardUnitBallLeOfIndependentLevelBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → (B 1).Finite → ∀ (q : ℕ) (T : ℝ), 3 ≤ q → 0 ≤ T → (∀ (r : ℕ) (e : Fin r → G) (n : Fin r → ℕ), LinearIndependent ℤ e → (∀ j, e j ∈ B ((2 / q : ℝ) ^ n j)) → ((∑ j, (n j + 1) : ℕ) : ℝ) ≤ T) → Real.log ((B 1).ncard : ℝ) ≤ Real.log q * T := by
  first | exact @GlobalTheory.VolBr.log_ncard_unit_ball_le_of_indep_bound | exact GlobalTheory.VolBr.log_ncard_unit_ball_le_of_indep_bound | (intros; apply GlobalTheory.VolBr.log_ncard_unit_ball_le_of_indep_bound <;> assumption)
end _root_.GlobalTheory.T
