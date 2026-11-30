-- Prove2me | solution 1 for GlobalTheory.T.period_character_bounded_away_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:42.863838+00:00
-- url     : https://prove2.me/submissions/78e90364-5434-4a68-b758-01ae9143942d

import Mathlib
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_4c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOneStatement
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_TauPeriod_exists_ball_norm_ex_row_sub_one_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ b₀ ∈ U, ∃ r > 0, Metric.closedBall b₀ r ⊆ U ∧ ∃ δ > 0, ∀ n : Fin g → ℤ, n ≠ 0 → ∃ k : Fin g, ∀ b ∈ Metric.closedBall b₀ r, δ ≤ ‖ex n (per (τ b) (Pi.single (Sum.inl k) 1)) - 1‖ := by
  first | exact @GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge | exact GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge | (intros; apply GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge <;> assumption)
end _root_.GlobalTheory.T
