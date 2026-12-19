-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_split_is_early_stopping_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:23.102041+00:00
-- url     : https://prove2.me/submissions/2c0ded87-a467-41d7-ba78-1a0db6a2cb6d

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .earlyStopping B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧
        IsGreedyOutcome I .earlyStopping B₂ T Pstar := by
  unfold IsGreedyOutcome
  constructor
  · intro h
    induction h with
    | stop S hstop =>
        exact ⟨S, GreedyRun.stop S (fun q hq => lt_of_le_of_lt hB (hstop q hq)),
          GreedyRun.stop S hstop⟩
    | stop_early S p hv hmax hun =>
        exact ⟨S, GreedyRun.stop_early S p rfl hmax (lt_of_le_of_lt hB hun),
          GreedyRun.stop_early S p hv hmax hun⟩
    | step_standard S T p hv _ _ _ => cases hv
    | step_early S U p hv hmax haff hrest ih =>
        by_cases hp : costSet I S + I.cost p ≤ B₁
        · obtain ⟨T, h1, h2⟩ := ih
          exact ⟨T, GreedyRun.step_early S T p rfl hmax hp h1, h2⟩
        · exact ⟨S, GreedyRun.stop_early S p rfl hmax (not_le.mp hp),
            GreedyRun.step_early S U p hv hmax haff hrest⟩
  · rintro ⟨T, h1, h2⟩
    induction h1 with
    | stop _ _ => exact h2
    | stop_early _ _ _ _ _ => exact h2
    | step_standard _ _ _ hv _ _ _ => cases hv
    | step_early S T p _ hmax haff _ ih =>
        exact GreedyRun.step_early S Pstar p rfl hmax (haff.trans hB) (ih h2)
