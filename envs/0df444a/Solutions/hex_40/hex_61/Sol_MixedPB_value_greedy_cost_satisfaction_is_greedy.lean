-- Prove2me | solution 1 for MixedPB.value_greedy_cost_satisfaction_is_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:31:32.639424+00:00
-- url     : https://prove2.me/submissions/45a8cf89-6a4e-4453-8efc-a8215fbba1fd

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace VGC

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma value_cost (I : Instance n P) (p : P) :
    projectValue I I.cost p = (supporters I p).card := by
  unfold projectValue
  have := (I.cost_pos p).ne'
  field_simp

end VGC

open VGC in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P) :
    IsValueGreedyOutcome I I.cost B P₀ Pstar ↔ IsGreedyOutcome I .standard B P₀ Pstar := by
  unfold IsValueGreedyOutcome IsGreedyOutcome
  constructor
  · intro h
    induction h with
    | stop S hstop => exact GreedyRun.stop S hstop
    | step S T p haff hmax _ ih =>
        refine GreedyRun.step_standard S T p rfl ⟨haff, fun q hq => ?_⟩ ih
        have := hmax q hq
        rw [value_cost, value_cost] at this
        exact_mod_cast this
  · intro h
    induction h with
    | stop S hstop => exact ValueGreedyRun.stop S hstop
    | stop_early _ _ hv _ _ => cases hv
    | step_early _ _ _ hv _ _ _ _ => cases hv
    | step_standard S T p _ hmax _ ih =>
        refine ValueGreedyRun.step S T p hmax.1 (fun q hq => ?_) ih
        rw [value_cost, value_cost]
        exact_mod_cast hmax.2 q hq
