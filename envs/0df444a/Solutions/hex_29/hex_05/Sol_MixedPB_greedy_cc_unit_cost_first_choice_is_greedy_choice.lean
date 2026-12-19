-- Prove2me | solution 1 for MixedPB.greedy_cc_unit_cost_first_choice_is_greedy_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:35:22.809963+00:00
-- url     : https://prove2.me/submissions/9fc4b008-31da-4ed3-8947-8cad214f13fb

import Theorems.hex_e7.hex_7f.Thm_MixedPB_greedy_cc_unrepresented_step_iff_value_greedy_step
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (B : ℝ) (p : P) :
    (AffordableAt I B ∅ p ∧
        ∀ q, AffordableAt I B ∅ q → greedyCCScore I ∅ q ≤ greedyCCScore I ∅ p) ↔
      MaxSupportAffordable I B ∅ p := by
  rw [(greedy_cc_unrepresented_step_iff_value_greedy_step I B ∅ (fun i => by simp)).2 p]
  have hv : ∀ q, projectValue I (fun _ => 1) q = (supporters I q).card := by
    intro q; unfold projectValue; rw [hunit]; simp
  unfold MaxSupportAffordable
  simp only [hv, Nat.cast_le]
