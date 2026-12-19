-- Prove2me | solution 1 for MixedPB.seq_phragmen_unit_cost_zero_load_step_is_greedy_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:36:53.199772+00:00
-- url     : https://prove2.me/submissions/5a6e04cd-eefe-413c-aa41-4d76d6044997

import Theorems.hex_8c.hex_7a.Thm_MixedPB_seq_phragmen_zero_load_step_iff_value_greedy_step
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (B : ℝ) (S : Finset P) (p : P) :
    (AffordableAt I B S p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) ↔
      MaxSupportAffordable I B S p := by
  rw [seq_phragmen_zero_load_step_iff_value_greedy_step I B S p]
  have hv : ∀ q, projectValue I (fun _ => 1) q = (supporters I q).card := by
    intro q; unfold projectValue; rw [hunit]; simp
  unfold MaxSupportAffordable
  simp only [hv, Nat.cast_le]
