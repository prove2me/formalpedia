-- Prove2me | solution 1 for ChoresWMMS.ELB.instance_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:14:39.118529+00:00
-- url     : https://prove2.me/submissions/f99b23c2-6278-4edf-ac58-f5b2ead1541a

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t K : ℕ) (ht : 1 ≤ t) :
    Fintype.card (Node K) = 2 ^ K - 1 ∧
    (∀ x : Node K, 0 < (inst t K).w x) ∧
    (∀ x h : Node K, 0 < (inst t K).v x h) ∧
    (∀ x h h' : Node K, (h.1 : ℕ) ≤ (h'.1 : ℕ) → (inst t K).v x h' ≤ (inst t K).v x h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun a => 2 ^ a) K]
    have := Nat.geomSum_eq (le_refl 2) K
    omega
  · intro x
    show 0 < weight t x
    unfold weight g
    have : (0 : ℝ) < t := by exact_mod_cast ht
    split_ifs <;> positivity
  · intro x h
    show 0 < cost x h
    unfold cost; positivity
  · intro x h h' hh
    show cost x h' ≤ cost x h
    unfold cost
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (max_le_max le_rfl hh)
