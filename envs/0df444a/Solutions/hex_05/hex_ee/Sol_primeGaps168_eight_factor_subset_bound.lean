-- Prove2me | solution 1 for primeGaps168_eight_factor_subset_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:48:45.033768+00:00
-- url     : https://prove2.me/submissions/552fae44-9676-4b92-8ac5-ae4c89e765f3

import Mathlib
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem solution (f : Finset (Fin 8) → ℝ)
    (bounds : ∀ D,
      (if D.card = 1 then -1.02 else if D.card = 2 then 0.5 else
        if D.card = 3 then -1.06 else if D.card = 4 then 0.548 else 0) -
        (if D.card = 5 ∧ 7 ∉ D then 1.415 else 0) ≤ f D ∧
      f D ≤ (if D.card = 0 then 1 else if D.card = 2 then 1.04 else
        if D.card = 3 then -0.75 else if D.card = 4 then 1.07 else 0)) :
    |∑ D ∈ univ.powerset, f D| ≤ 65 := by
  let lo (d : ℕ) : ℝ := if d = 1 then -1.02 else if d = 2 then 0.5 else
    if d = 3 then -1.06 else if d = 4 then 0.548 else 0
  let hi (d : ℕ) : ℝ := if d = 0 then 1 else if d = 2 then 1.04 else
    if d = 3 then -0.75 else if d = 4 then 1.07 else 0
  let P := (univ : Finset (Fin 8)).powerset
  have count : (P.filter (fun D => D.card = 5 ∧ 7 ∉ D)).card = 21 := by
    unfold P
    decide +kernel
  have low : (∑ D ∈ P, (lo D.card - (if D.card = 5 ∧ 7 ∉ D then 1.415 else 0))) ≤
      ∑ D ∈ P, f D := sum_le_sum fun D _ => (bounds D).1
  have high : (∑ D ∈ P, f D) ≤ ∑ D ∈ P, hi D.card := sum_le_sum fun D _ => (bounds D).2
  rw [sum_sub_distrib,← sum_filter,sum_const,count,nsmul_eq_mul] at low
  unfold P at low high
  rw [sum_powerset_apply_card lo,card_univ,Fintype.card_fin] at low
  rw [sum_powerset_apply_card hi,card_univ,Fintype.card_fin] at high
  norm_num [lo,hi,sum_range_succ,Nat.choose,nsmul_eq_mul] at low high ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩
