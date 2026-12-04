-- Prove2me | solution 1 for StaticCalendar.lemma_EC_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:49.729609+00:00
-- url     : https://prove2.me/submissions/92ef7ff7-76c5-49eb-8a43-720fefc537d5

import Definitions.hex_bc.hex_a7.Def_StaticCalendar_binomMinExp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open StaticCalendar

private def bern (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p ^ k * (1-p) ^ (n-k) * f k)

private theorem recur (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    bern (n+1) p f = (1-p) * bern n p f + p * bern n p (fun k => f (k+1)) := by
  unfold bern
  rw [Finset.sum_choose_succ_mul (fun k l => p ^ k * (1-p) ^ l * f k) n,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk
  · have hk' := Finset.mem_range.mp hk
    rw [show n+1-k = (n-k)+1 by omega, pow_succ]; ring
  · rw [pow_succ]; ring

private theorem bern_antitone (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, f (k+1) ≤ f k)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) : bern n q f ≤ bern n p f := by
  induction n generalizing f with
  | zero => simp [bern]
  | succ n ih =>
    let g := fun k => f (k+1)
    have hg := ih g (fun k => hf (k+1))
    have hshift : bern n p g ≤ bern n p f := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf k)
        (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr (hpq.trans hq)) _))) (Nat.cast_nonneg _)
    rw [recur, recur]
    change (1-q) * bern n q f + q * bern n q g ≤ (1-p) * bern n p f + p * bern n p g
    calc
      _ ≤ (1-q) * bern n p f + q * bern n p g := add_le_add
        (mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left hg (hp.trans hpq))
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hshift)]

private theorem size_bias (n : ℕ) (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    binomMinExp (n+1) p c / (((n+1 : ℕ) : ℝ) * p) =
      bern n p (fun k => min 1 (c / ((k:ℝ)+1))) := by
  apply (div_eq_iff (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hp).ne').mpr
  unfold binomMinExp bern
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [Nat.cast_zero, min_eq_right hc.le, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hchoose : ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) = (n.choose k : ℝ) * ((n:ℝ)+1) := by
    rw [mul_comm (n.choose k : ℝ)]
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have hkpos : 0 < (k:ℝ)+1 := by positivity
  have hmin : min 1 (c / ((k:ℝ)+1)) = min c ((k:ℝ)+1) / ((k:ℝ)+1) := by
    rw [min_comm c, ← min_div_div_right hkpos.le, div_self hkpos.ne']
  rw [hmin, pow_succ, Nat.add_sub_add_right]
  push_cast
  field_simp
  linear_combination ((1-p) ^ (n-k)) * hchoose

theorem solution (c : ℝ) (hc : 0 < c) (T : ℕ) (hT : 0 < T) :
    AntitoneOn (fun y : ℝ => binomMinExp T y c / (T * y)) (Set.Ioc 0 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  intro p hp q hq hpq
  dsimp only
  rw [size_bias n p c hp.1 hc, size_bias n q c hq.1 hc]
  apply bern_antitone n _ _ hp.1.le hq.2 hpq
  intro k
  apply min_le_min_left
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  push_cast
  linarith
