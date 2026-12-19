-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a072933
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:04:13.828834+00:00
-- url     : https://prove2.me/submissions/339679a6-295d-46f8-88fe-5281e4044d0a

import Mathlib
import Definitions.hex_9b.hex_05.Def_Sublemma_Rem_oeis_a072933

set_option autoImplicit false
open Problem Filter Topology

-- At the proposed rounded index, the two powers lie on opposite sides of 3.
private theorem eventually_term (m : ℕ) (hm : 10000 ≤ m) : isTerm m := by
  refine ⟨by omega, ?_⟩
  intro heq
  let k := leastK m
  have hk : 1 ≤ k ∧
      Nat.floor ((1 + (1 : ℚ) / k)^m) = Nat.floor ((1 + (1 : ℚ) / m)^k) := by
    apply Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧
      Nat.floor ((1 + (1 : ℚ) / j)^m) = Nat.floor ((1 + (1 : ℚ) / m)^j)})
    exact ⟨m, by omega, rfl⟩
  have hmr : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk.1)
  have hr := (abs_le.mp (abs_sub_round ((m : ℝ) * 91 / 100))).1
  rw [← heq, Int.cast_natCast] at hr
  change -(1 / 2 : ℝ) ≤ (m : ℝ) * 91 / 100 - k at hr
  have big : (3 : ℝ) < (1 + (1 : ℝ) / k)^m := by
    apply (Real.log_lt_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_pow]
    have base : 1 / ((k : ℝ) + 1) ≤ Real.log (1 + (1 : ℝ) / k) := by
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
      field_simp
      ring
    refine Real.log_three_lt_d9.trans (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left base hmpos.le))
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    linarith
  have small : (1 + (1 : ℝ) / m)^k < 3 := by
    apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_pow]
    have base := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / m by positivity)
    rw [add_sub_cancel_left] at base
    refine lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left base hkpos.le) ?_) Real.log_three_gt_d9
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hmpos]
    linarith
  have left : 3 ≤ Nat.floor ((1 + (1 : ℚ) / k)^m) := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact big.le
  have right : Nat.floor ((1 + (1 : ℚ) / m)^k) < 3 := by
    apply (Nat.floor_lt (by positivity)).mpr
    norm_num only [Nat.cast_ofNat]
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact small
  exact (not_lt_of_ge (hk.2 ▸ left : 3 ≤ Nat.floor ((1 + (1 : ℚ) / m)^k))) right

theorem solution :
    ¬ Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 10) := by
  classical
  intro h
  have cnt (n : ℕ) : n ≤ Nat.count isTerm (10000 + n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.count_succ, if_pos (eventually_term _ (by omega))]
      omega
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop (10001 : ℕ)).and
    ((tendsto_order.mp h).1 2 (by norm_num))).exists
  have bound : a n < 10000 + (n + 1) :=
    Nat.nth_lt_of_lt_count (lt_of_lt_of_le (Nat.lt_succ_self n) (cnt (n+1)))
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have low := (lt_div_iff₀ hpos).mp hlarge
  have high : a n ≤ 2 * n := by omega
  exact (not_lt_of_ge (by exact_mod_cast high : (a n : ℝ) ≤ 2 * n)) low
