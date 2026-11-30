-- Prove2me | solution 1 for PrattColoring.Barrier.sample_ratio_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:27:14.789518+00:00
-- url     : https://prove2.me/submissions/55832373-8aa9-499c-94b1-fa2cb62ba0d4

import Mathlib

theorem solution (k q m a : ℕ) (hk : 1 ≤ k) (hqm : q ≤ m)
    (hq : (3 * k + 1) * m ≤ 6 * k * q) (ha : 6 * k * a ≤ m) :
    ((3 * k : ℝ) / (6 * k - 1)) ^ a * (m.choose a : ℝ) ≤ (q.choose a : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ha' : 6 * k * a ≤ m := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ a)) ha
    have ih := ih ha'
    have haq : a ≤ q := by nlinarith
    have ham : a ≤ m := le_trans haq hqm
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : (0 : ℝ) < 6 * k - 1 := by linarith
    set r : ℝ := (3 * k : ℝ) / (6 * k - 1) with hr
    have hr0 : 0 ≤ r := div_nonneg (by positivity) hden.le
    -- the one-step factor bound r (m - a) ≤ q - a
    have hstep : r * ((m : ℝ) - a) ≤ (q : ℝ) - a := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ hden]
      have h1 : ((3 * k + 1 : ℕ) : ℝ) * m ≤ ((6 * k * q : ℕ) : ℝ) := by exact_mod_cast hq
      have h2 : ((6 * k * a : ℕ) : ℝ) ≤ m := by exact_mod_cast ha'
      push_cast at h1 h2
      nlinarith
    have em := Nat.choose_succ_right_eq m a
    have eq := Nat.choose_succ_right_eq q a
    have em' : (m.choose (a + 1) : ℝ) * (a + 1) = (m.choose a : ℝ) * ((m : ℝ) - a) := by
      rw [← Nat.cast_sub ham]; exact_mod_cast em
    have eq' : (q.choose (a + 1) : ℝ) * (a + 1) = (q.choose a : ℝ) * ((q : ℝ) - a) := by
      rw [← Nat.cast_sub haq]; exact_mod_cast eq
    have hpos : (0 : ℝ) < a + 1 := by positivity
    have hma : (0 : ℝ) ≤ (m : ℝ) - a := by
      have : (a : ℝ) ≤ m := by exact_mod_cast ham
      linarith
    rw [← mul_le_mul_iff_of_pos_right hpos, mul_assoc, em', pow_succ, eq']
    have hc0 : (0 : ℝ) ≤ (m.choose a : ℝ) := by positivity
    calc r ^ a * r * ((m.choose a : ℝ) * ((m : ℝ) - a))
        = (r ^ a * (m.choose a : ℝ)) * (r * ((m : ℝ) - a)) := by ring
      _ ≤ (q.choose a : ℝ) * ((q : ℝ) - a) :=
          mul_le_mul ih hstep (mul_nonneg hr0 hma) (by positivity)
