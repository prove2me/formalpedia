-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_amplification_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:23:03.641994+00:00
-- url     : https://prove2.me/submissions/38fdd248-f363-4717-9a60-58aa72f14377

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem solution (m : ℕ) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) (hx : x ≤ 1) :
    let A : ℝ := ∫ t in (0:ℝ)..1, (1-t^2)^m
    0 < A ∧
      0 ≤ (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ∧
      (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ≤ 1 ∧
      1 - (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ≤
        (2/b)*((1-b^2)/(1-b^2/4))^m := by
  intro A
  let f (t : ℝ) := (1-t^2)^m
  let c : ℝ := 1-b^2/4
  let d : ℝ := 1-b^2
  have hb₁ := hbx.trans hx
  have hx₀ : 0 ≤ x := hb.le.trans hbx
  have hb₂ : 0 ≤ b/2 := by positivity
  have hb₂' : b/2 ≤ 1 := by linarith
  have hc : 0 < c := by dsimp [c]; nlinarith [mul_self_le_mul_self hb.le hb₁]
  have hd : 0 ≤ d := by dsimp [d]; nlinarith [mul_self_le_mul_self hb.le hb₁]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : 0 ≤ f t := by
    exact pow_nonneg (by nlinarith [mul_self_le_mul_self ht₀ ht₁]) _
  have bound_below :
      (b/2)*c^m ≤ ∫ t in (0:ℝ)..b/2, f t := by
    have H := intervalIntegral.integral_mono_on (μ := volume) hb₂
      ((continuous_const : Continuous (fun _ : ℝ => c^m)).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) (fun t ht => by
        change c^m ≤ f t
        apply pow_le_pow_left₀ hc.le
        dsimp [c]
        nlinarith [mul_self_le_mul_self ht.1 ht.2])
    simpa [intervalIntegral.integral_const,smul_eq_mul] using H
  have hnorm_eq :
      (∫ t in (0:ℝ)..b/2, f t) + (∫ t in b/2..1, f t) = A :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hnorm : (b/2)*c^m ≤ A := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hb₂' (fun t ht => hf₀ t (hb₂.trans ht.1) ht.2)
    linarith only [bound_below,hnorm_eq,h]
  have hA : 0 < A := (by positivity : 0 < (b/2)*c^m).trans_le hnorm
  have hsplit : (∫ t in (0:ℝ)..x, f t) + (∫ t in x..1, f t) = A :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h₀ : 0 ≤ (∫ t in (0:ℝ)..x, f t) :=
    intervalIntegral.integral_nonneg hx₀ (fun t ht => hf₀ t ht.1 (ht.2.trans hx))
  have h₁ : 0 ≤ (∫ t in x..1, f t) :=
    intervalIntegral.integral_nonneg hx (fun t ht => hf₀ t (hx₀.trans ht.1) ht.2)
  have hbnd : (∫ t in x..1, f t) ≤ d^m := by
    have H := intervalIntegral.integral_mono_on (μ := volume) hx (hf.intervalIntegrable _ _)
      ((continuous_const : Continuous (fun _ : ℝ => d^m)).intervalIntegrable _ _)
      (fun t ht => by
        change f t ≤ d^m
        apply pow_le_pow_left₀
        · nlinarith [mul_self_le_mul_self (hx₀.trans ht.1) ht.2]
        · dsimp [d]; nlinarith [mul_self_le_mul_self hb.le (hbx.trans ht.1)])
    simp only [intervalIntegral.integral_const,smul_eq_mul] at H
    exact H.trans (mul_le_of_le_one_left (pow_nonneg hd _) (by linarith))
  change 0 < A ∧ 0 ≤ (∫ t in (0:ℝ)..x, f t)/A ∧
    (∫ t in (0:ℝ)..x, f t)/A ≤ 1 ∧
    1-(∫ t in (0:ℝ)..x, f t)/A ≤ (2/b)*(d/c)^m
  refine ⟨hA,div_nonneg h₀ hA.le,(div_le_one hA).2 (by linarith only [hsplit,h₁]),?_⟩
  have he : 1-(∫ t in (0:ℝ)..x, f t)/A = (∫ t in x..1, f t)/A := by
    rw [eq_div_iff hA.ne']
    field_simp [hA.ne']
    linarith only [hsplit]
  rw [he]
  calc
    _ ≤ d^m/A := div_le_div_of_nonneg_right hbnd hA.le
    _ ≤ d^m/((b/2)*c^m) := div_le_div_of_nonneg_left (pow_nonneg hd _) (by positivity) hnorm
    _ = _ := by
      rw [div_pow]
      field_simp [hb.ne',hc.ne'] <;> ring
