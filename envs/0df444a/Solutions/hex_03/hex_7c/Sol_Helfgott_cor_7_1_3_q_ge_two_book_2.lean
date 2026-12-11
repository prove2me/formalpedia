-- Prove2me | solution 2 for Helfgott.cor_7_1_3_q_ge_two_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T23:13:29.68247+00:00
-- url     : https://prove2.me/submissions/a35f3cd0-9d0a-4247-9d34-78234ff05e86

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Helfgott_Cor933Final
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_c9.hex_24.Thm_Helfgott_err933New_le_book

open MeasureTheory FourierTransform Real
open scoped BigOperators Classical

theorem fourier_e (n : ℕ) (t : ℝ) :
    fourier (n : ℤ) ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.e ((n : ℝ) * t) := by
  rw [fourier_coe_apply, TernaryGoldbach.e]
  congr 1
  push_cast
  ring

theorem Schar_bridge {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (t : ℝ) :
    Helfgott.Schar ψ a ((t : ℝ) : AddCircle (1 : ℝ)) = TernaryGoldbach.Schar ψ a t := by
  unfold Helfgott.Schar TernaryGoldbach.Schar
  congr 1
  ext n
  rw [fourier_e n t]

theorem etaU_bridge (u : ℝ) : Helfgott.etaU u = TernaryGoldbach.MinorArcs.etaU u := by
  unfold Helfgott.etaU TernaryGoldbach.MinorArcs.etaU Helfgott.etaTwo TernaryGoldbach.Helfgott.eta2
  unfold Helfgott.phi TernaryGoldbach.Helfgott.phi
  rfl

theorem err933New_bridge (q : ℕ) (T0 δ x : ℝ) :
    TernaryGoldbach.MajorArcs.err933New q T0 δ x = Helfgott.err933New q T0 δ x := rfl

theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Helfgott.Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * Helfgott.etaU (n / y) : ℝ) : ℂ))
        ((δ / y : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by
  have heta : Helfgott.etaU = TernaryGoldbach.MinorArcs.etaU := funext etaU_bridge
  rw [heta, Schar_bridge]
  have h2q : ((2 : ℝ) ≤ (q : ℝ)) := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqN : q ≤ 300000 := by exact_mod_cast hq
  have hq1 : q ≠ 1 := ne_of_gt hq2
  have h10π : (0 : ℝ) ≤ 10 * π := by linarith [Real.pi_pos]
  have hδm : |δ| * (q : ℝ) ≤ 4 * 300000 := (le_div_iff₀ hq0).mp hδ
  have hT0 : max (10 * π * |δ|) 50 ≤ (1e8 : ℝ) / (q : ℝ) := by
    apply max_le
    · rw [le_div_iff₀ hq0]
      calc (10 : ℝ) * π * |δ| * (q : ℝ) = 10 * π * (|δ| * (q : ℝ)) := by ring
        _ ≤ 10 * π * (4 * 300000) := mul_le_mul_of_nonneg_left hδm h10π
        _ ≤ (1e8 : ℝ) := by linarith [Real.pi_lt_four]
    · rw [le_div_iff₀ hq0]
      calc (50 : ℝ) * (q : ℝ) ≤ 50 * 300000 := mul_le_mul_of_nonneg_left hq (by norm_num)
        _ ≤ (1e8 : ℝ) := by norm_num
  have hG : TernaryGoldbach.MajorArcs.GRHUpTo χ ((1e8 : ℝ) / (q : ℝ)) := by
    have hplatt := WeakGoldbach.platt_grh_verification (q := q) χ hχ
    unfold TernaryGoldbach.MajorArcs.GRHUpTo
    intro ρ h0 h1 h2 h3
    rcases Nat.even_or_odd q with hE | hO
    · exact hplatt.2 hE (le_trans hqN (by norm_num)) ρ h0 h1 h2
        (h3.trans (le_max_left _ _))
    · exact hplatt.1 hO hqN ρ h0 h1 h2 h3
  have hx4 : (4 : ℝ) ≤ y := le_trans (by norm_num) hy
  have main := TernaryGoldbach.MajorArcs.cor_9_3_3 (x := y) hx4 δ (q := q) χ hχ
    (T0 := (1e8 : ℝ) / (q : ℝ)) hT0 hG
  rw [if_neg hq1, sub_zero] at main
  rw [show TernaryGoldbach.MajorArcs.err933N q ((1e8 : ℝ) / (q : ℝ)) δ y =
      Helfgott.err933New q ((1e8 : ℝ) / (q : ℝ)) δ y from by
    unfold TernaryGoldbach.MajorArcs.err933N
    rw [if_neg hq1]
    exact err933New_bridge q ((1e8 : ℝ) / (q : ℝ)) δ y] at main
  exact main.trans (mul_le_mul_of_nonneg_right
    (Helfgott.err933New_le_book hy hq2 hq hδ) (by linarith))
