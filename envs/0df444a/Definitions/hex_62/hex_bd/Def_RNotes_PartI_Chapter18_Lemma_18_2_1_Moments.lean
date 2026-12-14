-- Prove2me | Definitions.hex_62.hex_bd.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_Moments
-- name    : RNotes_PartI_Chapter18_Lemma_18_2_1_Moments
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:05.437914+00:00
-- url     : https://prove2.me/theorems/62bd93a4-592c-53f1-bbd3-9ae8f491d880
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Lemma_18_2_1_Moments
-- statement:
--   Support module `RNotes.PartI.Chapter18.Lemma_18_2_1_Moments` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Lemma_18_2_1_Moments of the rnote repository at d8d674d3.

import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_05.hex_8e.Def_RNotes_P2M_PartI_lemma_18_2_1_a
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! The alternating hyperbolic moments `M_k = ∑ (-1)^n (2n+1)^{2k} / sinh((2n+1)Y/2)`
and their generating function `G(u) = ∑ (-1)^n cosh((2n+1)u)/sinh((2n+1)Y/2)`.

The moment series and their term-wise derivatives; the moments are the even
derivatives of the generating function G at u = 0.
-/

namespace RNotes.PartI.Chapter18.Lemma_18_2_1

open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries

/-- The generating function of the alternating hyperbolic moments. -/
noncomputable def ch18CoshMoment (Y : ℝ) (j : ℕ) (u : ℂ) : ℂ :=
  ∑' n : ℕ, (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j) * Complex.cosh (((2*n+1 : ℕ) : ℂ) * u) /
    ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)

/-- The derivative series of `ch18CoshMoment` (the odd moments). -/
noncomputable def ch18SinhMoment (Y : ℝ) (j : ℕ) (u : ℂ) : ℂ :=
  ∑' n : ℕ, (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) * Complex.sinh (((2*n+1 : ℕ) : ℂ) * u) /
    ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)

/-- `‖cosh z‖ ≤ exp ‖z‖`. -/
lemma norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ := by
  have h2 : 2 * Complex.cosh z = Complex.exp z + Complex.exp (-z) := Complex.two_cosh z
  have hnorm : 2 * ‖Complex.cosh z‖ = ‖Complex.exp z + Complex.exp (-z)‖ := by
    rw [← h2, norm_mul]
    norm_num
  have hle : ‖Complex.exp z + Complex.exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) := by
    calc
      ‖Complex.exp z + Complex.exp (-z)‖ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
      _ = Real.exp z.re + Real.exp (-z.re) := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
  have hz : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hzn : -z.re ≤ ‖z‖ := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith
  have hexp1 : Real.exp z.re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hz
  have hexp2 : Real.exp (-z.re) ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hzn
  linarith

/-- `‖sinh z‖ ≤ exp ‖z‖`. -/
lemma norm_sinh_le (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp ‖z‖ := by
  have h2 : 2 * Complex.sinh z = Complex.exp z - Complex.exp (-z) := Complex.two_sinh z
  have hnorm : 2 * ‖Complex.sinh z‖ = ‖Complex.exp z - Complex.exp (-z)‖ := by
    rw [← h2, norm_mul]
    norm_num
  have hle : ‖Complex.exp z - Complex.exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) := by
    calc
      ‖Complex.exp z - Complex.exp (-z)‖ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := by
        calc
          ‖Complex.exp z - Complex.exp (-z)‖ = ‖Complex.exp z + (-(Complex.exp (-z)))‖ := by
            rw [sub_eq_add_neg]
          _ ≤ ‖Complex.exp z‖ + ‖-(Complex.exp (-z))‖ := norm_add_le _ _
          _ = ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := by rw [norm_neg]
      _ = Real.exp z.re + Real.exp (-z.re) := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
  have hz : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hzn : -z.re ≤ ‖z‖ := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith
  have hexp1 : Real.exp z.re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hz
  have hexp2 : Real.exp (-z.re) ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hzn
  linarith

/-- `1 / sinh(cY/2) ≤ 2 e^{-cY/2} / (1 - e^{-Y})` for `c ≥ 1`, `Y > 0`. -/
lemma one_div_sinh_le (hY : 0 < Y) {c : ℝ} (hc : 1 ≤ c) :
    1 / Real.sinh (c * Y / 2) ≤ 2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y)) := by
  have hcy : 0 < c * Y / 2 := by positivity
  have hsinh_pos : 0 < Real.sinh (c * Y / 2) := Real.sinh_pos_iff.mpr hcy
  have hden : 0 < 1 - Real.exp (-Y) := by
    have : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [div_le_div_iff₀ hsinh_pos hden]
  have hkey : 2 * Real.exp (-(c * Y / 2)) * Real.sinh (c * Y / 2) = 1 - Real.exp (-(c * Y)) := by
    have hAB : Real.exp (c * Y / 2) * Real.exp (-(c * Y / 2)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      rw [Real.exp_zero]
    have hB2 : Real.exp (-(c * Y)) = Real.exp (-(c * Y / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [Real.sinh_eq, hB2]
    field_simp
    nlinarith [hAB]
  rw [hkey]
  have hexp : Real.exp (-(c*Y)) ≤ Real.exp (-Y) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- Summability of the moment bound. -/
lemma ch18_moment_bound_summable (hY : 0 < Y) (m : ℕ) :
    Summable (fun n : ℕ => 2 / (1 - Real.exp (-Y)) *
      ((2*n+1 : ℕ) : ℝ)^m * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4))) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ)^m * Real.exp (-(Y/4) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul m (by positivity)
  have hsub : Summable (fun n : ℕ => ((2*n+1 : ℕ) : ℝ)^m *
      Real.exp (-(Y/4) * ((2*n+1 : ℕ) : ℝ))) := by
    have h := hbase.comp_injective (i := fun n : ℕ => 2*n+1)
      (fun a b hab => Nat.mul_left_cancel (by norm_num : 0 < 2) (Nat.add_right_cancel hab))
    exact h
  have h := hsub.mul_left (2 / (1 - Real.exp (-Y)))
  refine h.congr (fun n => ?_)
  rw [show -(((2*n+1 : ℕ) : ℝ) * Y / 4) = -(Y/4) * ((2*n+1 : ℕ) : ℝ) by ring]
  ring

/-- The norm bound for a single term of `ch18CoshMoment`. -/
lemma ch18_moment_bound_cosh (hY : 0 < Y) (m n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ Y/4) :
    ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^m * Complex.cosh (((2*n+1 : ℕ) : ℂ) * u) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
    ≤ 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^m *
      Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := by
  let c : ℝ := ((2*n+1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by
    simp only [c]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega : 2*n+1 ≠ 0))
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hcy : 0 < c * Y / 2 := by positivity
  have hsinh_pos : 0 < Real.sinh (c * Y / 2) := Real.sinh_pos_iff.mpr hcy
  have hnorm : ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^m * Complex.cosh (((2*n+1 : ℕ) : ℂ) * u) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
      = c^m * ‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
    have h2 : ‖((2*n+1 : ℕ) : ℂ)‖ = c := by
      simp only [c]
      rw [Complex.norm_natCast]
    have h3 : ‖((Real.sinh (c * Y / 2) : ℝ) : ℂ)‖ = Real.sinh (c * Y / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsinh_pos]
    rw [h1, h2, h3]
    simp [one_pow]
  have hcosh : ‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ ≤ Real.exp (c * (Y/4)) := by
    refine (norm_cosh_le _).trans ?_
    apply Real.exp_le_exp.mpr
    rw [norm_mul]
    have h2 : ‖((2*n+1 : ℕ) : ℂ)‖ = c := by
      simp only [c]
      rw [Complex.norm_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left hu hc0.le
  have hsinhle := one_div_sinh_le hY hc1
  have hstep : ‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
      ≤ Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) := by
    calc
      ‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
          ≤ Real.exp (c * (Y/4)) / Real.sinh (c * Y / 2) :=
            div_le_div_of_nonneg_right hcosh hsinh_pos.le
      _ = (1 / Real.sinh (c * Y / 2)) * Real.exp (c * (Y/4)) := by ring
      _ ≤ (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) * Real.exp (c * (Y/4)) :=
            mul_le_mul_of_nonneg_right hsinhle (Real.exp_pos _).le
      _ = Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) := by ring
  have hden : (1 - Real.exp (-Y)) ≠ 0 := by
    have : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [hnorm]
  calc
    c^m * ‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
        = c^m * (‖Complex.cosh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)) := by ring
    _ ≤ c^m * (Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y)))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2 / (1 - Real.exp (-Y)) * c^m * Real.exp (-(c * Y / 4)) := by
          rw [show -(c * Y / 4) = c * (Y/4) + (-(c * Y / 2)) by ring, Real.exp_add]
          field_simp [hden]
    _ = 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^m *
        Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := rfl

/-- The norm bound for a single term of `ch18SinhMoment`. -/
lemma ch18_moment_bound_sinh (hY : 0 < Y) (m n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ Y/4) :
    ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^m * Complex.sinh (((2*n+1 : ℕ) : ℂ) * u) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
    ≤ 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^m *
      Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := by
  let c : ℝ := ((2*n+1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by
    simp only [c]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega : 2*n+1 ≠ 0))
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hcy : 0 < c * Y / 2 := by positivity
  have hsinh_pos : 0 < Real.sinh (c * Y / 2) := Real.sinh_pos_iff.mpr hcy
  have hnorm : ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^m * Complex.sinh (((2*n+1 : ℕ) : ℂ) * u) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
      = c^m * ‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
    have h2 : ‖((2*n+1 : ℕ) : ℂ)‖ = c := by
      simp only [c]
      rw [Complex.norm_natCast]
    have h3 : ‖((Real.sinh (c * Y / 2) : ℝ) : ℂ)‖ = Real.sinh (c * Y / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsinh_pos]
    rw [h1, h2, h3]
    simp [one_pow]
  have hsinh : ‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ ≤ Real.exp (c * (Y/4)) := by
    refine (norm_sinh_le _).trans ?_
    apply Real.exp_le_exp.mpr
    rw [norm_mul]
    have h2 : ‖((2*n+1 : ℕ) : ℂ)‖ = c := by
      simp only [c]
      rw [Complex.norm_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left hu hc0.le
  have hsinhle := one_div_sinh_le hY hc1
  have hstep : ‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
      ≤ Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) := by
    calc
      ‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
          ≤ Real.exp (c * (Y/4)) / Real.sinh (c * Y / 2) :=
            div_le_div_of_nonneg_right hsinh hsinh_pos.le
      _ = (1 / Real.sinh (c * Y / 2)) * Real.exp (c * (Y/4)) := by ring
      _ ≤ (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) * Real.exp (c * (Y/4)) :=
            mul_le_mul_of_nonneg_right hsinhle (Real.exp_pos _).le
      _ = Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y))) := by ring
  have hden : (1 - Real.exp (-Y)) ≠ 0 := by
    have : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [hnorm]
  calc
    c^m * ‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)
        = c^m * (‖Complex.sinh (((2*n+1 : ℕ) : ℂ) * u)‖ / Real.sinh (c * Y / 2)) := by ring
    _ ≤ c^m * (Real.exp (c * (Y/4)) * (2 * Real.exp (-(c * Y / 2)) / (1 - Real.exp (-Y)))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2 / (1 - Real.exp (-Y)) * c^m * Real.exp (-(c * Y / 4)) := by
          rw [show -(c * Y / 4) = c * (Y/4) + (-(c * Y / 2)) by ring, Real.exp_add]
          field_simp [hden]
    _ = 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^m *
        Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := rfl

/-- Termwise differentiability of the moment series: `G' = S` and `S' = G` (one order up). -/
theorem ch18_moment_hasDerivAt (hY : 0 < Y) (j : ℕ) {u : ℂ}
    (hu : u ∈ Metric.ball 0 (Y/4)) :
    HasDerivAt (ch18CoshMoment Y j) (ch18SinhMoment Y j u) u ∧
    HasDerivAt (ch18SinhMoment Y j) (ch18CoshMoment Y (j+1) u) u := by
  have ht : IsOpen (Metric.ball (0:ℂ) (Y/4)) := Metric.isOpen_ball
  have hpt : IsPreconnected (Metric.ball (0:ℂ) (Y/4)) := (convex_ball 0 (Y/4)).isPreconnected
  have h0 : (0:ℂ) ∈ Metric.ball 0 (Y/4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    positivity
  have hsum0 : Summable (fun n : ℕ => (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j) *
      Complex.cosh (((2*n+1 : ℕ) : ℂ) * 0) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)) := by
    refine (ch18_moment_bound_summable hY (2*j)).of_norm_bounded ?_
    intro n
    simpa using ch18_moment_bound_cosh hY (2*j) n 0 (by rw [norm_zero]; positivity)
  have hsum1 : Summable (fun n : ℕ => (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) *
      Complex.sinh (((2*n+1 : ℕ) : ℂ) * 0) /
      ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)) := by
    refine (ch18_moment_bound_summable hY (2*j+1)).of_norm_bounded ?_
    intro n
    simpa using ch18_moment_bound_sinh hY (2*j+1) n 0 (by rw [norm_zero]; positivity)
  constructor
  · -- G' = S
    have hbound : Summable (fun n : ℕ => 2 / (1 - Real.exp (-Y)) *
        ((2*n+1 : ℕ) : ℝ)^(2*j+1) * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4))) :=
      ch18_moment_bound_summable hY (2*j+1)
    have hderiv : ∀ n y, y ∈ Metric.ball 0 (Y/4) →
        HasDerivAt (fun w : ℂ => (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j) *
          Complex.cosh (((2*n+1 : ℕ) : ℂ) * w) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ))
          ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) *
            Complex.sinh (((2*n+1 : ℕ) : ℂ) * y) /
            ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)) y := by
      intro n y hy
      have hc : HasDerivAt (fun w : ℂ => ((2*n+1 : ℕ) : ℂ) * w) ((2*n+1 : ℕ) : ℂ) y := by
        simpa using (hasDerivAt_id y).const_mul (((2*n+1 : ℕ) : ℂ))
      have hcos : HasDerivAt (fun w : ℂ => Complex.cosh (((2*n+1 : ℕ) : ℂ) * w))
          (Complex.sinh (((2*n+1 : ℕ) : ℂ) * y) * ((2*n+1 : ℕ) : ℂ)) y :=
        (Complex.hasDerivAt_cosh (((2*n+1 : ℕ) : ℂ) * y)).comp y hc
      have h1 := hcos.const_mul ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j))
      have h2 := h1.div_const ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)
      have hd : ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j)) *
          (Complex.sinh (((2*n+1 : ℕ) : ℂ) * y) * ((2*n+1 : ℕ) : ℂ)) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)
          = (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) *
            Complex.sinh (((2*n+1 : ℕ) : ℂ) * y) /
            ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ) := by
        rw [pow_succ]
        ring
      exact h2.congr_deriv hd
    have hbound' : ∀ n y, y ∈ Metric.ball 0 (Y/4) →
        ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) *
          Complex.sinh (((2*n+1 : ℕ) : ℂ) * y) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
        ≤ 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^(2*j+1) *
          Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := by
      intro n y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact ch18_moment_bound_sinh hY (2*j+1) n y hy.le
    have h := hasDerivAt_tsum_of_isPreconnected hbound ht hpt hderiv hbound' h0 hsum0 hu
    exact h
  · -- S' = G (j+1)
    have hbound : Summable (fun n : ℕ => 2 / (1 - Real.exp (-Y)) *
        ((2*n+1 : ℕ) : ℝ)^(2*j+2) * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4))) :=
      ch18_moment_bound_summable hY (2*j+2)
    have hderiv : ∀ n y, y ∈ Metric.ball 0 (Y/4) →
        HasDerivAt (fun w : ℂ => (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1) *
          Complex.sinh (((2*n+1 : ℕ) : ℂ) * w) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ))
          ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+2) *
            Complex.cosh (((2*n+1 : ℕ) : ℂ) * y) /
            ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)) y := by
      intro n y hy
      have hc : HasDerivAt (fun w : ℂ => ((2*n+1 : ℕ) : ℂ) * w) ((2*n+1 : ℕ) : ℂ) y := by
        simpa using (hasDerivAt_id y).const_mul (((2*n+1 : ℕ) : ℂ))
      have hsin : HasDerivAt (fun w : ℂ => Complex.sinh (((2*n+1 : ℕ) : ℂ) * w))
          (Complex.cosh (((2*n+1 : ℕ) : ℂ) * y) * ((2*n+1 : ℕ) : ℂ)) y :=
        (Complex.hasDerivAt_sinh (((2*n+1 : ℕ) : ℂ) * y)).comp y hc
      have h1 := hsin.const_mul ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1))
      have h2 := h1.div_const ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)
      have hd : ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+1)) *
          (Complex.cosh (((2*n+1 : ℕ) : ℂ) * y) * ((2*n+1 : ℕ) : ℂ)) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)
          = (-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+2) *
            Complex.cosh (((2*n+1 : ℕ) : ℂ) * y) /
            ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ) := by
        rw [pow_succ]
        ring
      exact h2.congr_deriv hd
    have hbound' : ∀ n y, y ∈ Metric.ball 0 (Y/4) →
        ‖(-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*j+2) *
          Complex.cosh (((2*n+1 : ℕ) : ℂ) * y) /
          ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)‖
        ≤ 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ)^(2*j+2) *
          Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := by
      intro n y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact ch18_moment_bound_cosh hY (2*j+2) n y hy.le
    have h := hasDerivAt_tsum_of_isPreconnected hbound ht hpt hderiv hbound' h0 hsum1 hu
    exact h

/-- The moment series at `u = 0`: the real `HasSum` and the vanishing imaginary part. -/
theorem ch18_coshMoment_zero (hY : 0 < Y) (k : ℕ) :
    HasSum (fun n : ℕ => (-1:ℝ)^n * ((2*n+1 : ℕ) : ℝ)^(2*k) /
        Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2))
      (ch18CoshMoment Y k 0).re ∧ (ch18CoshMoment Y k 0).im = 0 := by
  let f : ℕ → ℝ := fun n => (-1:ℝ)^n * ((2*n+1 : ℕ) : ℝ)^(2*k) /
    Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2)
  have hsum : Summable f := by
    refine (ch18_moment_bound_summable hY (2*k)).of_norm_bounded ?_
    intro n
    have h := ch18_moment_bound_cosh hY (2*k) n 0 (by rw [norm_zero]; positivity)
    simp only [mul_zero, Complex.cosh_zero, mul_one] at h
    have hcast : ((-1:ℂ)^n * ((2*n+1 : ℕ) : ℂ)^(2*k) /
        ((Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) : ℝ) : ℂ)) = (f n : ℂ) := by
      dsimp only [f]
      push_cast
      ring
    rw [hcast, Complex.norm_real] at h
    exact h
  have hval : ch18CoshMoment Y k 0 = ∑' n : ℕ, (f n : ℂ) := by
    rw [ch18CoshMoment]
    apply tsum_congr
    intro n
    dsimp only [f]
    simp only [mul_zero, Complex.cosh_zero, mul_one]
    push_cast
    ring
  have hreal : ch18CoshMoment Y k 0 = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [hval, ← Complex.ofReal_tsum]
  constructor
  · rw [hreal, Complex.ofReal_re]
    have hs := (Complex.summable_ofReal.mpr hsum).hasSum
    rw [← Complex.ofReal_tsum f] at hs
    exact Complex.hasSum_ofReal.mp hs
  · rw [hreal, Complex.ofReal_im]

end RNotes.PartI.Chapter18.Lemma_18_2_1


