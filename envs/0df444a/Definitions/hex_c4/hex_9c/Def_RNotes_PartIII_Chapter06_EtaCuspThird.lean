-- Prove2me | Definitions.hex_c4.hex_9c.Def_RNotes_PartIII_Chapter06_EtaCuspThird
-- name    : RNotes_PartIII_Chapter06_EtaCuspThird
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:03.241227+00:00
-- url     : https://prove2.me/theorems/c49ccdfc-7df1-564f-83c5-17db634811de
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaCuspThird
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaCuspThird` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaCuspThird of the rnote repository at 70aab5fc.

import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaCuspThird
open Complex

/-- Positive real part places the entire argument strictly inside (-pi/2,pi/2). -/
theorem arg_bounds_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    -(Real.pi / 2) < z.arg ∧ z.arg < Real.pi / 2 :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))

theorem re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  simpa [h] using hz

/-- Principal complex powers multiply on two right-half-plane factors:
their argument sum stays strictly between -pi and pi. -/
theorem cpow_mul_right {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (r : ℂ) :
    (a * b) ^ r = a ^ r * b ^ r := by
  have ha0 := re_pos_ne_zero ha
  have hb0 := re_pos_ne_zero hb
  obtain ⟨haL, haU⟩ := arg_bounds_of_re_pos ha
  obtain ⟨hbL, hbU⟩ := arg_bounds_of_re_pos hb
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0),
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0,
    Complex.log_mul ha0 hb0 ⟨by linarith, by linarith⟩,
    add_mul, Complex.exp_add]

/-- Clockwise quarter-turn of a right-half-plane square root, with its exact phase. -/
theorem halfPower_neg_I {z : ℂ} (hz : 0 < z.re) :
    (-I * z) ^ (1 / 2 : ℂ) =
      exp (-(Real.pi : ℂ) * I / 4) * z ^ (1 / 2 : ℂ) := by
  have hz0 := re_pos_ne_zero hz
  have hI0 : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  obtain ⟨hl, hu⟩ := arg_bounds_of_re_pos hz
  have hlog := Complex.log_mul hI0 hz0
    (show (-I).arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi by
      rw [Complex.arg_neg_I]
      constructor <;> linarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hI0 hz0), hlog,
    Complex.log_neg_I, add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero hz0]
  congr 2
  push_cast
  ring

noncomputable def tau (z : ℂ) : ℂ := (1 + I * z) / 3
noncomputable def next (z : ℂ) : ℂ := -1 / tau z + 3
noncomputable def dual (z : ℂ) : ℂ := (2 + I / z) / 3

theorem tau_im_pos {z : ℂ} (hz : 0 < z.re) : 0 < (tau z).im := by
  simpa [tau] using div_pos hz (by norm_num : (0 : ℝ) < 3)

theorem next_im_pos {z : ℂ} (hz : 0 < z.re) : 0 < (next z).im := by
  simpa [next] using EtaSPhase.inversion_im_pos (tau_im_pos hz)

theorem S_next_T {z : ℂ} (hz : 0 < z.re) : -1 / next z + 1 = dual z := by
  have hz0 := re_pos_ne_zero hz
  have ht0 : tau z ≠ 0 := by
    intro h
    have := tau_im_pos hz
    simpa [h] using this
  have hn0 : next z ≠ 0 := by
    intro h
    have := next_im_pos hz
    simpa [h] using this
  have ht : 1 + I * z ≠ 0 := by
    intro h
    apply ht0
    simp [tau, h]
  have hn : next z = 3 * I * z / (1 + I * z) := by
    dsimp [next, tau]
    field_simp [ht]
    ring
  rw [hn]
  dsimp [dual]
  field_simp [ht, hz0, I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem sFactor_product {z : ℂ} (hz : 0 < z.re) :
    EtaSPhase.sFactor (next z) * EtaSPhase.sFactor (tau z) =
      exp (-(Real.pi : ℂ) * I / 4) * z ^ (1 / 2 : ℂ) := by
  have ht : 0 < (-I * tau z).re := by simpa using tau_im_pos hz
  have hn : 0 < (-I * next z).re := by simpa using next_im_pos hz
  rw [EtaSPhase.sFactor, EtaSPhase.sFactor, ← cpow_mul_right hn ht]
  have ht0 : tau z ≠ 0 := by
    intro h
    have := tau_im_pos hz
    simpa [h] using this
  have hp : (-I * next z) * (-I * tau z) = -I * z := by
    unfold next
    field_simp [ht0]
    dsimp [tau]
    ring_nf <;> simp only [Complex.I_sq] <;> ring
  rw [hp, halfPower_neg_I hz]

end RNotes.PartIII.Chapter06.EtaCuspThird


