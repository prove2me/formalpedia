-- Prove2me | Definitions.hex_96.hex_ea.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Omega
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_Omega
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:37.646988+00:00
-- url     : https://prove2.me/theorems/96ea8b1d-2d23-5c4c-977e-4fda884f74a5
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_Omega
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_Omega` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_Omega of the rnote repository at 10f18208.

import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 8.2.2: elementary properties of omega

Verbatim copies of four lemmas of `Entry_8_2_2_Proof.lean` (different namespace), so that the
8.2.2 / 8.3.1 proof chain does not import the statement file `Entry_8_2_2_Proof.lean`; that file
can then import the finished downstream proof (`Entry_8_2_2_Final`) without an import cycle.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_Omega

open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes
open scoped BigOperators
open Filter Topology

/-- ω³ = 1 -/
theorem omega_cubed : omega ^ 3 = 1 := by
  rw [omega]
  rw [← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    ring_nf]
  rw [Complex.exp_eq_one_iff]
  use 1
  norm_num

/-- ω² + ω + 1 = 0 -/
theorem omega_squared_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  rw [omega]
  simp [pow_two, Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  constructor
  · -- Real part: cos²(2π/3) - sin²(2π/3) + cos(2π/3) + 1 = 0
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.cos_sub, Real.sin_sub]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring_nf
    norm_num
  · -- Imaginary part: 2 * cos(2π/3) * sin(2π/3) + sin(2π/3) = 0
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.sin_sub, Real.cos_sub]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring_nf
    norm_num

/-- ω² = -ω - 1 -/
theorem omega_squared_eq : omega ^ 2 = -omega - 1 := by
  have h : omega ^ 2 + omega + 1 = 0 := omega_squared_add_omega_add_one
  rw [add_assoc] at h
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h]
  ring

/-- The norm of omega is 1. -/
theorem omega_norm_one : ‖omega‖ = 1 := by
  have hnormcube : ‖omega‖ ^ 3 = (1 : ℝ) := by
    rw [← norm_pow, omega_cubed, norm_one]
  have hfactor :
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) = 0 := by
    calc
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) =
          ‖omega‖ ^ 3 - 1 := by ring
      _ = 0 := by rw [hnormcube]; ring
  have hpositive : ‖omega‖ ^ 2 + ‖omega‖ + 1 ≠ 0 := by
    intro h
    have : 0 < ‖omega‖ ^ 2 + ‖omega‖ + 1 := by
      nlinarith [sq_nonneg (‖omega‖), norm_nonneg omega]
    linarith
  have hzero : ‖omega‖ - 1 = 0 := by
    have : ‖omega‖ - 1 = 0 ∨ ‖omega‖ ^ 2 + ‖omega‖ + 1 = 0 := by
      apply mul_eq_zero.mp hfactor
    cases this <;> simp_all
  linarith

end RNotes.PartI.Chapter08.Entry_8_2_2_Omega


