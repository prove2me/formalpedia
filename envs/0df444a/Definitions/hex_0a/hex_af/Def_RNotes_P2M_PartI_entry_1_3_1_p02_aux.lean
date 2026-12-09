-- Prove2me | Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
-- name    : RNotes_P2M_PartI_entry_1_3_1_p02_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:39:24.711014+00:00
-- url     : https://prove2.me/theorems/0aafc62e-8de5-54d8-a208-aec76a9f9aa3
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_3_1_p02_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_3_1_p02_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_3_1_p02_aux of the rnote repository at a2ae6367.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Auxiliary lemmas for Entry 1.3.1 (the two weighted theta series). -/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- The two q-Pochhammer conventions agree. -/
lemma qPochInf_eq_qPochhammerInfinity (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- The platform Euler product and rnote's agree. -/
lemma eulerF_eq_eulerFunction (q : ℂ) :
    eulerF q = RNotes.eulerFunction q := by
  simp [eulerF, qPochInf_eq_qPochhammerInfinity, RNotes.eulerFunction]

lemma eulerFunction_eq_eulerF (q : ℂ) :
    RNotes.eulerFunction q = eulerF q := (eulerF_eq_eulerFunction q).symm

/-- `ch1R t` is the fifth root times the product ratio `U`. -/
lemma ch1R_eq_exp_mul_U (t : ℂ) :
    ch1R t = Complex.exp (t/5) *
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (Complex.exp t) := by
  have h2 : Complex.exp (2*t) = (Complex.exp t)^2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h3 : Complex.exp (3*t) = (Complex.exp t)^3 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h4 : Complex.exp (4*t) = (Complex.exp t)^4 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h5 : Complex.exp (5*t) = (Complex.exp t)^5 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  simp only [ch1R, RNotes.PartI.Chapter01.Entry_1_3_1_Products.U,
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,
    qPochInf_eq_qPochhammerInfinity, h2, h3, h4, h5]
  ring

/-- Rotating the logarithmic coordinate by `2πi` rotates `ch1R` by a
primitive fifth root of unity. -/
lemma ch1R_shift (t : ℂ) :
    ch1R (t + 2 * Real.pi * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I / 5) * ch1R t := by
  have hs : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have h2s : Complex.exp (2 * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_nat_mul_two_pi_mul_I 2
  have h3s : Complex.exp (3 * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_nat_mul_two_pi_mul_I 3
  have h4s : Complex.exp (4 * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_nat_mul_two_pi_mul_I 4
  have h5s : Complex.exp (5 * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_nat_mul_two_pi_mul_I 5
  have h1 : Complex.exp ((t + 2*Real.pi*Complex.I)/5) =
      Complex.exp (t/5) * Complex.exp (2*Real.pi*Complex.I/5) := by
    rw [show (t + 2*Real.pi*Complex.I)/5 = t/5 + 2*Real.pi*Complex.I/5 by ring,
      Complex.exp_add]
  have h2 : Complex.exp (t + 2*Real.pi*Complex.I) = Complex.exp t := by
    rw [Complex.exp_add, hs, mul_one]
  have h3 : Complex.exp (5*(t + 2*Real.pi*Complex.I)) = Complex.exp (5*t) := by
    rw [show 5*(t + 2*Real.pi*Complex.I) = 5*t + 5*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add, h5s, mul_one]
  have h4 : Complex.exp (4*(t + 2*Real.pi*Complex.I)) = Complex.exp (4*t) := by
    rw [show 4*(t + 2*Real.pi*Complex.I) = 4*t + 4*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add, h4s, mul_one]
  have h5 : Complex.exp (2*(t + 2*Real.pi*Complex.I)) = Complex.exp (2*t) := by
    rw [show 2*(t + 2*Real.pi*Complex.I) = 2*t + 2*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add, h2s, mul_one]
  have h6 : Complex.exp (3*(t + 2*Real.pi*Complex.I)) = Complex.exp (3*t) := by
    rw [show 3*(t + 2*Real.pi*Complex.I) = 3*t + 3*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add, h3s, mul_one]
  simp only [ch1R, h1, h2, h3, h4, h5, h6]
  ring

/-- The finite algebra behind Entry 1.3.1: two equations at the two fifth
roots determine the class-zero and class-one-fifths series. -/
lemma weighted_theta_algebra (r ζ R E5 H1 H3 : ℂ)
    (hζ5 : ζ^5 = 1) (hζ1 : ζ ≠ 1) (hr : r ≠ 0) (hR : R ≠ 0)
    (hP : H1 - r*H3 = r^3*E5^3*((1/R - 1 - R)^3 - 5))
    (hQ : H1 - ζ*r*H3 = (ζ*r)^3*E5^3*((1/(ζ*R) - 1 - ζ*R)^3 - 5)) :
    H1 = (1/R^3 - 3*R^2)*r^3*E5^3 ∧
      H3 = (3/R^2 + R^3)*r^2*E5^3 := by
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h] at hζ5; norm_num at hζ5
  have hdiff : (ζ*r)^3*E5^3*((1/(ζ*R) - 1 - ζ*R)^3 - 5) -
      r^3*E5^3*((1/R - 1 - R)^3 - 5) =
      (1-ζ)*r^3*E5^3*(3/R^2 + R^3) := by
    field_simp [hζ0, hR]
    linear_combination (-(E5^3 * R^5 * (R*ζ + 3))) * hζ5
  have hH3 : H3 = (3/R^2 + R^3)*r^2*E5^3 := by
    have h1 : (1-ζ)*r*H3 = (1-ζ)*r*((3/R^2 + R^3)*r^2*E5^3) := by
      linear_combination hQ - hP + hdiff
    exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hζ1)) hr) h1
  have hH1 : H1 = (1/R^3 - 3*R^2)*r^3*E5^3 := by
    have hcube : (1/R - 1 - R)^3 - 5 + (3/R^2 + R^3) = 1/R^3 - 3*R^2 := by
      field_simp [hR]; ring
    rw [hH3] at hP
    linear_combination hP + (r^3*E5^3) * hcube
  exact ⟨hH1, hH3⟩

end RamanujanLostNotebook.PartI


