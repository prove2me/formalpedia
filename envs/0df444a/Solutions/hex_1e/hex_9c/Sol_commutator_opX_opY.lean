-- Prove2me | solution 1 for commutator_opX_opY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:03.195975+00:00
-- url     : https://prove2.me/submissions/d54e4ac4-c20f-4fbf-850f-4d41a68b5c0f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b3.hex_db.Thm_commutator_shift

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution (k : ℝ) :
    opX k * opY k - opY k * opX k = (Complex.I * k ^ 2 / 2) • projE0 := by
  rw [← commutator_shift]
  simp only [opX, opY, smul_mul_smul]
  rw [mul_comm ((k : ℂ) / 2) (-(Complex.I * k / 2))]
  have hfactor :
      (-(Complex.I * k / 2) * ((k : ℂ) / 2)) •
          ((shift + shiftAdj) * (shiftAdj - shift)) -
        (-(Complex.I * k / 2) * ((k : ℂ) / 2)) •
          ((shiftAdj - shift) * (shift + shiftAdj)) =
      (-(Complex.I * k / 2) * ((k : ℂ) / 2)) •
        (((shift + shiftAdj) * (shiftAdj - shift)) -
          ((shiftAdj - shift) * (shift + shiftAdj))) := by
    exact (smul_sub _ _ _).symm
  rw [hfactor]
  have h : (shift + shiftAdj) * (shiftAdj - shift) - (shiftAdj - shift) * (shift + shiftAdj)
      = (2 : ℂ) • (shift * shiftAdj - shiftAdj * shift) := by
    rw [show (2 : ℂ) • (shift * shiftAdj - shiftAdj * shift) =
      (shift * shiftAdj - shiftAdj * shift) +
        (shift * shiftAdj - shiftAdj * shift) by
      exact two_smul ℂ (shift * shiftAdj - shiftAdj * shift)]
    simp only [add_mul, mul_sub, sub_mul, mul_add]
    abel
  rw [h, smul_smul]
  have h2 : shift * shiftAdj - shiftAdj * shift = -(shiftAdj * shift - shift * shiftAdj) := by
    abel
  rw [h2, smul_neg, ← neg_smul]
  congr 1
  ring
