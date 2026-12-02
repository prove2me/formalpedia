-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_trig_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:54.109442+00:00
-- url     : https://prove2.me/submissions/08a4829c-4443-457f-a7c7-a55ca4b1b3d8

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Theorems.hex_8a.hex_ea.Thm_UnitaryProducts_Prose_scalar_corrector_centered_moment

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), (t : ℂ) * Complex.exp (I * x * (t : ℂ))) =
      I * (2 * Complex.sin ((x : ℂ) / 2) / (x : ℂ) ^ 2 -
        Complex.cos ((x : ℂ) / 2) / x) := by
  rw [scalar_corrector_centered_moment hx]
  rw [show I * (x : ℂ) / 2 = ((x : ℂ) / 2) * I by ring,
    show -(((x : ℂ) / 2) * I) = (-((x : ℂ) / 2)) * I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp
  ring_nf
  simp only [I_sq]
  ring
end UnitaryProducts.Prose
