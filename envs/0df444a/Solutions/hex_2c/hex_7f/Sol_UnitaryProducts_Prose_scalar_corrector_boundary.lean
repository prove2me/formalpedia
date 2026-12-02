-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:00.64134+00:00
-- url     : https://prove2.me/submissions/afa2ead2-6cdd-42ce-a9e1-c08e92547124

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Theorems.hex_7b.hex_b7.Thm_UnitaryProducts_Prose_scalar_corrector_integrating_factor
public import Theorems.hex_22.hex_3c.Thm_UnitaryProducts_Prose_scalar_corrector_trig_moment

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
theorem _root_.solution {x : ℝ} (hx : x ≠ 0) {a : ℂ} {y : ℝ → ℂ}
    (hc : ContinuousOn y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hy : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt y ((t : ℂ) * a - I * x * y t) t)
    (hend : y (-1 / 2) = y (1 / 2)) :
    2 * I * Complex.sin ((x : ℂ) / 2) * y (1 / 2) =
      I * (2 * Complex.sin ((x : ℂ) / 2) / (x : ℂ) ^ 2 -
        Complex.cos ((x : ℂ) / 2) / x) * a := by
  have hgc : ContinuousOn (fun t : ℝ ↦ Complex.exp (I * x * (t : ℂ)) * y t)
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (show Continuous (fun t : ℝ ↦ Complex.exp (I * x * (t : ℂ))) by
      fun_prop).continuousOn.mul hc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hgc
    (fun t ht ↦ scalar_corrector_integrating_factor (hy t ht))
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, scalar_corrector_trig_moment hx, hend] at hi
  rw [hi]
  push_cast
  rw [show I * (x : ℂ) * (1 / 2) = ((x : ℂ) / 2) * I by ring,
    show I * (x : ℂ) * (-1 / 2) = (-((x : ℂ) / 2)) * I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring
end UnitaryProducts.Prose
