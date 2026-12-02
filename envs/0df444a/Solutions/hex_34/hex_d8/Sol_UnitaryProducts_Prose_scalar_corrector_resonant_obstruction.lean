-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_resonant_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:05.554154+00:00
-- url     : https://prove2.me/submissions/8ded5b1c-42ea-4e9f-84e7-08c658af85ef

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Theorems.hex_7b.hex_b7.Thm_UnitaryProducts_Prose_scalar_corrector_integrating_factor
public import Theorems.hex_ce.hex_02.Thm_UnitaryProducts_Prose_scalar_corrector_resonant_moment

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
theorem _root_.solution {m : ℤ} (hm : m ≠ 0)
    (a : ℂ) (y : ℝ → ℂ)
    (hc : ContinuousOn y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hy : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt y
      ((t : ℂ) * a - I * (2 * π * m : ℝ) * y t) t)
    (hp : y (1 / 2) = y (-1 / 2)) :
    a * (∫ t in (-1 / 2 : ℝ)..(1 / 2),
      (t : ℂ) * Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ))) =
      -I * (-1 : ℂ)^m * a / (2 * π * m : ℝ) ∧
    -I * (-1 : ℂ)^m * a / (2 * π * m : ℝ) = 0 := by
  have hgc : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ)) * y t)
      (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (show Continuous (fun t : ℝ ↦ Complex.exp (I * (2 * π * m : ℝ) * (t : ℂ))) by
      fun_prop).continuousOn.mul hc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hgc
    (fun t ht ↦ scalar_corrector_integrating_factor (hy t ht))
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)
  have he : Complex.exp (I * (2 * π * m : ℝ) * (1 / 2 : ℝ)) =
      Complex.exp (I * (2 * π * m : ℝ) * (-1 / 2 : ℝ)) := by
    apply (exp_eq_exp_iff_exists_int).2
    refine ⟨m, ?_⟩
    push_cast
    ring
  rw [intervalIntegral.integral_mul_const, hp, he, sub_self,
    scalar_corrector_resonant_moment hm] at hi
  constructor
  · rw [scalar_corrector_resonant_moment hm]
    ring
  · convert hi using 1
    ring
end UnitaryProducts.Prose
