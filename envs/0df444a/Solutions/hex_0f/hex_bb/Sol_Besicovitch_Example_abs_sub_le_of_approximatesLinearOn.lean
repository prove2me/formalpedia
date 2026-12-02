-- Prove2me | solution 1 for Besicovitch.Example.abs_sub_le_of_approximatesLinearOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:42.136344+00:00
-- url     : https://prove2.me/submissions/044e895d-da37-47e3-93f3-54f6d4645f9d

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_db.hex_17.Thm_Besicovitch_Example_clm_apply_eq_mul
public import Theorems.hex_81.hex_63.Thm_Besicovitch_Example_clm_norm_le_abs_apply_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {f₁ : ℝ → ℝ} {A : ℝ →L[ℝ] ℝ}
    {P : Set ℝ} (happ : ApproximatesLinearOn f₁ A P (‖A‖₊ / 2)) {x y : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) :
    |A 1| / 2 * |x - y| ≤ |f₁ x - f₁ y| := by
  have h1 := happ x hx y hy
  have hc : ((‖A‖₊ / 2 : ℝ≥0) : ℝ) = ‖A‖ / 2 := by push_cast; rfl
  rw [hc, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : |A (x - y)| = |x - y| * |A 1| := by rw [clm_apply_eq_mul, abs_mul]
  have h3 := clm_norm_le_abs_apply_one A
  have h4 := abs_sub_abs_le_abs_sub (A (x - y)) (f₁ x - f₁ y)
  have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (x - y))
  have h6 := abs_sub_comm (A (x - y)) (f₁ x - f₁ y)
  linarith
end Besicovitch.Example
