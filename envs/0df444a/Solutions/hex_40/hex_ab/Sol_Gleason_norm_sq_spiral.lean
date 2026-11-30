-- Prove2me | solution 1 for Gleason.norm_sq_spiral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:29:05.168632+00:00
-- url     : https://prove2.me/submissions/369475e9-1b56-452a-befe-83234ba53db7

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution {z₀ : ℂ} {θ : ℝ} (hcos : 0 < Real.cos θ) (k : ℕ) :
    ‖spiral z₀ θ k‖ ^ 2 = ‖z₀‖ ^ 2 * ((Real.cos θ)⁻¹) ^ (2 * k) := by
  rw [spiral, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcos), mul_pow, ← pow_mul,
    mul_comm k 2]
end Gleason
