-- Prove2me | solution 1 for Auto.aux_reduction_W_one_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:49.930163+00:00
-- url     : https://prove2.me/submissions/81607020-9e81-471d-b71b-d6c391508363

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ : ℝ) :
    W 1 (w₀ - w₁, w₀ + w₁) = (Real.sqrt 2 * w₀, Real.sqrt 2 * w₁) := by
  rw [W, if_neg (by decide)]
  apply Prod.ext <;> dsimp
  · field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [show Real.sqrt 2 ^ 2 = (2 : ℝ) by
      exact Real.sq_sqrt (by norm_num)]
    ring
  · field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [show Real.sqrt 2 ^ 2 = (2 : ℝ) by
      exact Real.sq_sqrt (by norm_num)]
    ring
end Auto
