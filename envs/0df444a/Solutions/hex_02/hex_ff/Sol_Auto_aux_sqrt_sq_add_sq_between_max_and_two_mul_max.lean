-- Prove2me | solution 1 for Auto.aux_sqrt_sq_add_sq_between_max_and_two_mul_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:42.558592+00:00
-- url     : https://prove2.me/submissions/3e9c68b1-3f16-44dc-bc12-e434d77fabd7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sqrt (x ^ 2 + y ^ 2) ≤ 2 * max x y := by
  let M : ℝ := max x y
  have hM : 0 ≤ M := by
    dsimp [M]
    exact le_max_of_le_left hx
  have hsum : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hM_sq : M ^ 2 ≤ x ^ 2 + y ^ 2 := by
    dsimp [M]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      nlinarith [sq_nonneg x]
    · rw [max_eq_left hyx]
      nlinarith [sq_nonneg y]
  have hxM : x ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hyM : y ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hx_sq : x ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hx hM).mpr hxM
  have hy_sq : y ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hy hM).mpr hyM
  constructor
  · apply (sq_le_sq₀ hM (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hsum]
    exact hM_sq
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hsum]
    nlinarith
end Auto
