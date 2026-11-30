-- Prove2me | solution 1 for Auto.aux_reduction_hzero_bump_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:31.951855+00:00
-- url     : https://prove2.me/submissions/e2060943-eaab-4a82-9f79-96bc618b0638

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_53.hex_b5.Thm_Auto_aux_bumpTriangleReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (t0 t1 w1 p : ℝ) (ht0 : 0 < t0)
    (ht1 : 0 < t1) :
    scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
        scaledBracketBumpReal (7 / 6 : ℝ) t0 w1 *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by
  have hraw := aux_bumpTriangleReal
    (c₀ := (1 / 2 : ℝ)) (c₁ := (1 / 2 : ℝ))
    (u := w1 + p) (v := w1 - p) (w := w1)
    (s₀ := t0) (s₁ := t1) (n₀ := (7 / 6 : ℝ)) (n₁ := (7 / 6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1 (by ring)
  have hC : C_bumpTriangle (1 / 2 : ℝ) (1 / 2 : ℝ) (7 / 6 : ℝ) (7 / 6 : ℝ) = 1 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde]
  rw [hC] at hraw
  simpa using hraw
end Auto
