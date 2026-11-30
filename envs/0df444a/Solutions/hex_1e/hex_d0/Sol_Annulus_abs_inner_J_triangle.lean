-- Prove2me | solution 1 for Annulus.abs_inner_J_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:33.249751+00:00
-- url     : https://prove2.me/submissions/118e0f46-4d6f-4f6e-88ce-da848d38ef97

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_23.hex_fc.Thm_Annulus_inner_J_decomp

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : Plane)
    (hc : ‖c‖ = 1) :
    |inner ℝ (J a) c| ≤ |inner ℝ (J a) b| + |inner ℝ (J b) c| := by
  rw [inner_J_decomp hb c]
  have h1 : |inner ℝ b c| ≤ 1 := by
    have := abs_real_inner_le_norm b c; rwa [hb, hc, mul_one] at this
  have h2 : |inner ℝ a b| ≤ 1 := by
    have := abs_real_inner_le_norm a b; rwa [ha, hb, mul_one] at this
  calc |inner ℝ (J a) b * inner ℝ b c + inner ℝ a b * inner ℝ (J b) c|
      ≤ |inner ℝ (J a) b * inner ℝ b c| + |inner ℝ a b * inner ℝ (J b) c| := abs_add_le _ _
    _ = |inner ℝ (J a) b| * |inner ℝ b c| + |inner ℝ a b| * |inner ℝ (J b) c| := by
        rw [abs_mul, abs_mul]
    _ ≤ |inner ℝ (J a) b| * 1 + 1 * |inner ℝ (J b) c| := by
        gcongr
    _ = _ := by ring
end Annulus
