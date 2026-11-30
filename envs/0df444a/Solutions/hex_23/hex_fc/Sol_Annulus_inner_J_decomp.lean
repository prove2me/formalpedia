-- Prove2me | solution 1 for Annulus.inner_J_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:34.671038+00:00
-- url     : https://prove2.me/submissions/61ad1db3-454e-4064-b186-e07d6d5af707

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_4f.hex_0e.Thm_Annulus_unit_coord

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {a b : Plane} (hb : ‖b‖ = 1) (c : Plane) :
    inner ℝ (J a) c = inner ℝ (J a) b * inner ℝ b c + inner ℝ a b * inner ℝ (J b) c := by
  have hb' := unit_coord hb
  simp only [inner_eq_coord, J_apply_zero, J_apply_one]
  linear_combination (a 1 * c 0 - a 0 * c 1) * hb'
end Annulus
