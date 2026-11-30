-- Prove2me | solution 1 for Annulus.inner_J_comm_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:16.461229+00:00
-- url     : https://prove2.me/submissions/21a470f0-7418-44de-92ff-cb219e91cfb2

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (a b : Plane) : |inner ℝ (J a) b| = |inner ℝ (J b) a| := by
  simp only [inner_eq_coord, J_apply_zero, J_apply_one]
  rw [← abs_neg]; ring_nf
end Annulus
