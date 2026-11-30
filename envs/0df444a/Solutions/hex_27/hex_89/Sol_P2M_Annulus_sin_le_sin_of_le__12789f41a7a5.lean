-- Prove2me | solution 1 for P2M_Annulus_sin_le_sin_of_le__12789f41a7a5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:58.934842+00:00
-- url     : https://prove2.me/submissions/347fb34e-00b5-42a8-9e81-5be685a4aad5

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
theorem _root_.solution {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    Real.sin x ≤ Real.sin y :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy
end Annulus
