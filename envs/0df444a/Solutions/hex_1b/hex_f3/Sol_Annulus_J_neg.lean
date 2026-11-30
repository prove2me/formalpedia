-- Prove2me | solution 1 for Annulus.J_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:06.790331+00:00
-- url     : https://prove2.me/submissions/1cef3ac2-8191-4a24-bfc4-982cd0a7b439

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (x : Plane) : J (-x) = -J x := by
  apply ext_coord <;> simp
end Annulus
