-- Prove2me | solution 1 for Annulus.Plank.eq_of_mem_centerLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:50.248272+00:00
-- url     : https://prove2.me/submissions/52199279-0abe-4aaa-b00f-85eb2b2877f2

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P : Plank} {x : Plane} (hx : x ∈ P.centerLine) :
    x = P.mid • P.n + inner ℝ x (J P.n) • J P.n := by
  have := decomp_frame P.norm_n x
  rw [mem_centerLine.1 hx] at this
  exact this
end Annulus.Plank
