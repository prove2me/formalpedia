-- Prove2me | solution 1 for Annulus.Plank.abs_mid_le_of_mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:30.186732+00:00
-- url     : https://prove2.me/submissions/00b068d6-e29b-4e75-8e26-ddb9cd079c7b

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P : Plank} {x : Plane} (hx : x ∈ P.carrier) :
    |P.mid| ≤ ‖x‖ + P.width / 2 := by
  rw [P.mem_carrier_iff] at hx
  have h1 : |inner ℝ x P.n| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x P.n; rwa [P.norm_n, mul_one] at this
  have := abs_sub_abs_le_abs_sub P.mid (inner ℝ x P.n)
  rw [abs_sub_comm] at this
  linarith
end Annulus.Plank
