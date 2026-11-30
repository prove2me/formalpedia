-- Prove2me | solution 1 for Annulus.norm_frame_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:01.407531+00:00
-- url     : https://prove2.me/submissions/3a6bd719-ad39-42d2-b987-01676d041ec6

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_fd.hex_fb.Thm_Annulus_norm_sq_frame
public import Theorems.hex_37.hex_ca.Thm_Annulus_frame_inner_e
public import Theorems.hex_ae.hex_c8.Thm_Annulus_frame_inner_Je

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    ‖frame c e p - c‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [norm_sq_frame he, frame_inner_e he, frame_inner_Je he]
end Annulus
