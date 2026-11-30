-- Prove2me | solution 1 for Annulus.frame_inner_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:09.537424+00:00
-- url     : https://prove2.me/submissions/6695522f-0d78-4774-80ae-f4ef0531fc9f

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
theorem _root_.solution {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    inner ℝ (frame c e p - c) e = p.1 := by
  have h1 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [show frame c e p - c = p.1 • e + p.2 • J e by simp only [frame]; abel]
  simp only [inner_add_left, inner_smul_left, h1, inner_J_self, RCLike.conj_to_real]
  ring
end Annulus
