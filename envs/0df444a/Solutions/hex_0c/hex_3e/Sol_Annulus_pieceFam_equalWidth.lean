-- Prove2me | solution 1 for Annulus.pieceFam_equalWidth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:58.762375+00:00
-- url     : https://prove2.me/submissions/1a5dc018-137c-494c-80a5-045a61752bcb

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_0a.hex_2c.Thm_Annulus_piece_width

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    EqualWidth (pieceFam P hw) w := fun _ => piece_width _ hw _
end Annulus
