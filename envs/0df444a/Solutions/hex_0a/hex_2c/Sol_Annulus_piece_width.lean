-- Prove2me | solution 1 for Annulus.piece_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:58.144158+00:00
-- url     : https://prove2.me/submissions/c1be32b9-b04c-41b0-a768-daac5703bccb

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) (j : ℕ) : (piece Q hw j).width = w := by
  simp [piece, Plank.width]
end Annulus
