-- Prove2me | solution 1 for Annulus.isOpen_denseRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:30.060051+00:00
-- url     : https://prove2.me/submissions/f6067990-00a8-4e21-a2cc-508d129b88f3

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (δ : ℝ) : IsOpen (denseRegion P δ) := by
  unfold denseRegion
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
end Annulus
