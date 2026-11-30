-- Prove2me | solution 1 for Annulus.abs_inner_J_outN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:52.815767+00:00
-- url     : https://prove2.me/submissions/88d70173-228f-467b-bed4-2c4a35187354

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
namespace Annulus
theorem _root_.solution (P : ι → Plank) (A : Finset ι) (k : ι) (u : Plane) :
    |inner ℝ u (outN P A k)| = |inner ℝ u (P k).n| := by
  unfold outN; split_ifs <;> simp [inner_neg_right]
end Annulus
