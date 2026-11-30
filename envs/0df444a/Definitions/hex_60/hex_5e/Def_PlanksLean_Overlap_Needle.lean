-- Prove2me | Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
-- name    : PlanksLean_Overlap_Needle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:07:40.321862+00:00
-- url     : https://prove2.me/theorems/605e031a-69b8-57f5-b093-97ce9c38f3d1
-- title:
--   Needle
-- statement:
--   Definitions and structural lemmas for Needle, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
variable {ι : Type*}
open Classical in
/-- Outward normal of the constraint of plank `k` for the cell with sign pattern `A`. -/
def outN (P : ι → Plank) (A : Finset ι) (k : ι) : Plane := if k ∈ A then (P k).n else -(P k).n
open Classical in
/-- Offset of the constraint of plank `k` for the cell with sign pattern `A`. -/
def outC (P : ι → Plank) (A : Finset ι) (k : ι) : ℝ := if k ∈ A then (P k).a else -(P k).b
variable [Fintype ι]
end Annulus
end


