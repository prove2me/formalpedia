-- Prove2me | Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
-- name    : PlanksLean_Overlap_Cells
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:06:38.427463+00:00
-- url     : https://prove2.me/theorems/cd678e6f-0558-57c5-b294-358a222290f0
-- title:
--   Cells
-- statement:
--   Definitions and structural lemmas for Cells, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
namespace Plank
end Plank
variable {ι : Type*} [Fintype ι]
def holeS (P : ι → Plank) (S : Finset ι) : Set Plane := ball 0 1 \ ⋃ k ∈ S, (P k).carrier
def cell (P : ι → Plank) (S A : Finset ι) : Set Plane :=
  {y | ‖y‖ < 1 ∧ ∀ k ∈ S, (k ∈ A → inner ℝ y (P k).n < (P k).a) ∧
    (k ∉ A → (P k).b < inner ℝ y (P k).n)}
end Annulus
end


