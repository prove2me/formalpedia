-- Prove2me | Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
-- name    : PlanksLean_Overlap_DenseDisk
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:06:30.773827+00:00
-- url     : https://prove2.me/theorems/c7d0e66f-5ba8-51fc-95db-0f0bf3ba9a3b
-- title:
--   Dense Disk
-- statement:
--   Definitions and structural lemmas for Dense Disk, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
variable {ι : Type*} [Fintype ι]
end Annulus
end


