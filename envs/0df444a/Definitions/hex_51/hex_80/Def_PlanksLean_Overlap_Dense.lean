-- Prove2me | Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
-- name    : PlanksLean_Overlap_Dense
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:07:48.638898+00:00
-- url     : https://prove2.me/theorems/51807433-4ca6-55f7-962d-3f5993ac7bb9
-- title:
--   Dense
-- statement:
--   Definitions and structural lemmas for Dense, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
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


