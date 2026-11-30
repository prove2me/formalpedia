-- Prove2me | Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
-- name    : PlanksLean_Overlap_Pruning
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:09:02.826581+00:00
-- url     : https://prove2.me/theorems/53d8c684-615d-53d1-b954-9a3d94fb1189
-- title:
--   Pruning
-- statement:
--   Definitions and structural lemmas for Pruning, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Pruning.lean

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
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


