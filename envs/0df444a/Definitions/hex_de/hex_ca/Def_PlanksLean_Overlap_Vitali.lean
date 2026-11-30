-- Prove2me | Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
-- name    : PlanksLean_Overlap_Vitali
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:05:19.372414+00:00
-- url     : https://prove2.me/theorems/deca1b90-57db-55d8-b522-888098fd9428
-- title:
--   Vitali
-- statement:
--   Definitions and structural lemmas for Vitali, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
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


