-- Prove2me | Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
-- name    : PlanksLean_Overlap_EqualWidth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:09:40.614137+00:00
-- url     : https://prove2.me/theorems/5718a3e4-bab2-51ed-ac0b-f5838f0c56d2
-- title:
--   Equal Width
-- statement:
--   Definitions and structural lemmas for Equal Width, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
variable {ι : Type*} [Fintype ι]
def cEq : ℝ := kGamma * kRho ^ 2 / (8000 * (25 / kDelta + 1))
end Annulus
end


