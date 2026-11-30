-- Prove2me | Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
-- name    : PlanksLean_Overlap_Carrier
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:07:41.843828+00:00
-- url     : https://prove2.me/theorems/f87db269-3bb2-5b98-bc25-83ccecb43b2f
-- title:
--   Carrier
-- statement:
--   Definitions and structural lemmas for Carrier, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
def carrierBand (Q : Plank) (σ h : ℝ) : Set Plane :=
  {x | |inner ℝ x (J Q.n)| ≤ 3 / 5 * kRho ∧ 0 ≤ σ * (inner ℝ x Q.n - Q.mid) ∧
    σ * (inner ℝ x Q.n - Q.mid) ≤ h}
variable {ι : Type*} [Fintype ι]
end Annulus
end


