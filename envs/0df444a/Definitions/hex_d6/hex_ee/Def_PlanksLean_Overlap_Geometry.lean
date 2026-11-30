-- Prove2me | Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
-- name    : PlanksLean_Overlap_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:05:07.756699+00:00
-- url     : https://prove2.me/theorems/d6ee763e-6c3f-5124-ac78-781c07d77a06
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
namespace Plank
def crossPt (P Q : Plank) : Plane :=
  P.mid • P.n + ((Q.mid - P.mid * inner ℝ P.n Q.n) / inner ℝ (J P.n) Q.n) • J P.n
end Plank
end Annulus
end


