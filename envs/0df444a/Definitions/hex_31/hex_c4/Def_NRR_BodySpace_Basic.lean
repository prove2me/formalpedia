-- Prove2me | Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
-- name    : NRR_BodySpace_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:46.053051+00:00
-- url     : https://prove2.me/theorems/31c4d30b-70ff-5ed0-acbc-152141b9f10e
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
namespace NRR
def ConvexSubbody (K : Geometry.ConvexBody Plane) :=
  {C : _root_.ConvexBody Plane // (C : Set Plane) ⊆ (K : Set Plane)}
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
def body (C : ConvexSubbody K) : _root_.ConvexBody Plane := C.1
instance : CoeHead (ConvexSubbody K) (Set Plane) := ⟨fun C => (C.body : Set Plane)⟩
noncomputable def area (C : ConvexSubbody K) : ℝ :=
  (volume (C.body : Set Plane)).toReal
end ConvexSubbody
def BodySpace (K : Geometry.ConvexBody Plane) (A : ℝ) :=
  {C : ConvexSubbody K // A ≤ C.area}
end NRR


