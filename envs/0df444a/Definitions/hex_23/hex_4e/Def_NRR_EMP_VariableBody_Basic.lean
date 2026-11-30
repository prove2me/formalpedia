-- Prove2me | Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
-- name    : NRR_EMP_VariableBody_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:28:48.674727+00:00
-- url     : https://prove2.me/theorems/234edcc8-dbba-5e62-9c6d-70d8d596db74
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.EMP.VariableBody
noncomputable def solidBody
    {K : Geometry.ConvexBody Plane} {A : ℝ}
    (hA : 0 < A) (C : BodySpace K A) :
    Geometry.ConvexBody Plane :=
  C.toGeometryConvexBody hA
def cellSet
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    Set Plane :=
  PowerDiagram.bodyCellSet (solidBody hA C) s.pts w i
noncomputable def cellArea
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    ℝ :=
  PowerDiagram.bodyCellArea (solidBody hA C) s.pts w i
def IsEqualAreaWeight
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) : Prop :=
  EMP.IsEqualAreaWeight (solidBody hA C) s.pts w
def IsNormalizedEqualAreaWeight
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) : Prop :=
  IsEqualAreaWeight hA C s w ∧ EMP.WeightNormalized w
noncomputable def normalizedWeight
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n) :
    Fin n → ℝ :=
  EMP.normalizedWeight (solidBody hA C) s.pts hn s.injective_pts
end NRR.EMP.VariableBody


