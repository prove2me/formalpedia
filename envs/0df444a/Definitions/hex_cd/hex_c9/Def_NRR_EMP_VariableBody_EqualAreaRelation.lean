-- Prove2me | Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
-- name    : NRR_EMP_VariableBody_EqualAreaRelation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:32:08.676301+00:00
-- url     : https://prove2.me/theorems/cdc93b20-ed87-59be-a7bd-fecff75b7a84
-- title:
--   Equal Area Relation
-- statement:
--   Definitions and structural lemmas for Equal Area Relation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
def NormalizedWeightGraph
    {X : Type*} [TopologicalSpace X]
    (sites : C(X, Config n)) (hA : 0 < A) :
    Set ((BodySpace K A × X) × (Fin n → ℝ)) :=
  {z | IsNormalizedEqualAreaWeight hA z.1.1 (sites z.1.2) z.2}
end NRR.EMP.VariableBody


