-- Prove2me | Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
-- name    : NRR_EMP_VariableBody_AreaVector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:31:33.919677+00:00
-- url     : https://prove2.me/theorems/fbf3cce9-2369-5d6e-b9fe-b8033582ea2d
-- title:
--   Area Vector
-- statement:
--   Definitions and structural lemmas for Area Vector, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
noncomputable def areaVec
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => cellArea hA C s w i
noncomputable def targetArea
    (C : BodySpace K A) (n : ℕ) : ℝ :=
  C.body.area / (n : ℝ)
end NRR.EMP.VariableBody


