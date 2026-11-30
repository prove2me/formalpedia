-- Prove2me | Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
-- name    : NRR_EMP_VariableBody_HalfspaceCoefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:29:21.572586+00:00
-- url     : https://prove2.me/theorems/532215a6-feb4-5ee0-8b98-f1ed71aafb47
-- title:
--   Halfspace Coefficients
-- statement:
--   Definitions and structural lemmas for Halfspace Coefficients, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
namespace NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)
noncomputable def sepNormal (s : Config n) (i j : Fin n) : Plane :=
  PowerDiagram.sepNormal s.pts i j
noncomputable def sepOffset (s : Config n) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  PowerDiagram.sepOffset s.pts w i j
end NRR.EMP.VariableBody


