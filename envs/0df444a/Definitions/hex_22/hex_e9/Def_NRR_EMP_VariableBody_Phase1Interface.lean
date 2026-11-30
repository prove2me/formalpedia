-- Prove2me | Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
-- name    : NRR_EMP_VariableBody_Phase1Interface
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:46:14.441133+00:00
-- url     : https://prove2.me/theorems/22e9d192-705c-536f-b8f2-2269bfa740d0
-- title:
--   Phase1 Interface
-- statement:
--   Definitions and structural lemmas for Phase1 Interface, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Phase1Interface.lean

import Definitions.hex_ae.hex_dd.Def_NRR_BodySpace
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR.Geometry
namespace NRR.EMP.VariableBody
abbrev SiteFamily (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(X, Config n)
abbrev Param
    (K : Geometry.ConvexBody Plane) (A : ℝ)
    (X : Type*) :=
  BodySpace K A × X
end NRR.EMP.VariableBody


