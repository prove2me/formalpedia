-- Prove2me | Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
-- name    : NRR_EMP_VariableBody_Children
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:46:40.586962+00:00
-- url     : https://prove2.me/theorems/cc3ef43f-6576-5e47-86c8-d0c2d7f203e2
-- title:
--   Children
-- statement:
--   Definitions and structural lemmas for Children, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Theorems.hex_b6.hex_e8.Thm_NRR_EMP_VariableBody_canonicalCell_area_eq_target

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
theorem child_lower_bound_pos (hA : 0 < A) (hn : 0 < n) :
    0 < A / (n : ℝ) :=
  div_pos hA (by exact_mod_cast hn)
noncomputable def child
    (z : BodySpace K A × X) (i : Fin n) :
    BodySpace K (A / (n : ℝ)) :=
  ⟨canonicalCell sites hA hn z i, by
    rw [canonicalCell_area_eq_target]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    gcongr
    exact z.1.area_lower⟩
end NRR.EMP.VariableBody


