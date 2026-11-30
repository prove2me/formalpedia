-- Prove2me | Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
-- name    : NRR_EMP_VariableBody_NormalizedWeightContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:41:04.362117+00:00
-- url     : https://prove2.me/theorems/d29e8b2f-5b36-5d36-bc80-5cff80e368b8
-- title:
--   Normalized Weight Continuity
-- statement:
--   Definitions and structural lemmas for Normalized Weight Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Theorems.hex_2b.hex_5b.Thm_NRR_EMP_VariableBody_normalizedWeight_abs_le

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
noncomputable def normalizedWeightBox
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) :
    WeightBox n (weightBound K sites) :=
  ⟨normalizedWeight hA hn z.1 (sites z.2), by
    intro i
    exact normalizedWeight_abs_le
      (K := K) (A := A) (n := n)
      sites hA hn z.1 z.2 i⟩
end NRR.EMP.VariableBody


