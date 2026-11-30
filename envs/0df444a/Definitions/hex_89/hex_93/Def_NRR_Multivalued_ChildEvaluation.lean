-- Prove2me | Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
-- name    : NRR_Multivalued_ChildEvaluation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:55:06.179848+00:00
-- url     : https://prove2.me/theorems/89937659-eb0e-5556-afba-442a295f5bfc
-- title:
--   Child Evaluation
-- statement:
--   Definitions and structural lemmas for Child Evaluation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ChildEvaluation.lean

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
set_option autoImplicit true
open NRR.Geometry
namespace NRR
namespace NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
noncomputable def childEval
    (sites : EMP.VariableBody.SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    (φ : NiceMV (BodySpace K (A / (n : ℝ))))
    (z : (BodySpace K A × X) × SignedInterval)
    (i : Fin n) : ℝ :=
  φ.eval
    (EMP.VariableBody.child sites hA hn z.1 i)
    z.2
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))
def allChildrenZeroSet
    (sites : EMP.VariableBody.SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    (φ : NiceMV (BodySpace K (A / (n : ℝ)))) :
    Set ((BodySpace K A × X) × SignedInterval) :=
  {z | ∀ i, φ.Zero
    (EMP.VariableBody.child sites hA hn z.1 i) z.2}
end NiceMV
end NRR


