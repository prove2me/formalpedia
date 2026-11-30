-- Prove2me | Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
-- name    : HardSphereTreeEdges
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:28:04.193808+00:00
-- url     : https://prove2.me/theorems/74a07601-7457-576d-a928-de4d5259663e
-- title:
--   Hard Sphere Tree Edges
-- statement:
--   Definitions and structural lemmas for Hard Sphere Tree Edges, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereTreeParentEdge {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) : Sym2 (Fin k) :=
  s(hardSphereTreeParent hT i, hardSphereFreeParticleIndex i)
def hardSphereTreeParentEdgeFinset {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) : Finset (Sym2 (Fin k)) :=
  Finset.univ.image (hardSphereTreeParentEdge hT)
end
end HsVirial


