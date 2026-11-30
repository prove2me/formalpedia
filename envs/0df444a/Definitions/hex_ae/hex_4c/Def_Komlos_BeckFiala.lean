-- Prove2me | Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
-- name    : Komlos_BeckFiala
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:43:22.04642+00:00
-- url     : https://prove2.me/theorems/ae4c1e9e-cad5-5109-9f36-a1aa90182c98
-- title:
--   Beck Fiala
-- statement:
--   Definitions and structural lemmas for Beck Fiala, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
lemma edgeSet_finite (hV : V(H).Finite) : E(H).Finite :=
  hV.finite_subsets.subset edgeSet_subset_powerset_vertexSet
open Classical in
/-- The incidence matrix of a hypergraph with finitely many vertices: its rows are indexed by
the edges, its columns by the vertices, and an entry is `1` when the vertex lies in the edge
and `0` otherwise. -/
noncomputable def incidenceMatrix (H : Hypergraph α) (hV : V(H).Finite) :
    Matrix (edgeSet_finite hV).toFinset hV.toFinset ℝ :=
  Matrix.of fun e x ↦ if (x : α) ∈ (e : Set α) then 1 else 0
end Hypergraph


