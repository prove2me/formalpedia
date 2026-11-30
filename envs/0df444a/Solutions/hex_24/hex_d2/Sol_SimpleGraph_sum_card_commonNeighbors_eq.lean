-- Prove2me | solution 1 for SimpleGraph.sum_card_commonNeighbors_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:33:14.037303+00:00
-- url     : https://prove2.me/submissions/6e9b0585-ce51-4f31-9a96-eef6ea590404

module
public import Definitions.hex_eb.hex_bb.Def_RamseyReservoir_Bireservoir
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Definitions.hex_c2.hex_92.Def_RamseyReservoir_Book
public import Theorems.hex_9e.hex_d7.Thm_SimpleGraph_sum_card_commonNeighbors_eq_card_orderedTriangles
public import Theorems.hex_8a.hex_be.Thm_SimpleGraph_card_orderedTriangles

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
namespace SimpleGraph
theorem _root_.solution [DecidableEq V] :
    ∑ u, ∑ v ∈ G.neighborFinset u, Fintype.card (G.commonNeighbors u v) =
      6 * #(G.cliqueFinset 3) := by
  rw [sum_card_commonNeighbors_eq_card_orderedTriangles, card_orderedTriangles]
end SimpleGraph
