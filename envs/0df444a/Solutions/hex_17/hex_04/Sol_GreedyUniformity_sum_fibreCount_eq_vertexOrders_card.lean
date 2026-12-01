-- Prove2me | solution 1 for GreedyUniformity.sum_fibreCount_eq_vertexOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:04.121689+00:00
-- url     : https://prove2.me/submissions/5d7f5b9e-7997-46ed-95b7-9d4c5ca794ed

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff

attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    (∑ I ∈ maximalIndependentSets G, fibreCount G I) =
      (vertexOrders (V := V)).card := by
  classical
  have hmap :
      ((vertexOrders (V := V) : Finset (List V)) : Set (List V)).MapsTo
        (greedyOutput G) (maximalIndependentSets G) := by
    intro l hl
    have horder : IsVertexOrder l := (mem_vertexOrders_iff).1 hl
    exact (mem_maximalIndependentSets_iff G).2 (greedyOutput_maximal G horder)
  have hsum :=
    Finset.card_eq_sum_card_fiberwise
      (s := vertexOrders (V := V))
      (t := maximalIndependentSets G)
      (f := greedyOutput G) hmap
  simpa [fibreCount, fibre] using hsum.symm
end GreedyUniformity
