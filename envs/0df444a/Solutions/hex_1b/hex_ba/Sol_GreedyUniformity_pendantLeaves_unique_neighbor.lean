-- Prove2me | solution 1 for GreedyUniformity.pendantLeaves_unique_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:59:58.168563+00:00
-- url     : https://prove2.me/submissions/af14d371-8401-4e9c-98b4-c9cae43a83cd

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_cd.hex_48.Thm_GreedyUniformity_degree_one_adj_unique
public import Theorems.hex_a7.hex_b9.Thm_GreedyUniformity_pendantLeaves_degree_one

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {y z w t : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hw : w ∈ pendantLeaves G y z) (hwt : G.Adj w t) :
    t = y := by
  apply degree_one_adj_unique G (pendantLeaves_degree_one G hleaf hw)
  · exact G.adj_symm ((mem_pendantLeaves_iff G).1 hw).2
  · exact hwt
end GreedyUniformity
