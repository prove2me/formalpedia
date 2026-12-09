-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.elem2_coset_pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:36:11.060714+00:00
-- url     : https://prove2.me/submissions/979a7769-33db-448c-9493-178b9869b39e

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : ElemAbelian2 α) (g a b : α) :
    G.add (G.add g a) (G.add g b) = G.add a b := by
  rw [G.add_assoc g a (G.add g b)]
  rw [G.add_comm a (G.add g b)]
  rw [← G.add_assoc g (G.add g b) a]
  rw [← G.add_assoc g g b]
  rw [G.add_self, G.zero_add, G.add_comm]
