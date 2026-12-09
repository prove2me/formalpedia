-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case1_Fu_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:35:37.783777+00:00
-- url     : https://prove2.me/submissions/4024302c-1ee9-4403-8a2b-320648eb2f59

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : AbelianGroup α) (e u : α)
    (he : G.add e e = G.zero) :
    G.add (G.add (G.add G.zero e) u) (G.add e (G.neg u)) = G.zero := by
  rw [G.zero_add]
  rw [G.add_assoc e u (G.add e (G.neg u))]
  rw [G.add_comm e (G.neg u)]
  rw [← G.add_assoc u (G.neg u) e]
  rw [G.add_neg, G.zero_add, he]
