-- Prove2me | solution 1 for WassermanFaust.SignedGraph.IsBalanced.isClusterable
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:14:17.404046+00:00
-- url     : https://prove2.me/submissions/2530279a-01e1-41cb-bb50-e59f76c231e1

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_21.hex_4e.Thm_WassermanFaust_SignedGraph_isBalanced_iff_exists_bipartition

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (hS : S.IsBalanced) : S.IsClusterable := by
  obtain ⟨A, hA⟩ := isBalanced_iff_exists_bipartition.mp hS
  refine ⟨⟨fun u v => (u ∈ A ↔ v ∈ A), ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩,
    fun u v huv => ?_⟩
  rw [hA u v huv]
  show (u ∈ A ↔ v ∉ A) ↔ ¬ (u ∈ A ↔ v ∈ A)
  tauto
