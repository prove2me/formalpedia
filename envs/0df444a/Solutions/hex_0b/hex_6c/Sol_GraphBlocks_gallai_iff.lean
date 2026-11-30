-- Prove2me | solution 1 for GraphBlocks.gallai_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:28.925238+00:00
-- url     : https://prove2.me/submissions/1919fa11-79b3-4e6e-988a-c289378d9479

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_d0.hex_68.Thm_GraphBlocks_witness_iff

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] :
    (∀ B : Set V, IsBlock G B →
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∨
          ∃ n, Odd n ∧ Nonempty (G.induce B ≃g cycleGraph n)) ↔
      ¬ ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by
  constructor
  · intro h hw
    obtain ⟨B, hB, hK, hC⟩ := (witness_iff G).1 hw
    rcases h B hB with hK' | ⟨n, hn, ⟨e⟩⟩
    · exact hK hK'
    · exact (hC n hn).false e
  · intro h B hB
    by_cases hK : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y
    · exact Or.inl hK
    · right
      by_contra hC
      exact h ((witness_iff G).2 ⟨B, hB, hK, fun n hn => ⟨fun e => hC ⟨n, hn, ⟨e⟩⟩⟩⟩)
end GraphBlocks
