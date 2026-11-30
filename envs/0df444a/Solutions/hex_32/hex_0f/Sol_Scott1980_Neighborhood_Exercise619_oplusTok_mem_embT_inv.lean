-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.oplusTok_mem_embT_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:55.827366+00:00
-- url     : https://prove2.me/submissions/9f205056-e5d3-4693-b186-a501aaa3c350

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution {W : Set Str} (h : (oplusTok D₀ D₁ h₀ h₁).mem (embBit true W)) :
    D₁.mem W := by
  rcases h with h0 | ⟨X, hX, -, heq⟩ | ⟨Y, hY, -, heq⟩
  · exact absurd (h0.symm ▸ nil_mem_sumTokMaster) nil_not_mem_embBit
  · exact absurd heq.symm (embBit_ne (show (false : Bool) ≠ true by decide) (h₀ X hX))
  · rw [embBit_injective heq]; exact hY
end Scott1980.Neighborhood.Exercise619
