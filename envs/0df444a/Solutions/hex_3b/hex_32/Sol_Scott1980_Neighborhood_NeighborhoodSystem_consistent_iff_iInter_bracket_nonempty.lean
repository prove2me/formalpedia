-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_iInter_bracket_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:40.704052+00:00
-- url     : https://prove2.me/submissions/8a10fe73-554c-4a32-946d-76194f863998

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
import Theorems.hex_af.hex_33.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_iff_bracket_interUpTo_nonempty
import Theorems.hex_97.hex_0a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_Element_mem_interUpTo
import Theorems.hex_cc.hex_34.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_subset


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ ∃ x : V.Element, ∀ i, i < n → x ∈ V.bracket (X i) := by
  rw [V.consistent_iff_bracket_interUpTo_nonempty X hX]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i hi => x.up_mem hx (hX i hi) (V.interUpTo_subset X hi)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, x.mem_interUpTo X (fun i hi => hx i hi)⟩
end Scott1980.Neighborhood.NeighborhoodSystem
