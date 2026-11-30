-- Prove2me | solution 1 for Scott1980.Neighborhood.V_compl_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:43:42.709967+00:00
-- url     : https://prove2.me/submissions/87e70d2f-4b1e-4f4d-8f2e-8e0c866b3515

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Theorems.hex_d4.hex_b3.Thm_Scott1980_Neighborhood_levelSet_compl

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set ℕ} (hX : V.mem X) : Xᶜ = ∅ ∨ V.mem Xᶜ := by
  obtain ⟨k, m, rfl, -⟩ := hX
  rw [levelSet_compl]
  rcases (levelSet _ _).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr ⟨k, _, rfl, h⟩
end Scott1980.Neighborhood
