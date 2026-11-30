-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.flat_no_three_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:18:24.450972+00:00
-- url     : https://prove2.me/submissions/ccced510-76e1-433b-a86e-8179949ad66a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_75.hex_b4.Thm_Scott1980_Neighborhood_Exercise115_flat_classify
import Theorems.hex_a0.hex_da.Thm_Scott1980_Neighborhood_Exercise115_flat_atom_maximal
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : ¬ ∃ a b c : flat.Element, a < b ∧ b < c := by
  rintro ⟨a, b, c, hab, hbc⟩
  rcases flat_classify b with rfl | ⟨n, rfl⟩
  · exact absurd (le_antisymm hab.le (flat.bot_le a)) (ne_of_lt hab)
  · exact (ne_of_lt hbc) (flat_atom_maximal n c hbc.le).symm
end Scott1980.Neighborhood.Exercise115
