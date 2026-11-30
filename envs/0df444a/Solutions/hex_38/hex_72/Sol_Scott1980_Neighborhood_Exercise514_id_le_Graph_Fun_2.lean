-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise514.id_le_Graph_Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:40.347828+00:00
-- url     : https://prove2.me/submissions/cb368669-8d3e-4cae-b5e9-e8f880ab7895

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Theorems.hex_8d.hex_29.Thm_Scott1980_Neighborhood_Exercise514_tag_surjective

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise514
theorem _root_.solution (u : Set ℕ) : u ⊆ Graph (Fun u) := by
  intro c hc
  obtain ⟨ns, m, hceq⟩ := tag_surjective c
  refine ⟨ns, m, hceq.symm, ?_⟩
  exact ⟨ns, fun n hn => hn, by rw [hceq]; exact hc⟩
end Scott1980.Neighborhood.Exercise514
