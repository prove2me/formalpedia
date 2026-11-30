-- Prove2me | solution 1 for Scott1980.Neighborhood.V_mem_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:43:42.018949+00:00
-- url     : https://prove2.me/submissions/fe7904d1-94e4-442d-8f47-c72f4d13d295

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Theorems.hex_11.hex_8e.Thm_Scott1980_Neighborhood_generator_nonempty
import Theorems.hex_05.hex_aa.Thm_Scott1980_Neighborhood_generator_eq_levelSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (i : ℕ) : V.mem (generator i) :=
  generator_eq_levelSet i ▸ ⟨i + 1, _, rfl, generator_eq_levelSet i ▸ generator_nonempty i⟩
end Scott1980.Neighborhood
