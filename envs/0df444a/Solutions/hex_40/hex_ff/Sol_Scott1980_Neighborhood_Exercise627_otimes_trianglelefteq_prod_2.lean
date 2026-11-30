-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise627.otimes_trianglelefteq_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:45.551605+00:00
-- url     : https://prove2.me/submissions/b87a6f9a-8b32-45d1-9146-36248280ba26

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
import Theorems.hex_42.hex_b2.Thm_Scott1980_Neighborhood_Exercise627_otimesTok_subsystem_prodTok
import Theorems.hex_83.hex_44.Thm_Scott1980_Neighborhood_Subsystem_trianglelefteq


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}
namespace Scott1980.Neighborhood.Exercise627
theorem _root_.solution (D₀ D₁ : NeighborhoodSystem Str) :
    otimesTok D₀ D₁ ⊴ prodTok D₀ D₁ :=
  (otimesTok_subsystem_prodTok D₀ D₁).trianglelefteq
end Scott1980.Neighborhood.Exercise627
