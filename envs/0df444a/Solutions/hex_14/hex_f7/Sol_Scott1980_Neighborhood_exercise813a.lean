-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise813a
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:19:01.173989+00:00
-- url     : https://prove2.me/submissions/72dd8e0d-0349-4878-be6d-5c7be85a81cc

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem solution : U ≅ᴰ V := by
  exact ⟨Exercise718.EffectiveIso.toDomainIso effectiveIso812_UV⟩
