-- Prove2me | solution 2 for Scott1980.Neighborhood.DprimeUCode_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:13:06.747288+00:00
-- url     : https://prove2.me/submissions/fdb283c4-e453-4f10-932e-a354800aa66a

import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem solution : (DprimeUCode P).IsEffectivelyGiven := by
  exact ⟨DprimeUCodePresentation P⟩
