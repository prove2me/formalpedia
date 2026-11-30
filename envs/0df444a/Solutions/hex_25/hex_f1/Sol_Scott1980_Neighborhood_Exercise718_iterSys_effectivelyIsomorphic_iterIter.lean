-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise718.iterSys_effectivelyIsomorphic_iterIter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:54.235181+00:00
-- url     : https://prove2.me/submissions/2d6851bb-b17a-42fd-8e29-55dc400597c9

import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise718
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}
variable {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)
variable {P}
namespace Scott1980.Neighborhood.Exercise718
theorem _root_.solution (P : ComputablePresentation V) :
    EffectivelyIsomorphic (iterPresentation P) (iterPresentation (iterPresentation P)) :=
  ⟨iterIterEffectiveIso P⟩
end Scott1980.Neighborhood.Exercise718
