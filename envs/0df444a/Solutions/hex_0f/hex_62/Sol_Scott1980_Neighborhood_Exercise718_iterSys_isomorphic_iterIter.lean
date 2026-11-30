-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise718.iterSys_isomorphic_iterIter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:10.841206+00:00
-- url     : https://prove2.me/submissions/fa2872aa-c908-4c21-b6aa-50d5f36212d7

import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Theorems.hex_85.hex_21.Thm_Scott1980_Neighborhood_Exercise718_EffectivelyIsomorphic_isomorphic
import Theorems.hex_25.hex_f1.Thm_Scott1980_Neighborhood_Exercise718_iterSys_effectivelyIsomorphic_iterIter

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
    iterSys V ≅ᴰ iterSys (iterSys V) :=
  (iterSys_effectivelyIsomorphic_iterIter P).isomorphic
end Scott1980.Neighborhood.Exercise718
