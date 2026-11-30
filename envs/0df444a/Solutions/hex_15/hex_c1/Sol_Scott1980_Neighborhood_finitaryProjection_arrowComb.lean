-- Prove2me | solution 1 for Scott1980.Neighborhood.finitaryProjection_arrowComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:37.288699+00:00
-- url     : https://prove2.me/submissions/72c5db94-94fc-411e-9cd2-65c883ccfd02

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_e8.hex_7e.Thm_Scott1980_Neighborhood_finitary_arrowComb
import Theorems.hex_79.hex_bf.Thm_Scott1980_Neighborhood_isProjection_arrowComb


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)
namespace Scott1980.Neighborhood
theorem _root_.solution (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (arrowComb a b) :=
  ⟨isProjection_arrowComb ha.1 hb.1, finitary_arrowComb a b ha hb⟩
end Scott1980.Neighborhood
