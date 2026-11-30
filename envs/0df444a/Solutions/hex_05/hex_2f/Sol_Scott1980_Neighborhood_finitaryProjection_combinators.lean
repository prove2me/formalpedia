-- Prove2me | solution 1 for Scott1980.Neighborhood.finitaryProjection_combinators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:06.585568+00:00
-- url     : https://prove2.me/submissions/174dc0fd-7fa7-4850-b580-56b899901d04

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_d1.hex_93.Thm_Scott1980_Neighborhood_finitaryProjection_prodComb
import Theorems.hex_53.hex_18.Thm_Scott1980_Neighborhood_finitaryProjection_sumComb
import Theorems.hex_15.hex_c1.Thm_Scott1980_Neighborhood_finitaryProjection_arrowComb

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U}
    (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (sumComb a b) ∧ IsFinitaryProjection (prodComb a b) ∧
      IsFinitaryProjection (arrowComb a b) :=
  ⟨finitaryProjection_sumComb a b ha hb, finitaryProjection_prodComb a b ha hb,
    finitaryProjection_arrowComb a b ha hb⟩
end Scott1980.Neighborhood
