-- Prove2me | solution 1 for Scott1980.Neighborhood.hT_TArrow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:04.844483+00:00
-- url     : https://prove2.me/submissions/a315ed8c-e188-4873-b51e-e374c798afbb

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Theorems.hex_a4.hex_01.Thm_Scott1980_Neighborhood_isFinitaryProjection_cCombinator
import Theorems.hex_91.hex_95.Thm_Scott1980_Neighborhood_tOp_tOpMap
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (a : ApproximableMap U U) (ha : IsFinitaryProjection a) :
    Nonempty (Exercise823.Fix (Exercise823.tOp (tOpMap cCombinator) a) ≃o
      (TArrow a).2.Element) := by
  rw [tOp_tOpMap]
  exact ⟨(arrowComb_elementIso a cCombinator ha isFinitaryProjection_cCombinator).symm⟩
end Scott1980.Neighborhood
