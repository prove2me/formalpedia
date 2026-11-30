-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:17.526245+00:00
-- url     : https://prove2.me/submissions/8b71083c-4004-436e-b5a2-7f3ea0dfbe24

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
namespace Scott1980.Neighborhood.Exercise713.InclStructure
theorem _root_.solution : ∃ m, ∀ n, I.INCL n m := ⟨I.topIdx, I.topIdx_spec⟩
end Scott1980.Neighborhood.Exercise713.InclStructure
