-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.MExpr_rooted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:06.707329+00:00
-- url     : https://prove2.me/submissions/fe0cdbc2-819a-4735-9917-be737d5f634d

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
import Theorems.hex_85.hex_24.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_Cone

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : MExpr.RootedConst := ⟨nil_mem_Cone, trivial⟩
end Scott1980.Neighborhood.Exercise619
