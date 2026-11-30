-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.NExpr_rooted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:04.638442+00:00
-- url     : https://prove2.me/submissions/8a379dd0-0fd1-4d38-96ba-c55bf17b2dc2

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
import Theorems.hex_8f.hex_8c.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_Cnat

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : NExpr.RootedConst := ⟨nil_mem_Cnat, trivial⟩
end Scott1980.Neighborhood.Exercise619
