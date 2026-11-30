-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.expHom_comp_expInv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:19.841543+00:00
-- url     : https://prove2.me/submissions/bbae930a-71e2-49cc-ace4-db7cbd6c97a1

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (N : ScottSys) (hN : ([] : Str) ∈ N.sys.master) :
    (expHom N hN).comp (expInv N hN) = idMap (Exp N hN).sys := by
  have h := congrArg (Subtype.val) (ExpIso N hN).inv_hom_id
  exact h
end Scott1980.Neighborhood.Exercise619
