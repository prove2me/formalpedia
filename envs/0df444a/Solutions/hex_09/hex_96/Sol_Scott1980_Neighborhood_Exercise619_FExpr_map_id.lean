-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.FExpr.map_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:44.709331+00:00
-- url     : https://prove2.me/submissions/fef9943f-98ed-44b5-a3f6-73e3ecb86f24

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_65.hex_68.Thm_Scott1980_Neighborhood_Exercise619_sumMapTok_id
import Theorems.hex_bc.hex_07.Thm_Scott1980_Neighborhood_Exercise619_prodMapTok_id

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace FExpr
theorem _root_.solution : (T : FExpr) → (X : ScottSys) → T.map (idMap X.sys) = idMap (T.obj X).sys
  | .const D, _ => rfl
  | .var, _ => rfl
  | .sum T₀ T₁, X => by
      show sumMapTok (T₀.map (idMap X.sys)) (T₁.map (idMap X.sys))
          = idMap ((T₀.obj X).sum (T₁.obj X)).sys
      rw [solution T₀ X, solution T₁ X, sumMapTok_id]
  | .prod T₀ T₁, X => by
      show prodMapTok (T₀.map (idMap X.sys)) (T₁.map (idMap X.sys))
          = idMap ((T₀.obj X).prod (T₁.obj X)).sys
      rw [solution T₀ X, solution T₁ X, prodMapTok_id]
end FExpr
end Scott1980.Neighborhood.Exercise619
