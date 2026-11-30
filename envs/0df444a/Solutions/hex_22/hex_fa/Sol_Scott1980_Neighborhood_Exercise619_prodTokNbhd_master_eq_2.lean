-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.prodTokNbhd_master_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:05.838419+00:00
-- url     : https://prove2.me/submissions/31941747-3d21-4a2d-a7d4-f04cd2b2a7a0

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : prodTokNbhd D₀.master D₁.master = sumTokMaster D₀ D₁ := rfl
end Scott1980.Neighborhood.Exercise619
