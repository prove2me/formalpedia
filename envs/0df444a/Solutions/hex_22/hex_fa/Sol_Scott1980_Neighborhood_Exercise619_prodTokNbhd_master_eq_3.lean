-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise619.prodTokNbhd_master_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:40.288516+00:00
-- url     : https://prove2.me/submissions/ea21d76e-f242-4de4-8d4e-2c4bfacf2d9e

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
theorem solution : prodTokNbhd D₀.master D₁.master = sumTokMaster D₀ D₁ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
