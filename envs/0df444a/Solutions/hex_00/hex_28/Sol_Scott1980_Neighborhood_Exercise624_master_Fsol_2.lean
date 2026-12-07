-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise624.master_Fsol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:14.809166+00:00
-- url     : https://prove2.me/submissions/6790cb25-d9db-4cb4-8c61-f3c001b78708

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
theorem solution : (Fsol Dsol Esol).sys.master = fTok GammaD GammaE := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
