-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise624.master_Gsol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:14.825963+00:00
-- url     : https://prove2.me/submissions/3ff19f58-31f2-4ff1-9afd-e718be15ea3a

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
theorem solution : (Gsol Dsol Esol).sys.master = gTok GammaD GammaE := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
