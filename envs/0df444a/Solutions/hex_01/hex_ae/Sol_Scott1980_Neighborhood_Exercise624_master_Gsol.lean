-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.master_Gsol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:18.673921+00:00
-- url     : https://prove2.me/submissions/008b7b45-c97b-4e78-8609-1141e30c2afd

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution : (Gsol Dsol Esol).sys.master = gTok GammaD GammaE := rfl
end Scott1980.Neighborhood.Exercise624
