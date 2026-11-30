-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.master_Fsol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:15.32137+00:00
-- url     : https://prove2.me/submissions/2c73befa-56fa-4bf4-a7a4-f8b5c2f9935d

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution : (Fsol Dsol Esol).sys.master = fTok GammaD GammaE := rfl
end Scott1980.Neighborhood.Exercise624
