-- Prove2me | solution 1 for Scott1980.Neighborhood.Example23.scan_append_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:01:22.509852+00:00
-- url     : https://prove2.me/submissions/dc6e760b-1773-4e12-86d0-cced1d144785

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example23
theorem _root_.solution (τ : Str) : scan ([true] ++ τ) = some true :=
  scan_true τ
end Scott1980.Neighborhood.Example23
