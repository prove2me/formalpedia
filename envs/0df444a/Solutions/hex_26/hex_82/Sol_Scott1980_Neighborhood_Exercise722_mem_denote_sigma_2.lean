-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.mem_denote_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:27.187877+00:00
-- url     : https://prove2.me/submissions/4f1d4bdf-afcc-4a49-b598-30709a1fe8e5

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (w : List Bool) : w ∈ denote .sigma := Set.mem_univ w
end Scott1980.Neighborhood.Exercise722
