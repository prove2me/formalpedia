-- Prove2me | solution 1 for Scott1980.Neighborhood.idEndofunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:02.229146+00:00
-- url     : https://prove2.me/submissions/1394c1f3-1761-4434-80e1-c2f469275a92

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
namespace Scott1980.Neighborhood
theorem _root_.solution {Obj : Type u} [Category Obj] (X : Obj) :
    (idEndofunctor Obj).obj X = X := rfl
end Scott1980.Neighborhood
