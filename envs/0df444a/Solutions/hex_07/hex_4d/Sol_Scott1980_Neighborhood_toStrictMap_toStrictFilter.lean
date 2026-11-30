-- Prove2me | solution 1 for Scott1980.Neighborhood.toStrictMap_toStrictFilter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:45:48.48616+00:00
-- url     : https://prove2.me/submissions/aa3b52b4-0970-4453-94f0-5f22f482fab7

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
namespace Scott1980.Neighborhood
theorem _root_.solution {α β : Type*} {V₀ : NeighborhoodSystem α}
    {V₁ : NeighborhoodSystem β} (f : StrictMap V₀ V₁) :
    toStrictMap (toStrictFilter f) = f :=
  (strictFunEquiv V₀ V₁).right_inv f
end Scott1980.Neighborhood
