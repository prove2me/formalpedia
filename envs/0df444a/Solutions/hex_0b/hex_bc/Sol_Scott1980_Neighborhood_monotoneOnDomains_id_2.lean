-- Prove2me | solution 2 for Scott1980.Neighborhood.monotoneOnDomains_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:03:12.643797+00:00
-- url     : https://prove2.me/submissions/93636dd1-43c3-4c69-9edd-623490b55243

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe w
namespace Scott1980.Neighborhood
theorem _root_.solution : MonotoneOnDomains (idEndofunctor DomainObj.{w}) := by
  intro α D E h
  exact ⟨rfl, h, HEq.rfl, HEq.rfl⟩
end Scott1980.Neighborhood
