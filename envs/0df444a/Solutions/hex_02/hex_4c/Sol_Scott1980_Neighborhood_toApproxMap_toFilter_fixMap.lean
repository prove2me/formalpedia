-- Prove2me | solution 1 for Scott1980.Neighborhood.toApproxMap_toFilter_fixMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:46.814202+00:00
-- url     : https://prove2.me/submissions/3856795b-3c3b-493e-a381-d9e69aa7f30d

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) :
    toApproxMap (toFilter (fixMap V)) = fixMap V := by
  have he := (funSpaceEquiv (funSpace V V) V).apply_symm_apply (fixMap V)
  rwa [funSpaceEquiv_apply, funSpaceEquiv_symm_apply] at he
end Scott1980.Neighborhood
