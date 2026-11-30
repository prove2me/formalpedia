-- Prove2me | solution 2 for P2M_Scott1980_Neighborhood_proj__comp_diag_3af42e54d98c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:28:42.906125+00:00
-- url     : https://prove2.me/submissions/b05fdee7-b6c4-4fcc-a53c-4ab84445ba9e

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
import Theorems.hex_62.hex_a9.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : (proj₀ V V).comp (diag V) = idMap V :=
  proj₀_comp_paired (idMap V) (idMap V)
end Scott1980.Neighborhood
