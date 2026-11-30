-- Prove2me | solution 1 for Scott1980.Neighborhood.translateApp_hasType
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:43.521248+00:00
-- url     : https://prove2.me/submissions/f444ae7a-b2f5-4d94-8d6a-605e312ac902

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem solution {a b f : ApproximableMap E E} (hsandwich : b.comp (f.comp a) = f)
    {x : E.Element} (hx : a.toElementMap x = x) :
    b.toElementMap (f.toElementMap x) = f.toElementMap x := by
  calc b.toElementMap (f.toElementMap x)
      = b.toElementMap (f.toElementMap (a.toElementMap x)) := by rw [hx]
    _ = ((b.comp f).comp a).toElementMap x := by rw [← toElementMap_comp, ← toElementMap_comp]
    _ = (b.comp (f.comp a)).toElementMap x := by rw [comp_assoc]
    _ = f.toElementMap x := by rw [hsandwich]
