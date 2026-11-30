-- Prove2me | solution 1 for Psi.area_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T23:35:50.706131+00:00
-- url     : https://prove2.me/submissions/be2a3c07-e3a0-47ac-9900-3336ba54a166

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
import Theorems.hex_4d.hex_38.Thm_Psi_area_eq_areaH
import Theorems.hex_55.hex_bd.Thm_Psi_area_reconstruct
import Theorems.hex_2d.hex_73.Thm_Psi_isDyckAux_iff
import Theorems.hex_5a.hex_6c.Thm_Psi_isDyck_sandwich
import Theorems.hex_49.hex_39.Thm_Psi_runHeight_append
import Theorems.hex_db.hex_39.Thm_Psi_validFrom_append


set_option autoImplicit true
open Psi
namespace Psi
theorem _root_.solution (a b : ℕ) (rho rho' : List Bool) (hb : 1 ≤ b)
    (hnoDD : hasDD rho = false)
    (hbd : stEast rho false = false → rho'.head? = some true)
    (hpi : IsDyck (rho ++ rho')) :
    area ((List.replicate a [true, false]).flatten ++ [true] ++ rho
      ++ List.replicate b true ++ List.replicate (b + 1) false ++ rho')
      = numN rho + area (rho ++ rho') := by
  have hpiV : validFrom (rho ++ rho') 0 := ((isDyckAux_iff _ 0).mp hpi).1
  have hpiE : runHeight (rho ++ rho') 0 = 0 := ((isDyckAux_iff _ 0).mp hpi).2
  have hvrho : validFrom rho 0 := ((validFrom_append rho rho' 0).mp hpiV).1
  have hvrho' : validFrom rho' (runHeight rho 0) := ((validFrom_append rho rho' 0).mp hpiV).2
  have he : runHeight rho' (runHeight rho 0) = 0 := by rw [← runHeight_append]; exact hpiE
  have hdyckP : validFrom ((List.replicate a [true, false]).flatten ++ [true] ++ rho
      ++ List.replicate b true ++ List.replicate (b + 1) false ++ rho') 0 :=
    ((isDyckAux_iff _ 0).mp (isDyck_sandwich a b rho rho' hvrho hvrho' he)).1
  have h1 := area_eq_areaH _ hdyckP
  have h2 := area_eq_areaH (rho ++ rho') hpiV
  have h3 := area_reconstruct a b rho rho' hb hnoDD hbd
  have key : (area ((List.replicate a [true, false]).flatten ++ [true] ++ rho
      ++ List.replicate b true ++ List.replicate (b + 1) false ++ rho') : Int)
      = (numN rho : Int) + area (rho ++ rho') := by
    rw [h1, h3, ← h2]
  exact_mod_cast key
end Psi
