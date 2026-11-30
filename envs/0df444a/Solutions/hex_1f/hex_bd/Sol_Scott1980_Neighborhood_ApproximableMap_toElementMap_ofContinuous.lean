-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.toElementMap_ofContinuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:13:10.412894+00:00
-- url     : https://prove2.me/submissions/6adb148c-1d20-4e1f-8dbf-281bb07289d1

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Theorems.hex_ac.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iff_principal_of_continuous
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_0b.hex_21.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mem_iff_principal
import Theorems.hex_93.hex_81.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofMono_principal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (c : V₀.Element → V₁.Element) (hc : Continuous c)
    (x : V₀.Element) : (ofContinuous c hc).toElementMap x = c x := by
  apply Element.ext
  intro Y
  rw [toElementMap_mem_iff_principal, NeighborhoodSystem.mem_iff_principal_of_continuous hc]
  constructor
  · rintro ⟨X, hxX, hmem⟩
    refine ⟨X, hxX, ?_⟩
    rwa [ofContinuous, toElementMap_ofMono_principal] at hmem
  · rintro ⟨X, hxX, hmem⟩
    refine ⟨X, hxX, ?_⟩
    rwa [ofContinuous, toElementMap_ofMono_principal]
end Scott1980.Neighborhood.ApproximableMap
