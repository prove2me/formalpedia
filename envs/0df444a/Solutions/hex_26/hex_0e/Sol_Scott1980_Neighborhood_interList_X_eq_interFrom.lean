-- Prove2me | solution 1 for Scott1980.Neighborhood.interList_X_eq_interFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:29.534756+00:00
-- url     : https://prove2.me/submissions/a97b3b4f-7432-4c41-b176-d987c86a2478

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_6f.hex_68.Thm_Scott1980_Neighborhood_mem_interList
import Theorems.hex_30.hex_71.Thm_Scott1980_Neighborhood_mem_interFrom
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution {V : NeighborhoodSystem α} (P : ComputablePresentation V)
    (js : List ℕ) : interList V.master (js.map (fun j => P.X j)) = interFrom P V.master js := by
  apply Set.ext; intro z
  rw [mem_interList, mem_interFrom]
  constructor
  · rintro ⟨hb, hall⟩
    exact ⟨hb, fun j hj => hall (P.X j) (List.mem_map.mpr ⟨j, hj, rfl⟩)⟩
  · rintro ⟨hb, hall⟩
    refine ⟨hb, fun Y hY => ?_⟩
    rw [List.mem_map] at hY
    obtain ⟨j, hj, rfl⟩ := hY
    exact hall j hj
end Scott1980.Neighborhood
