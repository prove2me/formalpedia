-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise119.not_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:25.428134+00:00
-- url     : https://prove2.me/submissions/91b93da1-940c-4129-a5f0-5aa785b0dccf

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
import Theorems.hex_a7.hex_b4.Thm_Scott1980_Neighborhood_Exercise119_a_inter_b
import Theorems.hex_18.hex_c2.Thm_Scott1980_Neighborhood_Exercise119_one_not_mem

set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise119
theorem _root_.solution : ¬ notPositiveSystem.IsPositive := by
  intro h
  have hab := h (X := a) (Y := b) mem_a mem_b
  rw [a_inter_b] at hab
  exact one_not_mem (hab.mpr ⟨1, rfl⟩)
end Scott1980.Neighborhood.Exercise119
