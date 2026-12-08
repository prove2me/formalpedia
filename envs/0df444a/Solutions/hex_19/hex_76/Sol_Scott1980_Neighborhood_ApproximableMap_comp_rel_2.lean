-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.comp_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:55:47.70239+00:00
-- url     : https://prove2.me/submissions/c336538d-cca9-46c7-a946-d178aaeb04ce

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
theorem solution {g : ApproximableMap V₁ V₂} {f : ApproximableMap V₀ V₁} {X : Set α}
    {Z : Set γ} : (g.comp f).rel X Z ↔ ∃ Y, f.rel X Y ∧ g.rel Y Z := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
