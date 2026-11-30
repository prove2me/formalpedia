-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:23:39.345133+00:00
-- url     : https://prove2.me/submissions/73f012eb-1b5c-44a1-9a11-4aedebecdad8

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) (n : ℕ) :
    atomU split X Δ δ (n + 1) =
      if δ n then (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).1
      else (split (genAtom X Δ δ n) (atomU split X Δ δ n) (X n)).2 := rfl
end Scott1980.Neighborhood
