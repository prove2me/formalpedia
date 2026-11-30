-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_eq_genAtom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:52.177622+00:00
-- url     : https://prove2.me/submissions/206d50eb-12bf-4cf1-b6cb-bf1551f7d7fe

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_9a.hex_22.Thm_Scott1980_Neighborhood_atomU_succ_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) :
    ∀ n, atomU split X Δ δ n = genAtom (Yseq split X Δ) U.master δ n
  | 0 => rfl
  | (n + 1) => by
      rw [atomU_succ_eq split X Δ hΔ hsplit, solution δ n]; rfl
end Scott1980.Neighborhood
