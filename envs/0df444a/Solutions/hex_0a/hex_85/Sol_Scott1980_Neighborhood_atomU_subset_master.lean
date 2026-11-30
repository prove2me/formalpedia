-- Prove2me | solution 1 for Scott1980.Neighborhood.atomU_subset_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:06:08.349914+00:00
-- url     : https://prove2.me/submissions/3878cd9e-9859-4529-afe2-74bf52b0bb20

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_fe.hex_58.Thm_Scott1980_Neighborhood_atomU_succ_subset
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) (n : ℕ) : atomU split X Δ δ n ⊆ U.master := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (atomU_succ_subset split X Δ hΔ hsplit δ n).trans ih
end Scott1980.Neighborhood
