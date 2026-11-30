-- Prove2me | solution 1 for Scott1980.Neighborhood.genAtom_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:40:46.988167+00:00
-- url     : https://prove2.me/submissions/c098b440-7925-4f07-9e7d-2c1bf79793dc

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {β : Type*} (Z : ℕ → Set β) (M : Set β) (δ : ℕ → Bool) (n : ℕ) :
    genAtom Z M δ n ⊆ M := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (Set.inter_subset_left).trans ih
end Scott1980.Neighborhood
