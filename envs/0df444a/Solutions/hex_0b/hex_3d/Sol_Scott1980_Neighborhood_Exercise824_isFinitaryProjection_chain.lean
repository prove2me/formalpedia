-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.isFinitaryProjection_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:05.177347+00:00
-- url     : https://prove2.me/submissions/1b586cce-0a6d-4893-aae5-6835c62db884

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_c6.hex_b1.Thm_Scott1980_Neighborhood_Exercise824_aOp_succ
import Theorems.hex_79.hex_53.Thm_Scott1980_Neighborhood_Exercise824_bOp_succ
import Theorems.hex_23.hex_c5.Thm_Scott1980_Neighborhood_Exercise824_aOp_zero
import Theorems.hex_a7.hex_1d.Thm_Scott1980_Neighborhood_Exercise824_bOp_zero
import Theorems.hex_0a.hex_50.Thm_Scott1980_Neighborhood_Exercise823_isFinitaryProjection_constMap_bot


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b)) :
    ∀ n, IsFinitaryProjection (aOp s t n) ∧ IsFinitaryProjection (bOp s t n) := by
  intro n
  induction n with
  | zero =>
    rw [aOp_zero, bOp_zero]
    exact ⟨Exercise823.isFinitaryProjection_constMap_bot E,
      Exercise823.isFinitaryProjection_constMap_bot E⟩
  | succ k ih =>
    rw [aOp_succ, bOp_succ]
    exact hst _ _ ih.1 ih.2
end Scott1980.Neighborhood.Exercise824
