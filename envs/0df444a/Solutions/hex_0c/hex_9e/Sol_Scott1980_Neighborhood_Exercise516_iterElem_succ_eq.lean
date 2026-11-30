-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.iterElem_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:58:22.334816+00:00
-- url     : https://prove2.me/submissions/08d8b1fc-c33a-4bc5-b85e-72655272ff04

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_d9.hex_10.Thm_Scott1980_Neighborhood_Exercise516_tmOp_strBot
import Theorems.hex_75.hex_0a.Thm_Scott1980_Neighborhood_Exercise516_tmOp_strBot_expand
import Theorems.hex_81.hex_53.Thm_P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
import Theorems.hex_2f.hex_8b.Thm_Scott1980_Neighborhood_Exercise516_iterElem_succ
import Theorems.hex_46.hex_47.Thm_Scott1980_Neighborhood_Exercise516_iterate_expand_cons
import Theorems.hex_3b.hex_b3.Thm_Scott1980_Neighborhood_Exercise516_strBot_nil

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (k : ℕ) :
    tmOp.iterElem (k + 1) = strBot (expand^[k] [false]) := by
  induction k with
  | zero =>
    rw [iterElem_succ, iterElem_zero', ← strBot_nil, tmOp_strBot]
    rfl
  | succ k ih =>
    obtain ⟨ρ, hρ⟩ := iterate_expand_cons k
    rw [iterElem_succ, ih, hρ, tmOp_strBot_expand, ← hρ, Function.iterate_succ_apply']
end Scott1980.Neighborhood.Exercise516
