-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise113.prefixSeq_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:53:13.156328+00:00
-- url     : https://prove2.me/submissions/6eb59f96-a5de-4a7e-9e69-c5922bf35a56

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
import Theorems.hex_6f.hex_71.Thm_Scott1980_Neighborhood_ExampleB_prepend_nil
import Theorems.hex_78.hex_b4.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iInter
import Theorems.hex_08.hex_a6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iUnion
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.ExampleB.prepend_nil
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise113
theorem _root_.solution (p : ℕ → Bool) (n : ℕ) : (prefixSeq p n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prefixSeq, ih]
end Scott1980.Neighborhood.Exercise113
