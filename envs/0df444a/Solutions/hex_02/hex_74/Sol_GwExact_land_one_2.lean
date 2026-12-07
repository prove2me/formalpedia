-- Prove2me | solution 2 for GwExact.land_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:16.236421+00:00
-- url     : https://prove2.me/submissions/bcda82b5-507d-49a7-b88f-c2d0d8a1d63c

module
public import Definitions.hex_56.hex_48.Def_GwExact_Check
set_option autoImplicit true
@[expose] public section
public section
open GwExact
theorem solution (k : Nat) : Nat.land k 1 = k % 2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
