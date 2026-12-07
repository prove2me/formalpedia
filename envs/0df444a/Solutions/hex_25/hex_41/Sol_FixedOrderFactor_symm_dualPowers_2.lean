-- Prove2me | solution 2 for FixedOrderFactor.symm_dualPowers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:40.411405+00:00
-- url     : https://prove2.me/submissions/ec729eef-7175-449b-9715-bea250587b58

module
public import Mathlib
public import Definitions.hex_c0.hex_ec.Def_FixedOrderFactor_Characters
set_option autoImplicit true
@[expose] public section
public section
open Finset
open FixedOrderFactor
variable (p : ℕ) [Fact p.Prime]
theorem solution (r : ℕ) :
    (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ).symm (OrderDual.toDual (dualPowers p r))
      = powers p r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
