-- Prove2me | solution 3 for FixedOrderFactor.symm_dualPowers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:34.915726+00:00
-- url     : https://prove2.me/submissions/0321af90-a431-407f-b2e8-c16a4e5a4fb8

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MulChar.subgroupOrderIsoSubgroupMulChar; try unfold ZMod; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
