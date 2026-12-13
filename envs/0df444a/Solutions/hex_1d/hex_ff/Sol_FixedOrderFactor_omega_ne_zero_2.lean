-- Prove2me | solution 2 for FixedOrderFactor.omega_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:57.246223+00:00
-- url     : https://prove2.me/submissions/c3bff695-1b1b-40ab-9bee-1d9c6e5bcc88

module
public import Definitions.hex_77.hex_5d.Def_FixedOrderFactor_Defs
public import Definitions.hex_8a.hex_83.Def_FixedOrderFactor_Pairs
public import Definitions.hex_a7.hex_2b.Def_FixedOrderFactor_ModelPairs
set_option autoImplicit true
@[expose] public section
public section
open Finset Complex
open FixedOrderFactor
theorem solution (r : ℕ) : ω r ≠ 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
