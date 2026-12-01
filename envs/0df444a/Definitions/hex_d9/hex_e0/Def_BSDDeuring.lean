-- Prove2me | Definitions.hex_d9.hex_e0.Def_BSDDeuring
-- name    : BSDDeuring
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:59.558998+00:00
-- url     : https://prove2.me/theorems/d9e00f1e-f219-5e01-afeb-2c631afd7f34
-- title:
--   BSDDeuring
-- statement:
--   Definitions and structural lemmas for BSDDeuring, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
set_option autoImplicit true
namespace BSDDeuring
section Field
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
end Field
variable (p : ℕ) [Fact p.Prime]
end BSDDeuring


