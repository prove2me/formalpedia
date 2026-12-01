-- Prove2me | Definitions.hex_86.hex_24.Def_BSDTwist
-- name    : BSDTwist
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:36.313349+00:00
-- url     : https://prove2.me/theorems/8624b884-e817-5e15-93aa-14e1e7ac5f88
-- title:
--   BSDTwist
-- statement:
--   Definitions and structural lemmas for BSDTwist, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDTwist.lean

import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
set_option autoImplicit true
namespace BSDTwist
noncomputable def a_p (n : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (n : ZMod p) ^ 2 * x)
end BSDTwist


