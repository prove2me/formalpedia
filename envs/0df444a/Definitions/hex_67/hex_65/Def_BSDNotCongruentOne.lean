-- Prove2me | Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
-- name    : BSDNotCongruentOne
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:38.006442+00:00
-- url     : https://prove2.me/theorems/67653cad-daff-516b-af14-2cd1e257b0e7
-- title:
--   BSDNot Congruent One
-- statement:
--   Definitions and structural lemmas for BSDNot Congruent One, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean

import Mathlib
set_option autoImplicit true
namespace NotCongruentOne
def Sol (x y z : ℤ) : Prop := y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2
def Minimal (x y z : ℤ) : Prop := Sol x y z ∧ ∀ x1 y1 z1 : ℤ, Sol x1 y1 z1 → x.natAbs ≤ x1.natAbs
def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b
end NotCongruentOne


