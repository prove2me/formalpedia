-- Prove2me | Definitions.hex_8b.hex_5f.Def_HodgeMathlib
-- name    : HodgeMathlib
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:34.539188+00:00
-- url     : https://prove2.me/theorems/8b5f4ce4-9e4a-50cb-9e6f-2a3b2a54ad1f
-- title:
--   Hodge Mathlib
-- statement:
--   Definitions and structural lemmas for Hodge Mathlib, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean

import Mathlib.Tactic
set_option autoImplicit true
namespace HodgeChi
def pg (m n : ℕ) : ℕ := m.choose (n + 1)
def chi3 (d : Int) : Int := 10 * d - 10 * d ^ 2 + 5 * d ^ 3 - d ^ 4
noncomputable def chiN (n : ℕ) (d : Int) : Int :=
  ∑ j ∈ Finset.Icc 1 (n + 1), (-1 : Int) ^ (j + 1) * (n + 2).choose (j + 1) * d ^ j
def h11_num (d : Int) : Int := 2 * d ^ 3 - 6 * d ^ 2 + 7 * d
end HodgeChi


