-- Prove2me | Definitions.hex_60.hex_50.Def_BSDParidad
-- name    : BSDParidad
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:01:37.753673+00:00
-- url     : https://prove2.me/theorems/6050ea24-1c11-5f82-b2e0-72ba4bfc9963
-- title:
--   BSDParidad
-- statement:
--   Definitions and structural lemmas for BSDParidad, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDParidad.lean

import Mathlib.Tactic
set_option autoImplicit true
namespace BSDParidad
noncomputable def solTunnell (a c n : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n)).filter
    (fun p => a * p.1 ^ 2 + p.2.1 ^ 2 + c * p.2.2 ^ 2 = n)
end BSDParidad


