-- Prove2me | Definitions.hex_42.hex_e8.Def_PanopticQuitar
-- name    : PanopticQuitar
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T06:02:05.449886+00:00
-- url     : https://prove2.me/theorems/42e81f2c-ea37-4bdc-8cc0-175680830123
-- title:
--   Panoptic Quitar
-- statement:
--   Definitions and structural lemmas for Panoptic Quitar, from Joel Cruz Cabrera (joelcanary/lean-theorems-around-millennium-problems; see pinned Apache-2.0 LICENSE)'s pinned Redheffer determinant identity and number-theoretic lemmas development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
set_option autoImplicit true
namespace Panoptic
noncomputable def pqQuitar (s p j : ℝ) (n fp fn : ℕ) : ℝ :=
  (s - p * j) / (den n fp fn - 1 / 2)
end Panoptic


