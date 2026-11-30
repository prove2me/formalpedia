-- Prove2me | Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
-- name    : NRR_PowerDiagram_CellAlgebra
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:09:24.042634+00:00
-- url     : https://prove2.me/theorems/d05857f0-28be-5842-aac9-e4a0cdf39cd5
-- title:
--   Cell Algebra
-- statement:
--   Definitions and structural lemmas for Cell Algebra, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAlgebra.lean

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
namespace NRR.PowerDiagram
variable {n : ℕ}
noncomputable def sepNormal (s : Fin n → E2) (i j : Fin n) : E2 :=
  (2 : ℝ) • (s j - s i)
noncomputable def sepOffset (s : Fin n → E2) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ‖s j‖ ^ 2 - ‖s i‖ ^ 2 - w j + w i
end NRR.PowerDiagram


