-- Prove2me | Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
-- name    : NRR_PowerDiagram_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:03:23.572692+00:00
-- url     : https://prove2.me/theorems/21fc8ca4-e123-5e22-ba64-d9f62af4cd1a
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/Defs.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
noncomputable def powerDist (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) (x : E2) : ℝ :=
  ‖x - s i‖ ^ 2 - w i
noncomputable def cell (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) : Set E2 :=
  {x | ∀ j, powerDist s w i x ≤ powerDist s w j x}
end NRR.PowerDiagram


