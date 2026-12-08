-- Prove2me | Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
-- name    : Noba2018_Periodic_rightMeshIndex
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-08T19:08:40.859234+00:00
-- url     : https://prove2.me/theorems/bae1aa20-98cf-59da-83e8-19fd04873d13
-- title:
--   First mesh endpoint reaching a stopping time
-- statement:
--   Define the least mesh index whose right endpoint is at least the given time, using its covering witness.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for the stopped verification budget.

import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Find

open scoped NNReal
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

noncomputable def rightMeshIndex (u : ℕ → ℝ≥0) (t : ℝ≥0)
    (ht : ∃ k, t ≤ u k) : ℕ := Nat.find ht

end Noba2018.Periodic


