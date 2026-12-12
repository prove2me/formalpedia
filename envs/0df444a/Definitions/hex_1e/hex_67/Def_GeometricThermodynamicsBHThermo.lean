-- Prove2me | Definitions.hex_1e.hex_67.Def_GeometricThermodynamicsBHThermo
-- name    : GeometricThermodynamicsBHThermo
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-11T23:12:56.712664+00:00
-- url     : https://prove2.me/theorems/1e67488b-44e5-5a75-9e70-a585ce6647b5
-- title:
--   Hawking temperature reduction
-- statement:
--   The Hawking temperature T_H = hbar c^3 / (8 pi G M k_B) of a Schwarzschild black hole.

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics

@[expose] public section

namespace GeneralRelativity

/-- The Hawking temperature of a Schwarzschild black hole of mass `M`. -/
noncomputable def hawkingTemperature (G hbar kB c M : ℝ) : ℝ :=
  hbar * c ^ 3 / (8 * Real.pi * G * M * kB)

end GeneralRelativity


