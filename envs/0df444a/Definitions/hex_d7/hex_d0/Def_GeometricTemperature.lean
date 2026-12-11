-- Prove2me | Definitions.hex_d7.hex_d0.Def_GeometricTemperature
-- name    : GeometricTemperature
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-11T22:39:37.151711+00:00
-- url     : https://prove2.me/theorems/d7d04e1a-4f70-5352-a1bd-5484a2596bb5
-- title:
--   Geometric temperature (global and local readings)
-- statement:
--   The global-label geometric temperature is Theta_g = M c^2 / E_*, and the local-field geometric temperature is Theta_g = rho c^2 / E_*.

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

@[expose] public section

namespace GeneralRelativity

/-- Global-label geometric temperature: `Θ_g = M c² / E_*`. -/
noncomputable def geometricTemperatureGlobal (M c Estar : ℝ) : ℝ := M * c ^ 2 / Estar

/-- Local-field geometric temperature: `Θ_g = ρ c² / E_*`. -/
noncomputable def geometricTemperatureLocal (rho c Estar : ℝ) : ℝ := rho * c ^ 2 / Estar

/-- Extract the comoving energy density from a stress-energy tensor component. -/
def energyDensityFromStressEnergy (T00 : ℝ) : ℝ := T00

end GeneralRelativity


