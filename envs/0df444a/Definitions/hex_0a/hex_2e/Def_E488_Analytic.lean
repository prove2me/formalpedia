-- Prove2me | Definitions.hex_0a.hex_2e.Def_E488_Analytic
-- name    : E488_Analytic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:00.120873+00:00
-- url     : https://prove2.me/theorems/0a2e24c1-0350-5111-9323-e07f9c65ef64
-- title:
--   Definitions from Analytic: F
-- statement:
--   Definitions used in the formal proof of Erdos Problem 488: `F`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Analytic.lean

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset Real

open scoped Classical

namespace Erdos488

/-- `F T Z = Σ_{u smooth, T < u ≤ Z} 1/u`. -/
noncomputable def F (T Z : ℕ) : ℝ := ∑ u ∈ Ioc T Z with u ∈ S, (1 / (u : ℝ))

end Erdos488


