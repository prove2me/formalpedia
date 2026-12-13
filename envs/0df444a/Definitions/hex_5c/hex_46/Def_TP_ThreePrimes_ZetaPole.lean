-- Prove2me | Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole
-- name    : TP_ThreePrimes_ZetaPole
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:12:46.520091+00:00
-- url     : https://prove2.me/theorems/5c46f830-9270-5c84-8197-a8a5ed4446e0
-- title:
--   Removing the pole of ζ at s = 1
-- statement:
--   - `zetaG` is $G(s) = (s - 1)\zeta(s)$, with $G(1) = 1$.
--   - `poleB s` is $B(s) = -G'(s)/G(s) - (G(s) - 1)/(s - 1)$.
--   - `zetaGU` is the set where $G(s) \ne 0$.
--   - `vmSub n` is $\Lambda(n) - 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaPole.lean

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Complex Filter Topology LSeries

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

/-- `G(s) = (s − 1) ζ(s)`, with `G(1) = 1`. -/
noncomputable def zetaG : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

/-- `B(s) = −G'(s)/G(s) − (G(s) − 1)/(s − 1)`. -/
noncomputable def poleB (s : ℂ) : ℂ := -deriv zetaG s / zetaG s - dslope zetaG 1 s

/-- The zero-free set of `G`. -/
def zetaGU : Set ℂ := {s | zetaG s ≠ 0}

/-- The coefficients `Λ(n) − 1`. -/
noncomputable def vmSub : ℕ → ℂ := fun n ↦ (Λ n : ℂ) - 1

end ThreePrimes


