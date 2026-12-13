-- Prove2me | Definitions.hex_20.hex_86.Def_EH_LargeSieve
-- name    : EH_LargeSieve
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:12:47.319507+00:00
-- url     : https://prove2.me/theorems/20868cf3-6fdb-5ff0-a248-d627506c929c
-- title:
--   e(x) and the distance to the nearest integer
-- statement:
--   Defines $e(x) = \exp(2\pi i x)$ (`eC`) and $\|x\| = |x - \operatorname{round}(x)|$, the distance from $x$ to the nearest integer (`distInt`). Used to state the analytic large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean

import Mathlib

open Finset

namespace ElliottHalberstam

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- The distance from `x` to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam


