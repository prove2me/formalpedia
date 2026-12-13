-- Prove2me | Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT
-- name    : TP_ThreePrimes_PNT
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:14:34.036939+00:00
-- url     : https://prove2.me/theorems/80d54507-8ab1-5625-832b-e2269ded29f6
-- title:
--   The weight (log n)^(−k)
-- statement:
--   `logInvPow k n` is $(\log n)^{-k}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNT.lean

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The weight `(log n)^{-k}`. -/
noncomputable def logInvPow (k : ℕ) (n : ℕ) : ℝ := (Real.log n ^ k)⁻¹

end ThreePrimes


