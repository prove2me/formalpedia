-- Prove2me | Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound
-- name    : TP_ThreePrimes_ZetaDBound
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:08.92009+00:00
-- url     : https://prove2.me/theorems/a5daf839-d20f-5c23-aed9-1bbefa9937cf
-- title:
--   The coefficients (Λ(n) − 1)(log n)^k
-- statement:
--   `vmSubLog k n` is $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaDBound.lean

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums
import Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The coefficients `(Λ(n) − 1)(log n)^k`. -/
noncomputable def vmSubLog (k : ℕ) (n : ℕ) : ℂ := ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k

end ThreePrimes


