-- Prove2me | Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
-- name    : TP_ThreePrimes_Vinogradov
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:36.687332+00:00
-- url     : https://prove2.me/theorems/042f66d8-1f67-52fe-b189-ade27ac03730
-- title:
--   The type I and type II bounds in Vinogradov's estimate
-- statement:
--   - `TI q N U` is $T_I(q, N, U) = (4U/q + 1)\cdot 4q(1 + \log 2q) + 4q + (8N/q)(1 + \log U)$ (`TI`).
--   - `WII q N U V` is $W_{II}(q, N, U, V) = 8N/q + 16N(1 + \log 2q)/U + 2N/V + 4q(1 + \log 2q)$ (`WII`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- The type I quantity. -/
noncomputable def TI (q N U : ℕ) : ℝ :=
  (4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q + 8 * N / q * (1 + Real.log U)

/-- The type II quantity. -/
noncomputable def WII (q N U V : ℕ) : ℝ :=
  8 * N / q + 16 * N * (1 + Real.log (2 * q)) / U + 2 * N / V + 4 * q * (1 + Real.log (2 * q))

end ThreePrimes


