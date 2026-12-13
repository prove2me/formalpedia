-- Prove2me | Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
-- name    : TP_ThreePrimes_MajorArcs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:41.000582+00:00
-- url     : https://prove2.me/theorems/15b0837a-5cac-5f65-bf9f-125184434f44
-- title:
--   The geometric exponential sum T(N, β)
-- statement:
--   `T N β` is $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$, the model for $S(N, a/q + \beta)$ on a major arc.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/MajorArcs.lean

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `T(N, β) = ∑_{n ≤ N} e(nβ)`. -/
noncomputable def T (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc 0 N, e (n * β)

end ThreePrimes


