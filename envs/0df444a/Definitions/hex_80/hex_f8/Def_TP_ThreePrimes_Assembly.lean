-- Prove2me | Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
-- name    : TP_ThreePrimes_Assembly
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:13.020409+00:00
-- url     : https://prove2.me/theorems/80f84210-4082-5218-85d2-1fea9aee5568
-- title:
--   Major-arc coefficients and the sum of Λ²
-- statement:
--   - `cq q` is $\mu(q)/\varphi(q)$.
--   - `Lambda2 N` is $\sum_{1 \le n \le N} \Lambda(n)^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Assembly.lean

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

/-- `c(q) = μ(q)/φ(q)`. -/
noncomputable def cq (q : ℕ) : ℂ := ((μ q : ℤ) : ℂ) / q.totient

/-- `∑_{n ≤ N} Λ(n)²`. -/
noncomputable def Lambda2 (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n ^ 2

end ThreePrimes


