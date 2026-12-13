-- Prove2me | Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
-- name    : TP_ThreePrimes_SingularSeries
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:38.001697+00:00
-- url     : https://prove2.me/theorems/c36c7c81-2808-5563-88dd-a0e4c9ee6d52
-- title:
--   Ingredients of the singular series
-- statement:
--   - `gDiv N` is the arithmetic function $d \mapsto d\,[d \mid N]$.
--   - `invTot3` is $n \mapsto \varphi(n)^{-3}$.
--   - `sF N` is the summand $\mathfrak s_N(q) = \mu(q)\,(\mathrm{gDiv}_N * \mu)(q)/\varphi(q)^3 = \mu(q)c_q(-N)/\varphi(q)^3$ of the singular series.
--   - `bnd p` is $8$ for $p = 2$, $2$ for $p = 3$ and $1$ otherwise (a bound for $p^3/(p - 1)^4$).
--   - `primesLE P` is the set of primes $\le P$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean

import Mathlib
import Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `d ↦ d [d ∣ N]`. -/
def gDiv (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0, by simp⟩

/-- `n ↦ φ(n)⁻³`. -/
noncomputable def invTot3 : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ((n.totient : ℝ) ^ 3)⁻¹, by simp⟩

/-- The summand `μ(q) c_q(N) φ(q)⁻³` of the singular series. -/
noncomputable def sF (N : ℕ) : ArithmeticFunction ℝ :=
  pmul (pmul (μ : ArithmeticFunction ℝ) (gDiv N * (μ : ArithmeticFunction ℝ))) invTot3

/-- The bound `p³/(p−1)⁴ ≤ b(p)` with `b(2) = 8`, `b(3) = 2`, `b(p) = 1` otherwise. -/
noncomputable def bnd (p : ℕ) : ℝ := if p = 2 then 8 else if p = 3 then 2 else 1

/-- The primes up to `P`. -/
def primesLE (P : ℕ) : Finset ℕ := (Icc 1 P).filter Nat.Prime

end ThreePrimes


