-- Prove2me | Definitions.hex_d6.hex_7b.Def_Erdos4Core
-- name    : Erdos4Core
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:30:49.143483+00:00
-- url     : https://prove2.me/theorems/d67b717d-0bfc-5235-b992-0fe1f48340bc
-- title:
--   Erdős 4 core definitions and Maynard normalization
-- statement:
--   Defines the natural gap $p_{n+1}-p_n$, the exact iterated-logarithm scale appearing in Erdős Problem 4, and the normalized ratio used in Maynard's Theorem 1. It also records frequent-set formulations of unbounded normalized gaps and a sufficient domain on which all logarithms in the scale are positive.
--
--   **Formalization Note** `Nat.nth Nat.Prime` enumerates the primes from index zero. Rankin's one-constant proposition is kept separate from the full every-positive-constant proposition.
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/ErdosProblems/4.lean; James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, p. 1, Theorem 1

import Mathlib

namespace Erdos4

open Real Filter Asymptotics Topology

/-- The natural-number difference of consecutive enumerated primes. -/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

/-- The quantitative family used by Erdős Problem 4. -/
def Erdos4For (C : ℝ) : Prop :=
  {n : ℕ | (n + 1).nth Nat.Prime - n.nth Nat.Prime >
    C * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 * log n}.Infinite

/-- The full every-positive-constant formulation. -/
abbrev MainTarget : Prop := ∀ C > 0, Erdos4For C

/-- Rankin's weaker one-positive-constant formulation. -/
abbrev RankinTarget : Prop := ∃ C > 0, Erdos4For C

/-- The real normalizing factor in `Erdos4For`. -/
noncomputable def largeGapScale (x : ℝ) : ℝ :=
  log (log x) * log (log (log (log x))) / log (log (log x)) ^ 2 * log x

/-- An explicit sufficient regularity domain for `largeGapScale`. -/
structure ScaleRegular (x : ℝ) : Prop where
  positive : 0 < x
  log_gt : exp (exp 1) < log x
  log_log_gt : exp 1 < log (log x)
  log_log_log_gt_one : 1 < log (log (log x))

/-- The sequence of real logarithms of the enumerated primes. -/
noncomputable def nthPrimeLog (n : ℕ) : ℝ := log (n.nth Nat.Prime : ℝ)

/-- Maynard's scale, evaluated at the `n`-th enumerated prime. -/
noncomputable def maynardScale (n : ℕ) : ℝ := largeGapScale (n.nth Nat.Prime : ℝ)

/-- The normalized gap in Maynard's Theorem 1. -/
noncomputable def normalizedMaynardGap (n : ℕ) : ℝ :=
  (primeGap n : ℝ) / maynardScale n

/-- Maynard's unbounded normalized gaps in multiplicative frequent form. -/
def MaynardUnbounded : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ᶠ n in atTop, (primeGap n : ℝ) > C * maynardScale n

/-- Unboundedness of the normalized sequence along the cofinite filter. -/
def MaynardRatioUnbounded : Prop :=
  ∀ C : ℝ, 0 < C → ∃ᶠ n in atTop, C < normalizedMaynardGap n

end Erdos4


