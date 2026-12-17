-- Prove2me | Definitions.hex_76.hex_f5.Def_MaynardQuadraticCore
-- name    : MaynardQuadraticCore
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:08:58.820387+00:00
-- url     : https://prove2.me/theorems/76f58e83-e303-5e05-88a1-055d6e48f5e8
-- title:
--   Finite local sums and Euler factors for Maynard’s quadratic comparison
-- statement:
--   For a prime $p$ and complex $z$, this module defines the local power $p^{-1-z}$ and the derived $1+6k$ sum and finite Euler-factor product used in Maynard's local comparison (6.9).
--
--   It includes the pair truncation $(1-A)(1-B)/(1-C)$ and its linearization $1-A-B+C$, the finite-product forms of the Euler factor, and the explicit comparison constant
--   $$C_k=36^k\left(56k\,21^k+9k\,7^k+36k^2\,4^k\right).$$
--   These are finite algebraic definitions and do not assert any asymptotic or infinite-product identity.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, the local weighted sum and zeta-factor product (6.9), p. 9.

import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace MaynardQuadratic

def pairFactor (A B C : ℂ) : ℂ := (1 - A) * (1 - B) / (1 - C)

/-- Its truncation after the paired LCM configuration. -/
def pairLinear (A B C : ℂ) : ℂ := 1 - A - B + C

/-- The linear part minus its constant term. -/
def deviation (A B C : ℂ) : ℂ := -A - B + C


def linearLocalSum {k : ℕ} (A B C D E F : Fin k → ℂ) : ℂ :=
  1 + ∑ i, (deviation (A i) (B i) (C i) + deviation (D i) (E i) (F i))

/-- The corresponding finite product of local Euler-factor approximants. -/
def eulerLocalProduct {k : ℕ} (A B C D E F : Fin k → ℂ) : ℂ :=
  ∏ i, pairFactor (A i) (B i) (C i) * pairFactor (D i) (E i) (F i)

/-- An explicit coefficient, depending only on the number of coordinates. -/
def quadraticCoefficient (k : ℕ) : ℝ :=
  56 * (k : ℝ) * 21 ^ k + 9 * (k : ℝ) * 7 ^ k + 36 * (k : ℝ) ^ 2 * 4 ^ k

/-- The explicit constant in the relative comparison. -/
def comparisonConstant (k : ℕ) : ℝ := 36 ^ k * quadraticCoefficient k


noncomputable def localPower (p : ℕ) (z : ℂ) : ℂ := (p : ℂ) ^ (-1 - z)


noncomputable def maynardLinearLocalSum (k p : ℕ) (s s' r r' : Fin k → ℂ) : ℂ :=
  linearLocalSum
    (fun i => localPower p (s i)) (fun i => localPower p (s' i))
    (fun i => localPower p (s i + s' i))
    (fun i => localPower p (r i)) (fun i => localPower p (r' i))
    (fun i => localPower p (r i + r' i))

/-- The finite local product occurring on the right of Maynard (6.9). -/
noncomputable def maynardEulerLocalProduct (k p : ℕ) (s s' r r' : Fin k → ℂ) : ℂ :=
  eulerLocalProduct
    (fun i => localPower p (s i)) (fun i => localPower p (s' i))
    (fun i => localPower p (s i + s' i))
    (fun i => localPower p (r i)) (fun i => localPower p (r' i))
    (fun i => localPower p (r i + r' i))

end MaynardQuadratic


