-- Prove2me | Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
-- name    : GRH_BinomialMoebius
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T15:44:51.753648+00:00
-- url     : https://prove2.me/theorems/7a57a132-5efd-43b3-aa9f-e683c8fc0ce3
-- title:
--   Finite dyadic binomial moments of Möbius coefficients
-- statement:
--   For D=2^j, expand around x=1−1/D with radius r=3/(4D). Truncate the arithmetic sum at n<2D(j+1). The kth moment has rational weight choose(n,k) r^k x^(n−k). The arithmetic test for exponent σ retains precisely the nonnegative k below the ceiling of (1−σ)j.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression problem on Prove2Me. Definitions for the fixed-modulus finite-binomial criterion.

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GRH.BinomialMoebius
open Finset
noncomputable section

/-- Dyadic radial interval for the ordinary generating function. -/
def scale (j : ℕ) : ℕ := 2^j
def center (j : ℕ) : ℝ := 1-1/(scale j:ℝ)
def radius (j : ℕ) : ℝ := 3/(4*(scale j:ℝ))
def orders (j : ℕ) : ℕ := 2*(j+1)
def length (j : ℕ) : ℕ := 2*scale j*(j+1)

/-- The coefficient of t^k in (x+r*t)^n. -/
def weight (x r : ℝ) (n k : ℕ) : ℝ := r^k*x^(n-k)*(n.choose k:ℝ)

def momentAt (a : ℕ → ℂ) (N : ℕ) (x r : ℝ) (k : ℕ) : ℂ :=
  ∑ n ∈ range N, a n*(weight x r n k:ℂ)

def moment (a : ℕ → ℂ) (j k : ℕ) : ℂ :=
  momentAt a (length j) (center j) (radius j) k

def classCoeff {q : ℕ} (a : ZMod q) (n : ℕ) : ℂ :=
  if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℂ) else 0

/-- Only these low Taylor orders need arithmetic cancellation for exponent σ. -/
def lowOrders (j : ℕ) (σ : ℝ) : ℕ := ⌈(1-σ)*(j:ℝ)⌉₊

def classTests {q : ℕ} (a : ZMod q) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, k < lowOrders j σ →
    ‖moment (classCoeff a) j k‖ ≤ C*(scale j:ℝ)^σ

end
end GRH.BinomialMoebius


