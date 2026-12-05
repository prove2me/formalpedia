-- Prove2me | Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
-- name    : Helfgott_NumericsCore
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T08:57:11.19857+00:00
-- url     : https://prove2.me/theorems/081b7c5c-bbb4-5e49-b278-f208a09a00d1
-- title:
--   Helfgott numerical core definitions
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach MinorArcs/MinorTotal.lean, GBound.lean, PointwiseBound.lean, LinftyLevels.lean (sig, Dx, cL, Mexpr, NumericsGoal, ghatY, gx, hfun, Fr, Lg, R, κ, cE)

import Mathlib

open scoped BigOperators

namespace Helfgott

/-- κ = 49, the book normalisation constant (arXiv:1501.05438). -/
def κ : ℝ := 49

/-- cE = 1.33258, the Mertens-product constant (LargeSievePrimes.lean). -/
def cE : ℝ := 1.33258

/-- Ϝ(r) = e^γ log log r + 2.50637 / log log r (Helfgott Lemma C.2.2). -/
noncomputable def Fr (r : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) + 2.50637 / Real.log (Real.log r)

/-- L_t = Ϝ(t/2)(13/4 log t + 7.82) + 13.66 log t + 37.55. -/
noncomputable def Lg (t : ℝ) : ℝ :=
  Fr (t / 2) * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

/-- R_{x,t} = 0.27125 log(1 + log(4t)/(2 log(9x^{1/3}/(2.004 t)))) + 0.41415. -/
noncomputable def R (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4 * t) /
    (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) + 0.41415

/-- g_x(r), Helfgott (11.12) with corrected constants. -/
noncomputable def gx (x r : ℝ) : ℝ :=
  ((R x (2 * r) * Real.log (2 * r) + 0.8764) * √(Fr r) + 2.511) / √(2 * r) + Lg (2 * r) / r +
    3.8 * x ^ (-1 / 6 : ℝ)

/-- hfun(z), the ℓ∞ envelope. -/
noncomputable def hfun (z : ℝ) : ℝ :=
  0.276 * z ^ (-1 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (-1 / 3 : ℝ) * Real.log z

/-- ghatY(y,n) = 1.398 max(gx y n, hfun y) + 17 (670/n)^3/3. -/
noncomputable def ghatY (y n : ℝ) : ℝ :=
  1.398 * max (gx y n) (hfun y) + 17 * (670 / n) ^ 3 / 3

/-- σ(x) = (0.640208 + 366.91/√x) log x - 0.021095. -/
noncomputable def sig (x : ℝ) : ℝ := (0.640208 + 366.91 / √x) * Real.log x - 0.021095

/-- Dx(x) = log(2 √(x/784)) + cE. -/
noncomputable def Dx (x : ℝ) : ℝ := Real.log (2 * √(x / 784)) + cE

/-- cL(n) = log(2(n+1)) + 2. -/
noncomputable def cL (n : ℕ) : ℝ := Real.log (2 * ((n : ℝ) + 1)) + 2

/-- Mexpr(x,r₂): the bound for Z₁/(x·x/κ) from repaired Theorem 13.2.1. -/
noncomputable def Mexpr (x : ℝ) (r₂ : ℕ) : ℝ :=
  ghatY (x / κ) 150000 * (cL 150000 * sig x / Dx x - 8.6294) +
    ∑ n ∈ Finset.Ioo 150000 r₂, ghatY (x / κ) n * (Real.log (((n : ℝ) + 1) / n) * sig x / Dx x) +
    ghatY (x / κ) r₂ * (sig x - cL (r₂ - 1) * sig x / Dx x)

/-- NumericsGoal(x): the numerical statement proved by `numerics_M`. -/
def NumericsGoal (x : ℝ) : Prop :=
  ∃ r₂ : ℕ, 150000 < r₂ ∧ (20000 * (r₂ : ℝ)) ^ 2 ≤ x / 784 ∧
    2 * (r₂ : ℝ) ≤ (2 * √(x / 784)) ^ (0.6 : ℝ) ∧ (r₂ : ℝ) ≤ (x / κ) ^ (1 / 3 : ℝ) / 6 ∧
    2.16e20 * r₂ ≤ 670 * (x / κ) ∧ cL (r₂ - 1) ≤ Dx x ∧ Mexpr x r₂ ≤ 1.007

end Helfgott


