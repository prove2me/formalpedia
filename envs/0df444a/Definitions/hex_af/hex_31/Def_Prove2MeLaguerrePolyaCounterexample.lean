-- Prove2me | Definitions.hex_af.hex_31.Def_Prove2MeLaguerrePolyaCounterexample
-- name    : Prove2MeLaguerrePolyaCounterexample
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:17:21.460968+00:00
-- url     : https://prove2.me/theorems/af31b9a8-8ce7-53ae-9178-6787764089fb
-- title:
--   Csordas–Vishnyakova’s exact counterexample to the generalized Laguerre criterion — definitions
-- statement:
--   The entire function is exp(−z⁴). The coefficients use derivatives in the complex t variable at zero, divided by factorials. The Laguerre–Pólya class is the locally uniform limit class of real-rooted real polynomials.
-- source:
--   Csordas and Vishnyakova, The generalized Laguerre inequalities and functions in the Laguerre–Pólya class, Conjecture 3.6, p. 1649, https://doi.org/10.2478/s11533-013-0269-x

import Mathlib

namespace Prove2MeLaguerrePolyaCounterexample

noncomputable def quartic : Polynomial ℂ := Polynomial.X^4 + Polynomial.X^2 + 1

noncomputable def phi (z : ℂ) : ℂ := Complex.exp (-(z^4))

noncomputable def generating (a : Fin 4 → ℂ) (x : ℝ) (t : ℂ) : ℂ :=
  ∏ i, phi ((x : ℂ) + a i*t)

noncomputable def coefficient (a : Fin 4 → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv k (generating a x) 0 / (k.factorial : ℂ)

def RealRooted (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0

def LaguerrePolya (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → Polynomial ℝ, (∀ m, RealRooted (p m)) ∧
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(p m).eval₂ Complex.ofRealHom z - f z‖ ≤ ε

end Prove2MeLaguerrePolyaCounterexample


