-- Prove2me | Definitions.hex_41.hex_56.Def_Prove2MeGreedyFourier
-- name    : Prove2MeGreedyFourier
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:29:11.513764+00:00
-- url     : https://prove2.me/theorems/4156eca2-6291-5cad-93a2-6e31c19cd28e
-- title:
--   Steinerberger’s sharp greedy-energy Fourier growth — definitions
-- statement:
--   The periodic potential evaluates the quadratic Bernoulli polynomial at the fractional part. Each point after the first minimizes its total potential against all earlier points. The weighted Fourier sum runs over frequencies 1 through n, and distance to the nearest integer is the smaller of the fractional part and its complement.
-- source:
--   Stefan Steinerberger, Some Open Problems, §20 in the March 31, 2026 revision and §23, p. 25 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=25

import Mathlib

namespace Prove2MeGreedyFourier

noncomputable def bernoulli (t : ℝ) : ℝ :=
  let u := Int.fract t
  u^2-u+1/6

noncomputable def energy (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, bernoulli (t-x j)

def Greedy (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t : ℝ, energy x n (x n) ≤ energy x n t

noncomputable def fourierSum (x : ℕ → ℝ) (n l : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (x j : ℂ))

noncomputable def weightedSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ‖fourierSum x n (j+1)‖ / (j+1 : ℕ)

noncomputable def distToInteger (t : ℝ) : ℝ :=
  min (Int.fract t) (1 - Int.fract t)

end Prove2MeGreedyFourier


