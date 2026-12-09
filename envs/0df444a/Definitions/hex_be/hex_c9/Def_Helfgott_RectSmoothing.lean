-- Prove2me | Definitions.hex_be.hex_c9.Def_Helfgott_RectSmoothing
-- name    : Helfgott_RectSmoothing
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T09:32:06.07731+00:00
-- url     : https://prove2.me/theorems/bec99b60-4049-5143-8a02-83848f303217
-- title:
--   Height windows, height bound, rectangle boundary integral and admissible smoothings
-- statement:
--   $J_{l,h}(T_0)=\lfloor T_0/h\rfloor_+ +1$ counts the height windows of length $h$ covering $[0,T_0]$; $H_k$ is the explicit height bound used to locate a good height $T\in[k,k+1]$ off the zeros; $\mathrm{rectInt}\,f\,z\,w$ is the counterclockwise boundary integral over the rectangle with corners $z,w$. A smoothing $\varphi$ is admissible, $(\varphi,K,c)\in\mathrm{GoodSmoothing}$, when it is continuous on $\mathbb{R}^+$, its Mellin transform converges at $s=3/2$, is holomorphic on $\Re s>-1$, and satisfies $|M\varphi(s)|\le K e^{-c|\Im s|}$ for $-1/2\le\Re s\le 3/2$. These supply the residue theorem on a rectangle and its summation over height windows in the explicit formula.
-- source:
--   [H] Ch. 9; TernaryGoldbach.Explicit.ExplicitFormula / ZetaZeroSums / RectResidue

import Mathlib

open Complex MeasureTheory Set

namespace Helfgott

/-- Number of windows of length `h` needed to cover heights up to `T₀`. -/
noncomputable def JlH (h T0 : ℝ) : ℕ := ⌊T0 / h⌋₊ + 1

/-- The height bound `H_k = log(B_{k+1}/0.355)·((2A_k + 2)/log 2 + 4.8)` with
`A_k = 2 log(B_{k+1}/0.355)/log(10/6)`, used to locate good heights `T ∈ [k, k+1]`. -/
noncomputable def HkD (B : ℝ → ℝ) (k : ℕ) : ℝ :=
  Real.log (B (k + 1) / 0.355) *
    ((2 * (2 * Real.log (B (k + 1) / 0.355) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8)

/-- The oriented boundary integral over the rectangle with corners `z` and `w`. -/
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- A smoothing function admissible for the explicit formula: continuous on `ℝ⁺`, Mellin convergent at
`3/2`, with the Mellin transform holomorphic on `re > -1` and exponentially decaying in the strip
`-1/2 ≤ re ≤ 3/2` with rate `c` and constant `K`. -/
structure GoodSmoothing (φ : ℝ → ℂ) (K c : ℝ) : Prop where
  continuousAt : ∀ y : ℝ, 0 < y → ContinuousAt φ y
  conv : MellinConvergent φ ((3 / 2 : ℝ) : ℂ)
  diff : ∀ s : ℂ, -1 < s.re → DifferentiableAt ℂ (mellin φ) s
  c_pos : 0 < c
  strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → ‖mellin φ s‖ ≤ K * Real.exp (-(c * |s.im|))

end Helfgott


