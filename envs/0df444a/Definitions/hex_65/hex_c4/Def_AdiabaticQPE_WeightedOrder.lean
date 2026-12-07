-- Prove2me | Definitions.hex_65.hex_c4.Def_AdiabaticQPE_WeightedOrder
-- name    : AdiabaticQPE_WeightedOrder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:33.463407+00:00
-- url     : https://prove2.me/theorems/65c4438c-13c4-5f4b-88fa-cca1e9721eea
-- title:
--   Weighted order of a matrix function on $[0,Z]$ (Eqs. (31)–(32))
-- statement:
--   Let $q>1$, $Z>0$ and $I=[0,Z]$. A smooth $X:I\to\mathbb C^{2\times2}$ has **weighted order** $\mu\in\mathbb N$ with constants $B,R$ if
--   $$
--   \sup_{z\in I}\|X^{(r)}(z)\|\le B\,R^r M_{\mu+r}\quad(r\ge0),\qquad \int_0^Z\|X^{(r)}(z)\|\,dz\le B\,R^rM_{\mu+r}\quad\text{whenever }\mu+r\ge1,
--   $$
--   with spectral norms. No $L^1$ bound is required when $\mu=r=0$.
--
--   This is the function class of Lemma 3; its $L^1$ part is what keeps the constants of the superadiabatic estimate independent of the length $Z$.
--
--   **Formalization Note** Smoothness and derivatives are entrywise and within $[0,Z]$; the $L^1$ norm is the interval integral of the spectral norm.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 3, Eqs. (31)–(32), p. 9

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

namespace AdiabaticQPE

/-- **Weighted order** (Lemma 3, Eqs. (31)–(32), p. 9). A smooth `X : [0, Z] → ℂ^{2×2}` has
weighted order `μ` with constants `B, R` if, for every `r ≥ 0`,
`sup_{z ∈ [0,Z]} ‖X^{(r)}(z)‖ ≤ B R^r M_{μ+r}` (31), and, whenever `μ + r ≥ 1`,
`∫₀^Z ‖X^{(r)}(z)‖ dz ≤ B R^r M_{μ+r}` (32). Norms are spectral norms and derivatives are taken
within `[0, Z]`. No `L¹` bound is required when `μ = r = 0`. -/
def HasWeightedOrder (q Z : ℝ) (μ : ℕ) (B R : ℝ) (X : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  MatContDiffOn X (Set.Icc 0 Z) ∧
  (∀ r : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) Z,
    specNorm (matIterDerivWithin r X (Set.Icc 0 Z) z) ≤ B * R ^ r * Mw q (μ + r)) ∧
  ∀ r : ℕ, 1 ≤ μ + r →
    ∫ z in (0 : ℝ)..Z, specNorm (matIterDerivWithin r X (Set.Icc 0 Z) z) ≤ B * R ^ r * Mw q (μ + r)

end AdiabaticQPE


