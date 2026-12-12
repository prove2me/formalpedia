-- Prove2me | Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
-- name    : SymBoolFunc_CircleWeights
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:35:37.162833+00:00
-- url     : https://prove2.me/theorems/f333b2f8-8d6b-5cbb-959a-841c5201162c
-- title:
--   Disk sup-norm $\|G\|_r$ and the monotone weight $\mathcal W(X)$
-- statement:
--   - **`polyDiskNorm G r`** $=\|G\|_r=\sup\{|G(x)|:x\in\mathbb C,\ |x|\le r\}$, the maximum of $|G|$ over the closed disk of radius $r$ (notation of Section 7.4, $\|G\|_{x_0}$).
--   - **`monoWeight n D x₀ X`**: the weight of (7.3),
--   $$\mathcal W(X)=\Bigl(1+\frac{X^2}{n^2}\Bigr)^{-n/2}\max\Bigl(1,\frac X{x_0}\Bigr)^D .$$
--
--   Lemma 7.1 (*One monotone weight*) shows that, for $G$ of degree $D\le x_0^2/(2n)$ bounded by $\Gamma$ on $|x|\le x_0$, $|(1-z)^nG(x(z))|\le\Gamma(2(1+|z|^2))^{n/2}\mathcal W(|x(z)|)$, with $\mathcal W$ nonincreasing. Together with Cauchy's estimate this bounds test coefficients in Lemma 7.4, Lemma 8.1 (Step 4) and Theorem 9.2 (Steps 2–4).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.1 (Lemma 7.1, eq. (7.3)) and Section 7.4 (notation $\|G\|_{x_0}$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleWeights.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform

namespace SymBoolFunc

open Polynomial Finset

/-- The maximum of `|G|` over the closed complex disk of radius `r`, written `‖G‖_r`. -/
noncomputable def polyDiskNorm (G : ℂ[X]) (r : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖G.eval x‖) '' Metric.closedBall (0 : ℂ) r)

/-- The weight `𝒲(X) = (1 + X²/n²)^{-n/2} max(1, X/x₀)^D` of `eq:monotone-weight-bound`. -/
noncomputable def monoWeight (n D : ℕ) (x₀ X : ℝ) : ℝ :=
  (Real.sqrt (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ * max 1 (X / x₀) ^ D

end SymBoolFunc


