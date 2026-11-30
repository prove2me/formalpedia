-- Prove2me | Definitions.hex_85.hex_a6.Def_LL_Decomp587k_buchstabIntegral
-- name    : LL_Decomp587k_buchstabIntegral
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-20T07:41:54.838547+00:00
-- url     : https://prove2.me/theorems/85a6f491-26d3-4df0-818e-c41c3a0bd16f
-- title:
--   The Buchstab integral over an ordered box
-- statement:
--   For $\omega:\mathbb R\to\mathbb R$, $n\in\mathbb N$, vectors $\ell,h\in\mathbb R^{n+2}$ with coordinates indexed by $0,\dots,n+1$, and $\varphi\in\mathbb R$, the real number $\int_D \omega\bigl((\varphi-\sum_j x_j)/x_n\bigr)\,\bigl((\prod_j x_j)\,x_n\bigr)^{-1}\,dx$, the integral with respect to Lebesgue measure on $\mathbb R^{n+2}$ over the set $D$ of monotone $x$ with $\ell_j\le x_j\le h_j$ for all $j$. Here $x_n$ is the penultimate coordinate, so it appears squared in the denominator. As for every Bochner integral, the value is $0$ if the integrand is not integrable on $D$.

import Mathlib
import Definitions.hex_24.hex_27.Def_LL_Decomp587k_domain

namespace LL_Decomp587k

noncomputable section

open Real Set MeasureTheory
open scoped Classical

def buchstabIntegral (ω : ℝ → ℝ) (n : ℕ) (lo hi : Fin (n + 2) → ℝ) (φ : ℝ) : ℝ :=
  ∫ x in domain lo hi,
    ω ((φ - ∑ j, x j) / x ⟨n, by omega⟩) / ((∏ j, x j) * x ⟨n, by omega⟩)

end

end LL_Decomp587k


