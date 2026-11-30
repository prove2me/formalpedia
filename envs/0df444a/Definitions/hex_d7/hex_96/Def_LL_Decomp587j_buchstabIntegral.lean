-- Prove2me | Definitions.hex_d7.hex_96.Def_LL_Decomp587j_buchstabIntegral
-- name    : LL_Decomp587j_buchstabIntegral
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-18T01:15:41.065901+00:00
-- url     : https://prove2.me/theorems/d79614a9-5218-47c0-bee7-d7895302dd94
-- title:
--   The Buchstab integral over an ordered box
-- statement:
--   For $\omega:\mathbb R\to\mathbb R$, $n\in\mathbb N$, vectors $\ell,h\in\mathbb R^{n+2}$ with coordinates indexed by $0,\dots,n+1$, and $\varphi\in\mathbb R$, the real number $\int_D \omega\bigl((\varphi-\sum_j x_j)/x_n\bigr)\,\bigl((\prod_j x_j)\,x_n\bigr)^{-1}\,dx$, the integral with respect to Lebesgue measure on $\mathbb R^{n+2}$ over the set $D$ of monotone $x$ with $\ell_j\le x_j\le h_j$ for all $j$. Here $x_n$ is the penultimate coordinate, so it appears squared in the denominator. As for every Bochner integral, the value is $0$ if the integrand is not integrable on $D$.

import Mathlib
import Definitions.hex_d9.hex_2b.Def_LL_Decomp587j_domain

open Real Set MeasureTheory
open scoped Classical

namespace LL_Decomp587j

noncomputable section

def buchstabIntegral (ω : ℝ → ℝ) (n : ℕ) (lo hi : Fin (n + 2) → ℝ) (φ : ℝ) : ℝ :=
  ∫ x in domain lo hi,
    ω ((φ - ∑ j, x j) / x ⟨n, by omega⟩) / ((∏ j, x j) * x ⟨n, by omega⟩)

end

end LL_Decomp587j


