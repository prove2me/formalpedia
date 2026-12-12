-- Prove2me | Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
-- name    : SymBoolFunc_BinomialWeights
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:19:25.397196+00:00
-- url     : https://prove2.me/theorems/18a62d22-4408-57c1-b27c-94b58664a5b5
-- title:
--   Binomial probabilities $\binom nk p^k(1-p)^{n-k}$ and the flattening weights $b_k$
-- statement:
--   - **`binomialWeight n k p`** $=\binom nk p^k(1-p)^{n-k}$, the Bernstein polynomial evaluated at $p\in\mathbb R$.
--   - **`flatteningWeight n k a b`**: the averaged binomial probability
--   $$b_k=(n+1)\int_a^b\binom nk p^k(1-p)^{n-k}\,dp .$$
--
--   In Section 4.3 this is taken with $[a,b]=[p_-,p_+]$, $p_\pm=(1\pm\tau_0)/2$. Averaging over the bias $p$ makes the weights $b_k$ close to one on the central block $J_0$ (eqs. (4.5)–(4.6)). The weights $b_k$ build the polynomial $\mathcal A$ of (4.7), whose coefficients equal $Z_k$ on $J_0$ and which is small on an arc about $-1$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3, definition of $b_k$ before eq. (4.5). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/BinomialWeights.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

/-- A binomial probability, viewed as a polynomial in its parameter. -/
noncomputable def binomialWeight (n k : ℕ) (p : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval p

/-- The flattening coefficient associated with a probability interval `[a,b]`. -/
noncomputable def flatteningWeight (n k : ℕ) (a b : ℝ) : ℝ :=
  (n + 1 : ℝ) * ∫ p in a..b, binomialWeight n k p

end SymBoolFunc


