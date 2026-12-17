-- Prove2me | Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar
-- name    : AnonPricingLarge_betaStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:13.237399+00:00
-- url     : https://prove2.me/theorems/58a0b470-e8bb-5d4b-862b-99ce0d72b8a6
-- title:
--   $\beta_k=D^{*-1}_k(e^{-k})$ (equation (9))
-- statement:
--   Equation (9): $\beta:=D_1^{-1}(e^{-k})$. Here $\beta_k=\inf\{x>1/k:\ D^*_k(x)=e^{-k}\}$; $D^*_k$ is strictly increasing on $(1/k,\infty)$, so the set is $\{\beta_k\}$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.3, equation (9), p. 16

import Mathlib
import Definitions.hex_f6.hex_30.Def_AnonPricingLarge_DStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`β = D_1^{−1}(e^{−k})` (equation (9)).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.3, equation (9), p. 16:
"`β := D_1^{−1}(e^{−k})`".

`betaStar k = inf{x > 1/k : D*_k(x) = e^{−k}}`.

**Formalization Note.** `D*_k` is strictly increasing on `(1/k, ∞)` (because `λ*_k` is strictly decreasing), so the
set is the singleton `{β}` and the infimum is `β`. -/
noncomputable def betaStar (k : ℕ) : ℝ :=
  sInf {x : ℝ | 1 / (k : ℝ) < x ∧ DStar k x = Real.exp (-(k : ℝ))}

end AnonPricingLarge


