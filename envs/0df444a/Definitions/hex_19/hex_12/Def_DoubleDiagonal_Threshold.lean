-- Prove2me | Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold
-- name    : DoubleDiagonal_Threshold
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:10.570724+00:00
-- url     : https://prove2.me/theorems/19127af8-56f8-5db0-851a-81116f341553
-- title:
--   Critical threshold a*(α_L) and the threshold property
-- statement:
--   `thresholdA α_L` is a chosen $a>0$ with $\Psi(a,\alpha_L)=0$ (the threshold $a^*(\alpha_L)$ of Theorem 4; existence, uniqueness and the closed form (37) are conclusions of Theorem 4, not part of the definition). `IsBiasThreshold α_L b` is the threshold property of Theorem 1(iii): every $a\in(0,b)$ has $|\mathrm{Bias}_{DD}(\varepsilon)|<|\mathrm{Bias}_{TSRN}(\varepsilon)|$ for all sufficiently small $\varepsilon>0$, and every $a>b$ has the reverse strict inequality for all sufficiently small $\varepsilon>0$.
-- source:
--   arXiv:2610.41294v1, Theorem 1(iii), p. 12, and Theorem 4, p. 13 (PDF 12-13)

import Mathlib
import Definitions.hex_26.hex_d1.Def_DoubleDiagonal_CombinedBias

/-!
# The critical threshold a*(α_L) (Chawla–Syrgkanis, Theorems 1 and 4)

arXiv:2610.41294v1, Theorem 1(iii) (p. 12) and Theorem 4 (p. 13).  The threshold is the zero
of `Ψ(·, α_L)` on `(0, ∞)`; its uniqueness and closed form (37) are conclusions of Theorem 4,
not part of the definition.
-/

namespace DoubleDiagonal

/-- `a*(α_L)`: a chosen `a > 0` with `Ψ(a, α_L) = 0` (Theorem 4, p. 13). -/
noncomputable def thresholdA (αL : ℝ) : ℝ :=
  Classical.epsilon (fun a : ℝ => 0 < a ∧ combinedBias a αL = 0)

/-- The threshold property of Theorem 1(iii), p. 12, for `b` at listing share `α_L`: every
outside option `a ∈ (0, b)` gives `|Bias_DD(ε)| < |Bias_TSRN(ε)|` for all sufficiently small
`ε > 0`, and every `a > b` gives `|Bias_DD(ε)| > |Bias_TSRN(ε)|` for all sufficiently small
`ε > 0`. -/
def IsBiasThreshold (αL b : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    (a < b → ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a αL ε| < |biasTSRN a αL ε|) ∧
    (b < a → ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasTSRN a αL ε| < |biasDD a αL ε|)

end DoubleDiagonal


