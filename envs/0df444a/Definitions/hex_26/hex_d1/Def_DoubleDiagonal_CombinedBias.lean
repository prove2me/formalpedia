-- Prove2me | Definitions.hex_26.hex_d1.Def_DoubleDiagonal_CombinedBias
-- name    : DoubleDiagonal_CombinedBias
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:12.578481+00:00
-- url     : https://prove2.me/theorems/26d1adc6-004f-5536-9963-906bc30d3fcd
-- title:
--   Combined bias function Ψ
-- statement:
--   $\Psi(a,\alpha_L)=\mathcal B_{DD}(a,\alpha_L)+\mathcal B_{TSRN}(a,\alpha_L)$ (§7.4).
-- source:
--   arXiv:2610.41294v1, Section 7.4, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_9d.hex_ea.Def_DoubleDiagonal_BiasCoeff

/-!
# The combined bias function Ψ (Chawla–Syrgkanis, §7.4)

arXiv:2610.41294v1, Section 7.4, p. 13.
-/

namespace DoubleDiagonal

/-- `Ψ(a, α_L) = ℬ_DD(a, α_L) + ℬ_TSRN(a, α_L)` (Combined Bias Function, p. 13). -/
noncomputable def combinedBias (a αL : ℝ) : ℝ := biasCoeffDD a αL + biasCoeffTSRN a αL

end DoubleDiagonal


