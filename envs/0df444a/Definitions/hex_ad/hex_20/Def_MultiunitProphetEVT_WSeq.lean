-- Prove2me | Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq
-- name    : MultiunitProphetEVT_WSeq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:17.19066+00:00
-- url     : https://prove2.me/theorems/ad2032fb-fd4e-51db-9c1d-e58323ccf728
-- title:
--   The sequence $w_k$ of eq. (14)
-- statement:
--   $w_1=(1-\gamma^2)^{-1}$ and, for $k>1$,
--   $$w_k=\frac{k}{k+\gamma}\,w_{k-1}+\frac1{k+\gamma}\,\frac{k^{1-\gamma}}{1-\gamma}$$
--   (eq. (14), p. 14). The value at $k=0$ is a filler $0$ (the proof also sets $w_0=0$).
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 6.7, eq. (14), p. 14

import Mathlib

namespace MultiunitProphetEVT

/-!
# The sequence `w_k` of eq. (14)

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Proposition 6.7, eq. (14), p. 14 (PDF 14): `w_1 = (1 − γ²)^{−1}` and
`w_k = k/(k+γ)·w_{k−1} + (1/(k+γ))·k^{1−γ}/(1−γ)` for `k > 1`.

**Formalization Note.** `wSeq γ 0 = 0` is a filler (the proof of Proposition 6.7 also sets
`w_0 = 0`); `wSeq γ 1 = (1 − γ²)⁻¹` as printed and the recursion runs for `k ≥ 2`. The sequence
is used for `γ ∈ (−1, 1)`, where every denominator `k + γ`, `1 − γ`, `1 − γ²` is nonzero.
-/

/-- The sequence `{w_k}` of eq. (14) (p. 14). -/
noncomputable def wSeq (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      if k = 0 then (1 - γ ^ 2)⁻¹
      else ((k + 1 : ℝ) / ((k + 1 : ℝ) + γ)) * wSeq γ k +
        (1 / ((k + 1 : ℝ) + γ)) * ((k + 1 : ℝ) ^ (1 - γ) / (1 - γ))

end MultiunitProphetEVT


