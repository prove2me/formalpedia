-- Prove2me | Definitions.hex_9e.hex_b6.Def_OLOBidRobust_Example
-- name    : OLOBidRobust_Example
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:41.276484+00:00
-- url     : https://prove2.me/theorems/9eb69497-c731-555a-b587-9acaf7afac2b
-- title:
--   Appendix B — Example 1: the truncated equi-revenue distribution, the reserve prices and the strategies of the proof of Theorem 3
-- statement:
--   Bids $0,1/8,1/4$ ($K=2$, $\varepsilon=1/8$). $F(x)=0$ for $x\le1/8$, $1-1/(8x)$ for $1/8<x<3/4$, $1/3+2x/3$ for $x\ge3/4$, with density $f=F'$. Reserve prices $h_t=1/4$ for $t\le T/2$ and $1/8$ for $t>T/2$. Strategies: $s_t(v)=0$ for $v\le1/4$ and $1/4$ for $v>1/4$ when $t\le T/2$; $s_t(v)=1/8$ for $v\le1/2$ and $1/4$ for $v>1/2$ when $t>T/2$.
--
--   **Formalization Note.** The distribution is the Lebesgue measure with density $f$ (set to $0$ outside $[0,1]$); Theorem 3 asserts that its CDF is $F$ on $[0,1]$. The deterministic reserve sequence is a point mass in the sequence-distribution model. Lean round $t$ is the paper's round $t+1$.
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Appendix B, pp. 23-25 (PDF 25-27)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical

noncomputable section

namespace OLOBidRobust

/-! Example 1 and the instance of the proof of Theorem 3 (arXiv:2602.12253v2, Appendix B,
pp. 23-25 (PDF 25-27)). Bids `b_0 = 0`, `b_1 = 1/8`, `b_2 = 1/4`: `K = 2`, `ε = 1/8`. -/

/-- The CDF of Example 1 (p. 23): `F(x) = 0` for `x ≤ 1/8`, `1 − 1/(8x)` for `1/8 < x < 3/4`,
`1/3 + 2x/3` for `x ≥ 3/4` (on `[0, 1]`). -/
def exF (x : ℝ) : ℝ :=
  if x ≤ 1 / 8 then 0 else if x < 3 / 4 then 1 - 1 / (8 * x) else 1 / 3 + 2 * x / 3

/-- The density `f = F'` of Example 1 (p. 24), set to `0` outside `[0, 1]`. -/
def exDensity (x : ℝ) : ℝ :=
  if x ≤ 1 / 8 then 0 else if x < 3 / 4 then 1 / (8 * x ^ 2) else if x ≤ 1 then 2 / 3 else 0

/-- The value distribution of Example 1: Lebesgue measure with density `exDensity`. -/
def exMu : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (exDensity x))

/-- The competing bids of the proof of Theorem 3 (p. 24): `h_t = b_2 = 1/4` for `t ≤ T/2` and
`h_t = b_1 = 1/8` for `t > T/2` (Lean round `t` is the paper's round `t + 1`). -/
def exSeq (T : ℕ) : Fin T → Fin 3 := fun t => if 2 * (t.val + 1) ≤ T then 2 else 1

/-- The point mass on `exSeq T` (the competing bids are deterministic). -/
def exSeqLaw (T : ℕ) : (Fin T → Fin 3) → ℝ := fun hs => if hs = exSeq T then 1 else 0

/-- The strategies of the proof of Theorem 3 (p. 24): for `t ≤ T/2`, `s_t(v) = 0` if `v ≤ 1/4` and
`1/4` if `v > 1/4`; for `t > T/2`, `s_t(v) = 1/8` if `v ≤ 1/2` and `1/4` if `v > 1/2`
(bid indices `0, 1, 2`). -/
def exStrat (T : ℕ) : Fin T → Strategy 2 := fun t v =>
  if 2 * (t.val + 1) ≤ T then (if v ≤ 1 / 4 then 0 else 2) else (if v ≤ 1 / 2 then 1 else 2)

end OLOBidRobust


