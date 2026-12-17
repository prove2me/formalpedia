-- Prove2me | Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
-- name    : BKMultiUnit_lambdaRegClass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:35.12401+00:00
-- url     : https://prove2.me/theorems/8d57bab2-0858-5fab-a667-8a9e1bff4101
-- title:
--   The class $\mathcal F_{(\lambda\text{-Reg})}$ of $\lambda$-regular distributions ($\mathcal F_{Reg}$ at $\lambda=1$, $\mathcal F_{MHR}$ at $\lambda=0$)
-- statement:
--   **$\lambda$-regularity** (Section 2): $F$ is $\lambda$-regular, $\lambda\in[0,1]$, if $\lambda v-\frac{1-F(v)}{f(v)}$ is non-decreasing. $\lambda=1$ is regularity ($\mathcal F_{Reg}$) and $\lambda=0$ is the monotone hazard rate condition ($\mathcal F_{MHR}$).
--
--   The class `lambdaRegClass λ` consists of the valuation distributions $\mu$ such that:
--   1. $\mu$ is $\lambda$-regular in the atom-tolerant form. With the closed tail $S(v)=\mu([v,\infty))$, the map $v\mapsto (S(v)^{-\lambda}-1)/\lambda$ (for $\lambda\in(0,1]$), respectively $v\mapsto-\log S(v)$ (for $\lambda=0$), is convex on $\{v\ge0: S(v)>0\}$. This is the published definition `SinglePointPricing.Det.IsAlphaSR (1 − λ)`.
--   2. Some monopoly price lies in the support of $\mu$ (the paper's standing assumption on p. 8).
--
--   For a distribution with a density, condition 1 is the paper's condition. Unlike the paper's density assumption, it also admits an atom at the top of the support, which the paper's worst-case distributions $F_{(\lambda,r)}$ have. Interior atoms and interior gaps are excluded by convexity. The class is used for $\lambda\in[0,1]$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2, pp. 8–9

import Mathlib
import Definitions.hex_48.hex_e7.Def_SinglePointPricing_Det_Setting
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
import Definitions.hex_6a.hex_1c.Def_BKMultiUnit_IsMonopolyReserve

open MeasureTheory

namespace BKMultiUnit

/-- The class `F_(λ-Reg)` of **λ-regular valuation distributions** (Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2
"Classic distribution families", p. 9 (PDF p. 9), with the standing model of p. 8):
`λ · v − (1 − F(v))/f(v)` non-decreasing; `λ = 1` is `F_Reg` (regular), `λ = 0` is `F_MHR`
(monotone hazard rate).

A member is a valuation distribution (probability measure on `[0, ∞)`, `IsValueDist`) that is
λ-regular and has a monopoly price in its support (p. 8: "there exists a price `p ∈ supp(F)` that
maximizes the expected revenue `p · (1 − F(p))`").

Formalization Note. λ-regularity is the published atom-tolerant form
`SinglePointPricing.Det.IsAlphaSR (1 − λ)`: with the closed tail `S(v) = μ([v, ∞))`, the map
`v ↦ (S(v)^{−λ} − 1)/λ` (for `λ ∈ (0, 1]`), resp. `v ↦ −log S(v)` (for `λ = 0`), is convex on
`{v ≥ 0 : S(v) > 0}`. For a distribution with a density this is the paper's condition
(`(S^{−λ})'' = λ S^{−λ}(h' + λ h²)` with `h = f/S`); unlike the paper's density assumption it also
admits an atom at the top of the support, which the paper's worst-case distributions
`F_(λ,r)` have (pp. 12, 15). Interior atoms and interior gaps of the support are excluded by
convexity. The class is used only for `λ ∈ [0, 1]`. -/
def lambdaRegClass (lam : ℝ) : Set (Measure ℝ) :=
  {μ | IsValueDist μ ∧ SinglePointPricing.Det.IsAlphaSR (1 - lam) μ ∧
    ∃ p ∈ μ.support, IsMonopolyReserve μ p}

end BKMultiUnit


