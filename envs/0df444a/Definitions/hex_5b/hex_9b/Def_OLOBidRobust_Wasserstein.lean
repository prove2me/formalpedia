-- Prove2me | Definitions.hex_5b.hex_9b.Def_OLOBidRobust_Wasserstein
-- name    : OLOBidRobust_Wasserstein
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:09.617994+00:00
-- url     : https://prove2.me/theorems/5b9b0977-08ac-5ec8-8bca-a31f13b334c3
-- title:
--   Appendix A — the generalized inverse F⁻(u) = inf {v ∈ ℝ | F(v) ≥ u} of a CDF on the real line
-- statement:
--   For a CDF $F:\mathbb R\to[0,1]$, $F^-(u)=\inf\{v\in\mathbb R: F(v)\ge u\}$ (finite for $u\in(0,1)$).
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Appendix A, Lemma 6, p. 23 (PDF 25)

import Mathlib

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

noncomputable section

namespace OLOBidRobust

/-- The generalized inverse of a CDF `F : ℝ → [0, 1]` on the real line (Appendix A, p. 23,
arXiv:2602.12253v2): `F⁻(u) = inf {v ∈ ℝ | F(v) ≥ u}`. For a CDF and `u ∈ (0, 1)` the set is
nonempty and bounded below. -/
def genInvR (F : ℝ → ℝ) (u : ℝ) : ℝ := sInf {v : ℝ | u ≤ F v}

end OLOBidRobust


