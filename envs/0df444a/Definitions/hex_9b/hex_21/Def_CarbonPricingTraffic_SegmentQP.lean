-- Prove2me | Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP
-- name    : CarbonPricingTraffic_SegmentQP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:16.874744+00:00
-- url     : https://prove2.me/theorems/9b212846-36b7-5d8e-b4ed-952c45015564
-- title:
--   The segment quadratic program $(\mathrm{QP}_\lambda)$ of Lemma 5.2
-- statement:
--   Let $G=(V,E)$ be a Section 5 network whose edge travel times $c^0_e$ are continuous, strictly increasing and piecewise affine with breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}$ (and $\sigma_{e,K+1}=\infty$), so that $c^0_e(z)=a_{e,k}z+b_{e,k}$ for $\sigma_{e,k}\le z<\sigma_{e,k+1}$, and let $c^\lambda_e(z)=c^0_e(z)+g_e\lambda$ be the priced edge cost at price $\lambda$.
--
--   This file defines the data of the quadratic program $(\mathrm{QP}_\lambda)$ used in the proof of Lemma 5.2:
--
--   1. the breakpoints $\sigma_{e,k}$ for $k=0,\dots,K$;
--   2. the segment capacities $u_{e,k}=\sigma_{e,k+1}-\sigma_{e,k}$ for $k<K$ (the last segment $K$ is unbounded);
--   3. the segment costs
--   $$q^\lambda_{e,k}(y)=\frac{a_{e,k}}{2}\,y^2+c^\lambda_e(\sigma_{e,k})\,y;$$
--   4. the feasible set: pairs $(x,y)$ of a feasible path flow $x\in F$ and segment loads $y_{e,k}$ with
--   $$x_e=\sum_{k=0}^K y_{e,k},\qquad 0\le y_{e,k}\le u_{e,k}\ (k<K),\qquad y_{e,K}\ge0;$$
--   5. the objective $\sum_{e\in E}\sum_{k=0}^K q^\lambda_{e,k}(y_{e,k})$.
--
--   The variable $y_{e,k}$ is the part of the edge load $x_e$ routed through the $k$-th affine piece of $c^\lambda_e$. The program replaces the piecewise quadratic Beckmann potential by a smooth convex quadratic objective with affine constraints.
--
--   **Formalization Note.** Flows are path flows on simple paths and $x_e$ is the edge load `load`; $\sigma_{e,0}=0$ and $\sigma_{e,k}=$ `bp e (k-1)` for $1\le k\le K$. The objective takes the price $\lambda$ as the real parameter `t`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, pp. 27-28 (definitions of u_{e,k}, q^λ_{e,k} and the program (QP_λ))

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-!
# The segment quadratic program `(QP_λ)` of Lemma 5.2

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, proof of Lemma 5.2, pp. 27–28: the breakpoints `σ_{e,k}`, the segment
capacities `u_{e,k} = σ_{e,k+1} − σ_{e,k}` (`u_{e,K} = ∞`), the segment costs
`q^λ_{e,k}(y) = (a_{e,k}/2) y² + c^λ_e(σ_{e,k}) y`, and the program
`min ∑_e ∑_k q^λ_{e,k}(y_{e,k})` subject to `x_e = ∑_k y_{e,k}`, `0 ≤ y_{e,k} ≤ u_{e,k}` (`k < K`),
`y_{e,K} ≥ 0`, `x ∈ F`.

**Formalization Note.** Flows are path flows on simple paths; `x_e` is the edge load `load`.
`σ_{e,0} = 0` and `σ_{e,k} = bp e (k − 1)` for `1 ≤ k ≤ K`.
-/

namespace PANetwork

variable (N : PANetwork)

/-- The breakpoint `σ_{e,k}` (`σ_{e,0} = 0`). -/
noncomputable def sigma (e : Fin N.nE) (k : Fin (N.K + 1)) : ℝ :=
  if h : k.val = 0 then 0 else N.bp e ⟨k.val - 1, by omega⟩

/-- The capacity `u_{e,k} = σ_{e,k+1} − σ_{e,k}` of the bounded segment `k < K`. -/
noncomputable def segCap (e : Fin N.nE) (k : Fin N.K) : ℝ :=
  N.sigma e k.succ - N.sigma e k.castSucc

/-- The segment cost `q^λ_{e,k}(y) = (a_{e,k}/2) y² + c^λ_e(σ_{e,k}) y`. -/
noncomputable def segCost (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y : ℝ) : ℝ :=
  N.slope e k / 2 * y ^ 2 + N.edgeCost e t (N.sigma e k) * y

/-- The feasible set of `(QP_λ)`: a feasible path flow `x` and segment loads `y`. -/
def qpFeasible (hN : N.WellFormed) : Set (N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)) :=
  {z | z.1 ∈ (N.toInst hN).feasible ∧ (∀ e, N.load z.1 e = ∑ k, z.2 e k) ∧
    (∀ e k, 0 ≤ z.2 e k) ∧ ∀ e (k : Fin N.K), z.2 e k.castSucc ≤ N.segCap e k}

/-- The objective `∑_e ∑_k q^λ_{e,k}(y_{e,k})` of `(QP_λ)`. -/
noncomputable def qpObj (t : ℝ) (y : Fin N.nE → Fin (N.K + 1) → ℝ) : ℝ :=
  ∑ e, ∑ k, N.segCost t e k (y e k)

end PANetwork

end CarbonPricingTraffic


