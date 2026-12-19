-- Prove2me | Definitions.hex_74.hex_a5.Def_DerivativeChainAnalytic_RegularStarStatements
-- name    : DerivativeChainAnalytic_RegularStarStatements
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-19T06:49:37.691001+00:00
-- url     : https://prove2.me/theorems/74a5a8b2-66c4-5ee1-8c48-a88e51d16416
-- title:
--   Anchor and pair ratios of the family $(X^d-1)^M$
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. $W_1(P,Q)$ is the minimal transport cost for $|x-y|$ between the uniform root distributions of $P$ and $Q$ (with multiplicity). Put $A(p)=\dfrac{S(p,p)-S(p,\hat p)}{\deg p}$ and $D(p)=\tfrac12S(p,p)-\tfrac12S(\hat p,\hat p)$.
--
--   The bundle defines the ratios $\dfrac{(\deg p-1)W_1(p,\hat p)}{A(p)}$ and $\dfrac{\deg p(\deg p-1)W_1(p,\hat p)}{D(p)}$, the sets of their values on $(X^d-1)^M$ with $d\ge2$, $M\ge1$, and the constant $\pi/(4-\pi)$.
-- source:
--   Derivative-chain formalization, Lean module RegularStar (October 2026).

import Mathlib
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_fc.hex_68.Def_DerivativeChainGini_DivisorRootTransport
import Definitions.hex_79.hex_60.Def_DerivativeChainGini_GiniBinomialFamily
import Definitions.hex_a3.hex_e1.Def_DerivativeChainGini_PairDropPolynomialPower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPowerTransport
end DerivativeChainPowerTransport
namespace DerivativeChainRegularStar
end DerivativeChainRegularStar

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily DerivativeChainPowerTransport
namespace DerivativeChainRegularStar
noncomputable section

def anchorTransportRatio (p : ℂ[X]) : ℝ :=
  ((p.natDegree:ℝ)-1)*uniformRootW1 p (monicDerivative p)/rootAnchor p (monicDerivative p)
def pairTransportRatio (p : ℂ[X]) : ℝ :=
  (p.natDegree:ℝ)*((p.natDegree:ℝ)-1)*uniformRootW1 p (monicDerivative p)/pairDrop p (monicDerivative p)

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

def starSharpConstant : ℝ := Real.pi/(4-Real.pi)

end
end DerivativeChainRegularStar

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators Topology
open Filter Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
noncomputable section

def regularAnchorValues : Set ℝ :=
  {v | ∃ n M : ℕ,1 ≤ M ∧ v=anchorTransportRatio (base n^M)}
def regularPairValues : Set ℝ :=
  {v | ∃ n M : ℕ,1 ≤ M ∧ v=pairTransportRatio (base n^M)}

end
end DerivativeChainRegularStar

end


