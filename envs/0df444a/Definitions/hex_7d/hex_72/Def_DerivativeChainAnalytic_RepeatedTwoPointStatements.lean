-- Prove2me | Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
-- name    : DerivativeChainAnalytic_RepeatedTwoPointStatements
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-19T06:03:16.524812+00:00
-- url     : https://prove2.me/theorems/7d72e8cc-5ee6-5490-83be-45790df67ab0
-- title:
--   The repeated two-point family, coefficient majorant and prefix value
-- statement:
--   Defines $p_k=(X^2-1)^{2k}$. For $p$ of degree $D$, the coefficient radius is $\rho_m=\big(|[X^{D-m}]p|/\binom Dm\big)^{1/m}$ and the coefficient majorant is $\rho_D+2\sum_{m=2}^{D-1}\rho_m$.
--
--   For a tower of rows $r_0,\dots,r_n$ with top centroid $u$, the prefix value is the infimum, over rows $m\le n$ and balanced weights $w$ on $r_m$ at $u$, of
--   $$\sqrt{\sum_iw_iE_{r_m}(r_{m,i})^2}+\sqrt{(n-m)\Big(R^2-|u-o|^2-\sum_iw_i|r_{m,i}-u|^2\Big)},$$
--   where $E_{r_m}(v)$ is the least length of a derivative chain of $r_m$ ending at $v$.
-- source:
--   Derivative-chain formalization, Lean module RepeatedTwoPoint (October 2026).

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate
namespace DerivativeChainRepeatedTwoPoint
end DerivativeChainRepeatedTwoPoint

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

def repeatedPolynomial (k : ℕ) : ℂ[X] := (X^2-1)^(2*k)

def coefficientRadius (p : ℂ[X]) (m : ℕ) : ℝ :=
  (‖p.coeff (p.natDegree-m)‖/(p.natDegree.choose m:ℝ))^((m:ℝ)⁻¹)

def coefficientMajorant (p : ℂ[X]) : ℝ :=
  coefficientRadius p p.natDegree+2*∑ m∈Finset.Icc 2 (p.natDegree-1),coefficientRadius p m

end
end DerivativeChainRepeatedTwoPoint

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

noncomputable def retainedPrefixObjective {ι : Type*} [Fintype ι]
    (c r : ι → ℝ) (S h : ℝ) (w : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i,w i*c i)+Real.sqrt (h*(S-∑ i,w i*r i))

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainRepeatedTwoPoint
noncomputable section

def usefulPrefixObjective (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ) (m : ℕ)
    (w : Fin (m+1) → ℝ) : ℝ :=
  retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
    (fun i => ‖r m i-complexCentroid (r n)‖^2)
    (R^2-‖complexCentroid (r n)-o‖^2) ((n-m:ℕ):ℝ) w

def usefulPrefixValues (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ) : Set ℝ :=
  {b | ∃ (m : Fin (n+1)) (w : Fin (m.val+1) → ℝ),
    BalancedWeights (r m.val) (complexCentroid (r n)) w ∧
      b=usefulPrefixObjective r n o R m.val w}

def usefulPrefixValue (r : ComplexRootRows) (n : ℕ) (o : ℂ) (R : ℝ) : ℝ :=
  sInf (usefulPrefixValues r n o R)

end
end DerivativeChainRepeatedTwoPoint

end


