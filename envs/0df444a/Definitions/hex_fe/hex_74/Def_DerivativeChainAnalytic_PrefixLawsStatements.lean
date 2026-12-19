-- Prove2me | Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
-- name    : DerivativeChainAnalytic_PrefixLawsStatements
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-19T05:59:27.367246+00:00
-- url     : https://prove2.me/theorems/fe74f627-7a95-5f11-9056-ca15fd12c57f
-- title:
--   Row covariance, transverse variance, local reach and Menger curvature
-- statement:
--   Auxiliary quantities for derivative towers:
--
--   1. the $2\times2$ covariance of row $r_k$ about $r_{0,0}$ with uniform weights;
--   2. the transverse variance $\tfrac12\big(\sum w_i|z_i-u|^2-|\sum w_i(z_i-u)^2|\big)$ of a weighted planar law about $u$;
--   3. the local reach of points $y_i$ at $x$: the supremum of $\sum p_i|y_i-x|^2/\sum p_i|y_i-x|$ over weights $p$ balanced at $x$ with positive denominator;
--   4. the sum $\sum|w-x|^{-2}$ over a multiset of points;
--   5. the Menger curvature $\dfrac{2|(y-x)\times(z-x)|}{|y-x||z-x||y-z|}$;
--   6. the index type of the points in rows $0,\dots,n-1$.
-- source:
--   Derivative-chain formalization, Lean module PrefixLaws (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

noncomputable def localMeanDistance {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) (p : ι → ℝ) : ℝ :=
  ∑ i,p i*‖y i-x‖

noncomputable def localSquareDistance {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) (p : ι → ℝ) : ℝ :=
  ∑ i,p i*‖y i-x‖^2

noncomputable def localReachValues {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) : Set ℝ :=
  {t | ∃ p,BalancedWeights y x p ∧ 0<localMeanDistance y x p ∧ t=localSquareDistance y x p/localMeanDistance y x p}

noncomputable def localReach {ι : Type} [Fintype ι] (y : ι → ℂ) (x : ℂ) : ℝ := sSup (localReachValues y x)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

noncomputable def inverseSquareSum (s : Multiset ℂ) (x : ℂ) : ℝ :=
  (s.map (fun w => (‖w-x‖^2)⁻¹)).sum

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

noncomputable def uniformRowCovariance (r : ComplexRootRows) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  centeredMomentMatrix (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) (r k) (r 0 0)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section


noncomputable def momentTransverseVariance {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) : ℝ :=
  ((∑ i,w i*‖z i-u‖^2)-‖∑ i,(w i:ℂ)*(z i-u)^2‖)/2

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

abbrev UniformTransitionNode (n : ℕ) := Σ k : Fin n,Fin (k.val+1)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

noncomputable def mengerCurvature (x y z : ℂ) : ℝ :=
  2*|((y-x).re*(z-x).im-(y-x).im*(z-x).re)|/(‖y-x‖*‖z-x‖*‖y-z‖)

end
end DerivativeChainPrefixLaws

end


