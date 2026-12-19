-- Prove2me | Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
-- name    : DerivativeChainAnalytic_DenseCoefficientStatements
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-19T06:30:09.109479+00:00
-- url     : https://prove2.me/theorems/1f80ca5e-b429-5cda-b4f6-0ba8546cd23c
-- title:
--   Centered coefficient radii, coefficient budget and root deviation
-- statement:
--   Let $p\in\mathbb C[X]$ be of degree $n$ with centroid of roots $\bar p$, and let $q(X)=p(X+\bar p)$. Put $\rho_m=\Big(|[X^{n-m}]q|\big/\binom nm\Big)^{1/m}$ and $\sigma^2=\frac1n\sum_{p(w)=0}|w-\bar p|^2$ (with multiplicity).
--
--   The bundle defines $\rho_m$, the budget $\rho_n+2\sum_{m=2}^{n-1}\rho_m$, and $\sigma\ge0$.
-- source:
--   Derivative-chain formalization, Lean module DenseCoefficient (October 2026).

import Mathlib
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_92.hex_06.Def_DerivativeChainContinuation_AppellCoefficients
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
noncomputable section

def jetRadius (p : ℂ[X]) (m : ℕ) : ℝ :=
  ‖appellCoefficients (centeredSource p) m‖^((m:ℝ)⁻¹)
def coefficientBudget (p : ℂ[X]) : ℝ :=
  DerivativeChainRepeatedTwoPoint.coefficientMajorant (centeredSource p)
def sourceSigma (p : ℂ[X]) : ℝ := Real.sqrt (rootVariance (centeredSource p))

end
end DerivativeChainDenseCoefficientLeakage

end


