-- Prove2me | Definitions.hex_06.hex_a4.Def_Chemotaxis_Paper3_MinimalFormulaEigenvalue
-- name    : Chemotaxis_Paper3_MinimalFormulaEigenvalue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:56:01.178276+00:00
-- url     : https://prove2.me/theorems/06a454d8-808c-5c0b-a0f7-ec860ecdc862
-- title:
--   Minimal sensitivity condition and eventual stability statement with the Neumann eigenvalue as a parameter
-- statement:
--   These definitions restate the formula-level sensitivity condition and the eventual stability statement for the minimal chemotaxis model with the first nonzero Neumann eigenvalue $\lambda_*$ of the domain as an explicit real parameter. The minimal model has reaction coefficients $a=b=0$, density exponent $m=1$, and signal attenuation exponent $\beta\ge 1$. For a prescribed equilibrium density $u_*>0$ and bounds $\bar u,\underline v$, the sensitivity condition is the disjunction
--
--   $$
--   \bigl(0<\chi_0<H_1\bigr)\ \lor\ \bigl(\gamma=1\ \land\ 0<\chi_0<H_2\bigr),
--   $$
--
--   $$
--   H_1=\min\!\left\{\frac B2,\sqrt B,\frac{2\sqrt{\mu\lambda_*}\,(1+\underline v)^\beta}{\nu\,G(u_*,\bar u)}\right\},\qquad
--   H_2=\min\!\left\{\frac B2,\sqrt B,\frac{\mu(1+\underline v)^\beta}{\nu\,\bar u}\right\}.
--   $$
--
--   Here $B=2(2\beta-1)/\max\{2,\gamma\}$ is the model constant of the signal-energy criterion, and $G(u_*,\bar u)=u_*^{\gamma-1}\bar u$ when $\gamma\le 1$, while $G(u_*,\bar u)=\gamma\bar u^{\gamma}$ when $\gamma>1$. The eventual stability statement says that, whenever $a=b=0$, $m=1$ and $\beta\ge1$, every $u_*>0$ for which the condition holds at the chosen bounds $\bar u(u_*)$ and $\underline v(u_*)$ has its constant equilibrium $(u_*,v_*)$ eventually globally exponentially stable on the positive-time mass class: every positive bounded global classical solution of mass $u_*$ converges uniformly to $u_*$, and its $C^1$ distance to the equilibrium decays exponentially after a starting time that may depend on the solution.
--
--   The third definition is the coefficient left in the entropy estimate after the Poincaré inequality with constant $\lambda_*$, the elliptic multiplier and the power-difference bound,
--
--   $$
--   \frac{u_*}{2}\left(\lambda_*\,\bar u^{-2}-\frac{\chi_0^2\nu^2 S^2}{4\mu\,(1+\underline v)^{2\beta}}\right),
--   $$
--
--   where $S$ is the slope of the production power, equal to $u_*^{\gamma-1}$ when $\gamma\le1$ and to $\gamma\bar u^{\gamma-1}$ when $\gamma>1$. The definitions fix these formulas and the quantifier structure; they do not assert that the stability statement holds.
-- source:
--   Chemotaxis/Paper3/MinimalFormulaEigenvalue.lean, lines 26-57, Chemotaxis Lean formalization, commit 5321d0d3534f81b69039a6ee023513f69f93ab43

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_27.hex_33.Def_Chemotaxis_Paper3_IntervalDomainMinimalPowerDifference
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
/-- The two minimal formula conditions of Part III, Theorem 2.5, with the first
nonzero Neumann eigenvalue `lambdaStar` in the third entry of the first
threshold. -/
def MinimalGlobalStabilityFormulaConditionAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : Prop :=
  (0 < p.χ₀ ∧
      p.χ₀ < chiMinimal1Formula p lambdaStar uStar uBar vLower) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧
      p.χ₀ < chiMinimal2Formula p uBar vLower)
/-- Formula-level, package-free eventual version of Part III, Theorem 2.5, with
the first nonzero Neumann eigenvalue `lambdaStar` of the domain as a parameter. -/
def Theorem_2_5_EventualGlobalStabilityFormulaAt
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (lambdaStar : ℝ) (uBar vLower : ℝ → ℝ) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      MinimalGlobalStabilityFormulaConditionAt p lambdaStar uStar
          (uBar uStar) (vLower uStar) →
        EventuallyGloballyExponentiallyStableMinimal
          D p N eq.1 eq.2
/-- The coefficient left in the Section 8.1 entropy estimate after the
Poincaré inequality with constant `lambdaStar`, the elliptic multiplier, and the
power-difference bound. -/
def minimal1EntropyCoefficientAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  uStar / 2 *
    (lambdaStar * uBar ^ (-2 : ℝ) -
      p.χ₀ ^ 2 * p.ν ^ 2 * minimalPowerSlope p uStar uBar ^ 2 /
        (4 * p.μ * ((1 + vLower) ^ p.β) ^ 2))
end
end Chemotaxis.Paper3
end


