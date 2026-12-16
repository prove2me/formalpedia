-- Prove2me | Definitions.hex_93.hex_9e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedFluxDQ
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedFluxDQ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:47.916001+00:00
-- url     : https://prove2.me/theorems/939e0b72-2530-5fcc-8f91-401e1c5120f0
-- title:
--   Matched four-profile chemotactic flux quotients
-- statement:
--   Let $\mathcal E[a]$ be the frozen elliptic response to a whole-line profile $a$, and set $F[a]=a^m\partial_x\mathcal E[a]$. For profile pairs $(a_2,b_2)$ and $(a_1,b_1)$ and real increment $h$, the bundle defines
--   $$
--   Q_F=\frac{(F[a_2]-F[b_2])-(F[a_1]-F[b_1])}{h},\qquad Q=\frac{(a_2-b_2)-(a_1-b_1)}{h}.
--   $$
--   It also defines the pointwise perturbation sum $|a_1-b_1|+|a_2-b_2|$ and the power coefficient $A_r=rM^{r-1}$. The second power coefficient is $rB_{\mathrm{rel}}M^{r-1}$ for $r<2$ and $r(r-1)M^{r-2}D_U$ for $r\ge2$. The cap-weighted squared flux quotient is assigned a four-component majorant and separate coefficients for the quotient and perturbation value energies. Writing $K=(1-\eta)^{-1}$, the quotient energy coefficient is $4[(3M^\gamma A_m)^2+M^{2m}K^2(2A_\gamma)^2]$. The value energy coefficient is parametrized by $M$, $B_{\mathrm{rel}}$, $D_U$, $\eta$, and $h$.
--
--   These objects organize the matched flux estimate into contributions from the perturbation quotient and the perturbation values themselves.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedFluxDQ.lean, lines 13-1049, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
import Definitions.hex_63.hex_58.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileResolver
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
def fourProfileFluxQuotient (p : CMParams) (h : ℝ)
    (a2 b2 a1 b1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((a2 x ^ p.m * deriv (frozenElliptic p a2) x -
      b2 x ^ p.m * deriv (frozenElliptic p b2) x) -
    (a1 x ^ p.m * deriv (frozenElliptic p a1) x -
      b1 x ^ p.m * deriv (frozenElliptic p b1) x)) / h
def fourProfilePerturbationQuotient (h : ℝ)
    (a2 b2 a1 b1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((a2 x - b2 x) - (a1 x - b1 x)) / h
def fourProfilePerturbationSum
    (a2 b2 a1 b1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  |a1 x - b1 x| + |a2 x - b2 x|
def fourProfilePowerLowerConstant (m M Brel DU : ℝ) : ℝ :=
  if m < 2 then m * Brel * M ^ (m - 1)
  else m * (m - 1) * M ^ (m - 2) * DU
def fourProfilePowerLinearConstant (m M : ℝ) : ℝ :=
  m * M ^ (m - 1)
/-- Explicit four-component cap-square majorant for the genuine matched
flux quotient.  Each non-quotient component is itself produced from the
value perturbation by the preceding shift/resolver theorems. -/
def shiftedFourProfileFluxBoundRHS (p : CMParams)
    (M Brel DU eta R h : ℝ) (u U : ℝ → ℝ) : ℝ :=
  4 * ((3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
          (∫ x : ℝ, capWeight eta R x *
            |fourProfilePerturbationQuotient h
              (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) +
        (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
            2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) ^ 2 *
          (∫ x : ℝ, capWeight eta R x *
            |fourProfilePerturbationSum
              (fun y => u (y + h)) (fun y => U (y + h)) u U x| ^ 2) +
        (fourProfilePowerLinearConstant p.m M * DU) ^ 2 *
          (∫ x : ℝ, capWeight eta R x *
            |deriv (frozenElliptic p (fun y => u (y + h))) x -
              deriv (frozenElliptic p (fun y => U (y + h))) x| ^ 2) +
        (M ^ p.m) ^ 2 *
          ∫ x : ℝ, capWeight eta R x *
            |fourProfileResolverGradient p
              (fun y => u (y + h)) u (fun y => U (y + h)) U x / h| ^ 2)
/-- Coefficient of the perturbation difference-quotient energy in the fully
collapsed matched flux estimate. -/
def matchedFluxQuotientQSquareConstant
    (p : CMParams) (M eta : ℝ) : ℝ :=
  let Am := fourProfilePowerLinearConstant p.m M
  let Ag := fourProfilePowerLinearConstant p.γ M
  let K := 1 / (1 - eta)
  let Cq := 3 * M ^ p.γ * Am
  let Cf := M ^ p.m
  4 * (Cq ^ 2 + Cf ^ 2 * K ^ 2 * (2 * Ag) ^ 2)
/-- Coefficient of the perturbation value energy in the fully collapsed
matched flux estimate. -/
def matchedFluxQuotientWSquareConstant
    (p : CMParams) (M Brel DU eta h : ℝ) : ℝ :=
  let Am := fourProfilePowerLinearConstant p.m M
  let Cm := fourProfilePowerLowerConstant p.m M Brel DU
  let Ag := fourProfilePowerLinearConstant p.γ M
  let Cg := fourProfilePowerLowerConstant p.γ M Brel DU
  let K := 1 / (1 - eta)
  let E := Real.exp (2 * eta * |h|)
  let S := 2 * (1 + E)
  let Cw := 3 * M ^ p.γ * Cm + 2 * M ^ p.γ * Am
  let Cd := Am * DU
  let Cf := M ^ p.m
  4 * (Cw ^ 2 * S + Cd ^ 2 * (K * Ag) ^ 2 * E +
    Cf ^ 2 * K ^ 2 * (2 * Cg) ^ 2 * S)
end Chemotaxis.Paper1
end
end


