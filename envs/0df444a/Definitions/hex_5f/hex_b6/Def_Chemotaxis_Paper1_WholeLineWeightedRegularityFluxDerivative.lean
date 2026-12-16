-- Prove2me | Definitions.hex_5f.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:36.553102+00:00
-- url     : https://prove2.me/theorems/5fb6cfd0-69a0-5efe-a075-efc0b4ed852d
-- title:
--   Corrected weighted chemotactic flux derivative and its squared $H^1$ budget on the real line
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$ with $m,\alpha,\gamma\ge 1$. For $u,v\colon\mathbb R\times\mathbb R\to\mathbb R$, a profile $U\colon\mathbb R\to\mathbb R$, and $t,x\in\mathbb R$, let $a_\beta(t,x)$ be the divided difference of $s\mapsto s^\beta$ at $u(t,x)$ and $U(x)$, with value $\beta U(x)^{\beta-1}$ when the endpoints coincide. Writing $u,v,U$ and their spatial derivatives at the indicated arguments, define
--   $$
--   (b_1,b_2,b_3,b_4)=\bigl(mv_xu^{m-1},\,mU'v_xa_{m-1},\,mU^{m-1}U',\,U^m\bigr),\qquad c=va_m-a_{m+\gamma}.
--   $$
--   For a real weight parameter $\eta$ and spatial fields $W,W_x,Z,Z_x\colon\mathbb R\to\mathbb R$, the corrected conjugated flux derivative is defined by
--   $$
--   \mathcal D_\eta(t,x)=b_1W_x(x)+(b_2+c-\eta b_1)W(x)+b_3Z_x(x)+(b_4-\eta b_3)Z(x).
--   $$
--   The correction is the zeroth-order contribution $c$ before multiplication by $-\chi$.
--
--   For the squared budget, set $K_\chi=1$ when $\chi\le 0$ and $K_\chi=(1/(1-\chi))^{1/\alpha}$ otherwise, and set $L=(|\chi|K_\chi^{m+\gamma}+K_\chi^{1+\alpha})/|\chi|^{1/6}$. For the common size parameter $M$, the coefficient bounds used in the budget are
--   $$
--   \begin{aligned}
--   C_1&=mM^{m+\gamma-1}, & C_3&=mM^{m-1}L, & C_4&=M^m,\\
--   C_2&=\max\bigl\{0,\max\{mLM^\gamma(m-1)M^{m-2},\,mM^{m+\gamma-1}\}\bigr\}.
--   \end{aligned}
--   $$
--   The two entries of the inner maximum use the wave slope bound $L$ for $m\ge 2$ and the absolute logarithmic derivative bound $1$ for $1<m<2$, respectively. The constant $C_2$ is calibrated to $|b_2|$ itself, without an additional power of $|\chi|$. The weighted elliptic resolvent factors for $Z_x$ and $Z$ are $R_1=\gamma^2M^{2(\gamma-1)}/(1-\eta^2)$ and $R_0=\gamma^2M^{2(\gamma-1)}/(1-\eta)^2$, respectively. In terms of the squared weighted population energies $E_W$ and $E_{W_x}$, the static budget is
--   $$
--   \mathcal S=4\Bigl[C_1^2E_{W_x}+\bigl(C_2+(2m+\gamma)M^{m+\gamma-1}+|\eta|C_1\bigr)^2E_W+C_3^2R_1E_W+\bigl(C_4+|\eta|C_3\bigr)^2R_0E_W\Bigr].
--   $$
--
--   The flux expansion isolates the contributions of the two weighted fields and their first spatial derivatives, including the zeroth-order terms introduced by conjugation. The budget specifies the quantity used to control the squared weighted flux derivative using only the population's weighted $H^1$ energies, with the chemical contributions represented by the elliptic resolvent factors.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFluxDerivative.lean, lines 21-311, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The corrected conjugated derivative of the chemotactic flux difference,
written as four bounded coefficients multiplying `Wx`, `W`, `Zx`, and `Z`.
-/
def weightedFluxDerivativeExpanded
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ) (t x : ℝ) : ℝ :=
  fluxB1 p u v t x * Wx x +
    (fluxB2 p u v U t x +
        correctedChemZeroCoefficient p u v U t x -
          eta * fluxB1 p u v t x) * W x +
    fluxB3 p U x * Zx x +
    (fluxB4 p U x - eta * fluxB3 p U x) * Z x
/-- Explicit static square budget for the genuine weighted flux derivative
in terms of the population weighted `H1` energies. -/
def weightedFluxDerivativeH1SquareBound
    (p : CMParams) (M eta EW EWx : ℝ) : ℝ :=
  4 *
    (commonB1 p M ^ 2 * EWx +
      (commonB2 p M +
          (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
          |eta| * commonB1 p M) ^ 2 * EW +
      commonB3 p M ^ 2 *
        (weightedResolverVxFactor p M eta * EW) +
      (commonB4 p M + |eta| * commonB3 p M) ^ 2 *
        (weightedResolverVFactor p M eta * EW))
end Chemotaxis.Paper1
end
end


