-- Prove2me | Definitions.hex_55.hex_0a.Def_Chemotaxis_Paper3_IntervalDomainTheorem21CorrectedPersistence
-- name    : Chemotaxis_Paper3_IntervalDomainTheorem21CorrectedPersistence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:55.236404+00:00
-- url     : https://prove2.me/theorems/550a6642-6954-5c0f-b5a3-69fabf6ce621
-- title:
--   Corrected asymptotic lower bounds for a parabolic–elliptic chemotaxis system
-- statement:
--   Let $\Omega$ be a smooth bounded Neumann domain. Take $N\in\mathbb N$ with $N>0$, real parameters $\alpha,\gamma,m,\mu,\nu>0$, and $a,b,\beta\ge0$. The sensitivity $\chi_0$ is real, with further restrictions in the regimes below. Let $C_\Omega>0$ be the Gaussian lower-bound constant and let $U\colon\mathbb R\to\mathbb R$ be the supplied function for the eventual population bound.
--
--   Consider real-valued pairs $(u,v)$ that are classical on every time interval $(0,T)$ with $T>0$ and satisfy
--   $$
--   \begin{aligned}
--   \partial_t u &= \Delta u-\chi_0\mathcal D_{m,\beta}[u,v]+u(a-bu^\alpha) &&\text{in }\Omega,\\
--   0 &= \Delta v-\mu v+\nu u^\gamma &&\text{in }\Omega,\\
--   \partial_{\mathbf n}u &= \partial_{\mathbf n}v=0 &&\text{on }\partial\Omega,
--   \end{aligned}
--   $$
--   where $\mathcal D_{m,\beta}$ denotes the prescribed chemotactic divergence. At every positive time, require $u>0$ and $v\ge0$ pointwise on the closed domain. Require also that there exist $M\in\mathbb R$ and $t_0>0$ such that $\lVert u(t,\cdot)\rVert_\infty\le M$ for every $t\ge t_0$.
--
--   Write $L_w=\liminf_{t\to\infty}\inf_{x\in\Omega}w(t,x)$ for $w=u,v$. Set $\Theta(s)=s^s(1+s)^{-(1+s)}$ and $K_\beta=2(2\beta-1)/\max\{2,\gamma N\}$. The formulation combines four assertions. In the first three, the stated parameter restrictions precede universal quantification over the solution pair. In the fourth, the parameter restrictions precede universal quantification over $u_*>0$ and then over the solution pair.
--   $$
--   \begin{aligned}
--   &\text{If }m\ge1\text{ and either }a=b=0\text{ or }a>0\text{ and }b>0,\\
--   &\qquad \exists\,\delta>0\quad \delta\le L_u\quad\text{and}\quad (\nu/\mu)L_u^\gamma\le L_v.\\[4pt]
--   &\text{If }a,b,\chi_0>0,\quad m=1,\quad \beta\ge1,\quad
--     \chi_0<\frac{a}{\mu\Theta(\beta-1)},\\
--   &\qquad A\le L_u\quad\text{and}\quad (\nu/\mu)A^\gamma\le L_v,\qquad
--     A=\left(\frac{a-\chi_0\mu\Theta(\beta-1)}{b}\right)^{1/\alpha}.\\[4pt]
--   &\text{If }a,b,\chi_0>0,\quad m>1,\quad \beta\ge1,\\
--   &\qquad B\le L_u\quad\text{and}\quad (\nu/\mu)B^\gamma\le L_v,\qquad
--     B=\left(\min\left\{1,\frac{a}{b+\chi_0\mu\Theta(\beta-1)}\right\}\right)^{\max\{1/(m-1),\,1/\alpha\}}.\\[4pt]
--   &\text{If }a=b=0,\quad m=1,\quad \beta\ge1,\quad
--     0<\chi_0<\min\{K_\beta/2,\sqrt{K_\beta}\},\\
--   &\qquad \text{and }\int_\Omega u(t,x)\,dx=|\Omega|u_*\text{ for every }t>0,\\
--   &\qquad C_\Omega
--     \begin{cases}
--       u_*U(u_*)^{\gamma-1}, & \gamma\le1,\\
--       u_*^\gamma, & \gamma>1
--     \end{cases}
--     \le L_v.
--   \end{aligned}
--   $$
--
--   The conjunction collects conditional persistence estimates for existing solutions. Relative to the printed formulation, the first assertion limits persistence to the two stated reaction regimes, and the fourth imposes the prescribed mass along the entire positive-time orbit rather than on the time-zero profile. The second and third assertions give explicit population and signal lower bounds in their respective regimes.
-- source:
--   Chemotaxis/Paper3/IntervalDomainTheorem21CorrectedPersistence.lean, lines 23-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_44.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainPersistenceMinimalPhysicalMass
import Definitions.hex_97.hex_39.Def_Chemotaxis_Paper3_IntervalDomainPersistencePart1StatementObstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
noncomputable section
def Theorem_2_1_corrected
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p) : Prop :=
  Theorem_2_1_part1_corrected D p ∧
    Theorem_2_1_part2 D p ∧
    Theorem_2_1_part3 D p ∧
    Theorem_2_1_part4_physicalMass D p C
end
end Chemotaxis.Paper3
end


