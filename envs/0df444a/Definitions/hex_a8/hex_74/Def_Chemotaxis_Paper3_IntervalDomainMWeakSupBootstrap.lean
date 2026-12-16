-- Prove2me | Definitions.hex_a8.hex_74.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBootstrap
-- name    : Chemotaxis_Paper3_IntervalDomainMWeakSupBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:47:55.036955+00:00
-- url     : https://prove2.me/theorems/a874d0e7-6818-52f7-9d15-20a3b48df993
-- title:
--   Fixed tube and restart data for the general $m$ chemotaxis problem on the unit interval
-- statement:
--   On $[0,1]$ with Neumann boundary conditions, the fixed tube about the reference level $u_*$ has lower endpoint $c=u_*/2$ and upper endpoint $M=3u_*/2$. The parameter set consists of a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu,\chi_0,a_0,b,\beta$, with $\alpha,\gamma,m,\mu,\nu>0$ and $a_0,b,\beta\ge 0$. The Neumann eigenvalues are $\lambda_k=k^2\pi^2$ for $k\ge 0$, with first nonzero eigenvalue $\pi^2$. Let $R$ and $G$ be the $\ell^2$ norms of the resolvent weights $1/(\mu+\lambda_k)$ and the gradient resolvent weights $k\pi/(\mu+\lambda_k)$, respectively. With $P_q=q(c^{q-1}+M^{q-1})$, the chemotactic flux Lipschitz constant $L$ on the tube and the short-window contraction coefficient $K$ are defined by
--   $$
--   \begin{aligned}
--   L &= 2\nu M^\gamma G P_m + 2\nu M^m G P_\gamma
--        + 4\beta\nu^2 M^{m+\gamma}GRP_\gamma,\\
--   K &= |\chi_0|\,\frac{2\sqrt{T}}{\sqrt{\pi}}\,L+TC_L.
--   \end{aligned}
--   $$
--   The factor $1/\sqrt{\pi}$ is the constant in the auxiliary Neumann heat gradient estimate $\|\partial_x S(t)f\|_\infty\le t^{-1/2}\|f\|_\infty/\sqrt{\pi}$ for $t>0$.
--
--   For an orbit $u$ on the unit interval and real $u_*,T,\delta$, the restart data specify a time $s$ with $0<s$, $s\le T/4$, and $s<T/2$. They also specify conjugate mild solution data for the same parameters with initial profile $u(s,\cdot)$, duration exactly $T$, and lower and upper bounds exactly $c$ and $M$. The mild trajectory $U$ is required to coincide with the classical restart trajectory of $u$ at $s$ for the window of duration $T$. For every $r$ with $0\le r\le T$ and every $x\in[0,1]$, it must satisfy $|U(r,x)-u_*|\le 4\delta$.
--
--   The tube endpoints fix the range used in the flux estimate, and the coefficient $K$ combines the time-integrated heat gradient contribution with the term $TC_L$. The restart data record the identification of the classical and conjugate mild trajectories on the prescribed window together with the pointwise deviation bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakSupBootstrap.lean, lines 27-221, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_f3.hex_96.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds
import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Fixed lower edge of the faithful general-`m` weak positive tube. -/
def intervalDomainMWeakSupConeFloor (uStar : ℝ) : ℝ := uStar / 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Fixed upper edge of the faithful general-`m` weak positive tube. -/
def intervalDomainMWeakSupConeCeiling (uStar : ℝ) : ℝ := 3 * uStar / 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The genuine general-`m` flux Lipschitz constant on the fixed tube. -/
def intervalDomainMWeakSupChemLipschitzConstant
    (p : CM2Params) (uStar : ℝ) : ℝ :=
  chemFluxMLipschitzConstant p
    (intervalDomainMWeakSupConeFloor uStar)
    (intervalDomainMWeakSupConeCeiling uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Short-window contraction coefficient for the faithful general-`m` B-form. -/
def intervalDomainMWeakSupContractionCoefficient
    (p : CM2Params) (uStar CL T : ℝ) : ℝ :=
  |p.χ₀| *
      (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
        intervalDomainMWeakSupChemLipschitzConstant p uStar) +
    T * CL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed positive restart window for a faithful general-`m` orbit. -/
structure IntervalDomainMWeakSupRestartWindowData
    (p : CM2Params) (uStar T delta : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) where
  a : ℝ
  a_pos : 0 < a
  a_le_quarter : a ≤ T / 4
  a_lt_half : a < T / 2
  mild : ConjugateMildSolutionDataM p (u a)
  mild_T : mild.T = T
  mild_M : mild.M = intervalDomainMWeakSupConeCeiling uStar
  mild_c : mild.c = intervalDomainMWeakSupConeFloor uStar
  mild_u : mild.u = classicalRestartTrajectoryM a T u
  close : ∀ r, 0 ≤ r → r ≤ T → ∀ x : intervalDomainPoint,
    |mild.u r x - uStar| ≤ 4 * delta
end
end Chemotaxis.Paper3
end


