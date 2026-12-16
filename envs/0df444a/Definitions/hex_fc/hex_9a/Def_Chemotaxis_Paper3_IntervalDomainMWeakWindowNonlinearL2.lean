-- Prove2me | Definitions.hex_fc.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowNonlinearL2
-- name    : Chemotaxis_Paper3_IntervalDomainMWeakWindowNonlinearL2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:10:08.18008+00:00
-- url     : https://prove2.me/theorems/fc9a8e73-79e7-53f9-9b60-8c6e25f86708
-- title:
--   Nonlinear $L^2$ remainder coefficient on a Neumann restart window
-- statement:
--   Consider parabolic–elliptic chemotaxis on the unit interval with homogeneous Neumann boundary conditions. The parameters satisfy $N\in\mathbb N$, $N>0$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\geq 0$, and $\chi_0\in\mathbb R$. The spatially homogeneous equilibrium satisfies $u_*>0$, $v_*\geq 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. The density neighborhood is the closed interval $I=[c,M]=[u_*/2,3u_*/2]$. For a weak restart window of length $T$, the fixed coefficient for its final half is defined by
--   $$
--   C=2\sqrt{2}\left[|\chi_0|\left(C_{\mathrm{flux}}(T/2)+|q_*|C_{\mathrm{sig}}\right)+K_{\mathrm{log}}\right],\qquad q_*=u_*^m(1+v_*)^{-\beta}.
--   $$
--   Here the sensitivity factor at signal value $z$ is $(1+z)^{-\beta}$, and the nonlinear spatial flux before multiplication by $\chi_0$ is $u^m(1+v)^{-\beta}\partial_xv$, where $-\partial_x^2v+\mu v=\nu u^\gamma$ with $\partial_xv=0$ at both endpoints. The unit-interval Neumann eigenvalues are $\lambda_k=k^2\pi^2$ for $k\in\mathbb N$, with first nonzero eigenvalue $\pi^2$. Let $W_0$ and $W_1$ be the $\ell^2$ norms of the resolvent and gradient multipliers $(\mu+\lambda_k)^{-1}$ and $k\pi/(\mu+\lambda_k)$, respectively. The signal value, gradient, and elliptic Laplacian bounds at density ceiling $M$ are $V=2\nu M^\gamma W_0$, $G=2\nu M^\gamma W_1$, and $J=\mu V+\nu M^\gamma$. With $A=M^m$ and $L_m=m(c^{m-1}+M^{m-1})$, the positive-time flux derivative coefficient is $C_{\mathrm{flux}}(\tau)=L_m C_u(\tau)G+AJ+A\beta G^2$.
--
--   The density derivative coefficient is $C_u(\tau)=\pi^{-1/2}\tau^{-1/2}M+|\chi_0|C_D(1/4,\tau)+2\pi^{-1/2}\sqrt{T}\,M(a+bM^\alpha)$. The factor $\pi^{-1/2}$ is the coefficient of $t^{-1/2}$ in the $L^\infty$ gradient bound for the Neumann heat semigroup at $t>0$. The differentiated chemotactic Duhamel coefficient is $C_D(\theta,\tau)=(5\sqrt{2}/2)(\tau/2)^{-1}AGT+2H_Q(\theta,\tau/2)C_\theta T^{\theta/2}/(\theta/2)$. The flux Hölder coefficient is $H_Q=L_m H_uG+AH_g+A\beta G^2$, where $H_u$ bounds the positive-time spatial Hölder seminorm of the mild density and $H_g$ is $2^{1-\theta}(2\nu M^\gamma)$ times the $\ell^2$ norm of the Neumann gradient Hölder weights. The weighted heat Hessian coefficient $C_\theta$ is the absolute Gaussian moment of order $\theta$ multiplied by $5\,8^{(\theta+1)/2}/(2\sqrt{4\pi})$. It multiplies $\sigma^{-1+\theta/2}$ in the weighted second-derivative mass bound.
--
--   The auxiliary Taylor facts distinguish the power source from the logistic reaction. For any real $r$ and any $u_*>0$, let $P_r(z)=z^r$ on positive arguments, with $P_r'(z)=rz^{r-1}$. Let $F(z)=z(a-bz^\alpha)$, whose derivative for $z>0$ is $F'(z)=a-b(1+\alpha)z^\alpha$. Each derivative $g=P_r'$ or $g=F'$ admits an $L>0$ such that for every $x\in I$ and every $y\in I$, $|g(x)-g(y)|\leq L|x-y|$. More generally, if a real function has derivative $f'$ at every point of a convex set $S\subseteq\mathbb R$ and $|f'(z)-f'(w)|\leq L|z-w|$ for every $z\in S$ and every $w\in S$ with $L\geq 0$, then for $x,y\in S$ its first-order remainder satisfies $|f(x)-f(y)-f'(y)(x-y)|\leq L|x-y|^2$. In particular, there is a $K>0$ such that for every $x\in I$, $|P_r(x)-P_r(u_*)-P_r'(u_*)(x-u_*)|\leq K|x-u_*|^2$. The elliptic Taylor constant $K_{\mathrm{ell}}>0$ bounds the same remainder for $r=\gamma$ after multiplication by $\nu$, uniformly for every $x\in I$. At the specified equilibrium, the logistic Taylor constant $K_{\mathrm{log}}>0$ satisfies $|F(x)+a\alpha(x-u_*)|\leq K_{\mathrm{log}}|x-u_*|^2$ for every $x\in I$.
--
--   The signal coefficient combines bounds for the linear signal response and the quadratic signal remainder. Set $D=|\nu\gamma u_*^{\gamma-1}|$, $A_i=2DW_i$, and $B_i=2K_{\mathrm{ell}}W_i$ for $i=0,1$. Then $C_{\mathrm{sig}}=1+A_0+A_1+(\mu A_0+D)+B_0+B_1+(\mu B_0+K_{\mathrm{ell}})$, with separate contributions for the values, gradients, and elliptic Laplacians of the two responses.
--
--   The coefficient $C$ packages the positive-time flux derivative bound, the signal response bounds weighted by the equilibrium flux multiplier, and the quadratic logistic bound into one coefficient for the full nonlinear $L^2$ remainder on the last half of the weak restart window.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakWindowNonlinearL2.lean, lines 22-34, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_b8.Def_Chemotaxis_Paper3_IntervalDomainLocalNemytskiiBounds
import Definitions.hex_e8.hex_8f.Def_Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
import Definitions.hex_a8.hex_74.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBootstrap
import Definitions.hex_32.hex_67.Def_Chemotaxis_Paper3_IntervalDomainUniformNemytskiiConstants
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Fixed coefficient bound for the full nonlinear remainder on the last half
of a weak restart window. -/
def paper3WeakWindowNonlinearL2ConstantGeneralM
    (p : CM2Params) (uStar vStar T : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let c := intervalDomainMWeakSupConeFloor uStar
  let M := intervalDomainMWeakSupConeCeiling uStar
  let Cflux := paper3ChemFluxMDerivPositiveTimeConstant p c M T (T / 2)
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let qlin := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let Kchem := |p.χ₀| * (Cflux + |qlin| * Csignal)
  let Klog := paper3UniformLogisticTaylorConstant p heq
  2 * Real.sqrt 2 * (Kchem + Klog)
end
end Chemotaxis.Paper3
end


