-- Prove2me | Definitions.hex_38.hex_ab.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBasinEntry
-- name    : Chemotaxis_Paper3_IntervalDomainMWeakSupBasinEntry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:20.655029+00:00
-- url     : https://prove2.me/theorems/38ab73dc-3152-5223-a85c-a9dff9b50942
-- title:
--   Explicit supremum-norm entry radius for the strong chemotaxis basin
-- statement:
--   The construction concerns a parabolic–elliptic chemotaxis system on the unit interval with homogeneous Neumann boundary conditions and a general power $m>0$ in the chemotactic flux. The real parameters satisfy $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with $\chi_0\in\mathbb R$. The spatial dimension parameter is a positive integer and is specialized here to one. The constant equilibrium satisfies $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. For the strong regularity exponent $\sigma$, set $\rho=(1+\sigma)/2$, $\theta=\sigma/\rho$, and $q=1-\theta$. If $H$ is the positive-time smoothing ceiling at order $\rho$ and $R$ is the strong bootstrap radius at order $\sigma$, the weak-data radius is defined by
--
--   $$
--   \delta=\min\left\{\frac{u_*}{16},\ \frac14,\ \frac18\left(\frac{R/2}{1+H^\theta}\right)^{1/q}\right\}.
--   $$
--
--   The smoothing and interpolation construction uses a positive window length $T$, a positive spectral gap $g$, and $3/4<\sigma<1$. The lower bound on $\sigma$ gives a finite first-derivative trace constant, and the upper bound gives $\sigma<\rho<1$ and $q>0$. With $D=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$, the coefficient of the singular time factor in the linear smoothing estimate at order $s$ is $C_s=[2s(g+D)/(e g)]^s$. The ceiling is $H=1+2C_\rho(T/4)^{-\rho}+B C_\rho[(g/2)^{-1}+(g/2)^{\rho-1}\Gamma(1-\rho)]$, where $B$ bounds the full nonlinear remainder in $L^2$ on the last half of the weak restart window. The other kernel mass used in the construction is $d^{s-1}\Gamma(1-s)$ for a singular power of order $s<1$ and exponential rate $d>0$.
--
--   The weak positive strip is $[c,M]=[u_*/2,3u_*/2]$. For a power of order $r>0$, the coefficient $L_r=r(c^{r-1}+M^{r-1})$ bounds its derivative there. The sensitivity is $s_\beta(z)=(1+z)^{-\beta}$ and the equilibrium flux coefficient is $q_*=u_*^m s_\beta(v_*)$. If $U_x$ bounds the mild density derivative at times at least $T/2$ within the window, and $G_0$ and $L_0$ bound the signal gradient and Laplacian, the flux derivative bound is $F=L_mU_xG_0+M^m L_0+\beta M^mG_0^2$. The mild density derivative bound combines the initial heat contribution, the chemotactic Duhamel contribution weighted by $|\chi_0|$, and the heat-gradient contribution of the reaction bounded by $M(a+bM^\alpha)$. Then $B=2\sqrt{2}[|\chi_0|(F+|q_*|S)+K_f]$, where $S$ bounds the linear and quadratic signal responses in value, gradient, and Laplacian, and $K_f$ is a logistic Taylor constant. The signal bounds use the square-sum norms of the Neumann resolvent weights $(\mu+\lambda_k)^{-1}$ and $k\pi/(\mu+\lambda_k)$, with $\lambda_k=k^2\pi^2$ for $k\ge 0$ and first nonzero eigenvalue $\pi^2$. In particular, $G_0$ is the gradient weight norm multiplied by $2\nu M^\gamma$, and $L_0$ is $\mu$ times the signal value bound plus $\nu M^\gamma$.
--
--   Let $V_\sigma$ and $J_\sigma$ denote the value and first-derivative trace constants from the fractional Neumann norm, and put $E=1+V_\sigma+J_\sigma$ and $P=\max\{1,L_m\}$. If $Q$ denotes the uniform quadratic $L^2$ coefficient for the full strong nonlinear remainder, combining the chemotactic flux bound weighted by $|\chi_0|$ with the logistic Taylor bound, the effective strong coefficient is $(Q+1)PE^2$. The radius $R$ is the minimum of $u_*/[2(1+V_\sigma)]$, $1/E$, $1/(PE)$, and $(1+8A)^{-1}$, where $A=C_\sigma(Q+1)PE^2(g/4)^{\sigma-1}\Gamma(1-\sigma)$. These restrictions preserve the positive strip, bound the common $C^1$ envelope, account for the value increment and chain-rule coefficient of $u^m$, and control the quadratic weighted convolution. The general-power construction uses the strip ceiling $M^m$ in the strong flux estimate rather than the ceiling for the case $m=1$.
--
--   The auxiliary facts are local estimates rather than additional definitions of the entry radius. For $u_*>0$, the derivative of $f(z)=z(a-bz^\alpha)$ at $z>0$ is $f'(z)=a-b(1+\alpha)z^\alpha$, and there exists $L>0$ such that $|f'(x)-f'(y)|\le L|x-y|$ for all $x,y\in[c,M]$. There also exists $K_e>0$ such that $|\nu(x^\gamma-u_*^\gamma-\gamma u_*^{\gamma-1}(x-u_*))|\le K_e|x-u_*|^2$ for every $x\in[c,M]$. At the stated equilibrium there exists $K_f>0$ such that $|f(x)+a\alpha(x-u_*)|\le K_f|x-u_*|^2$ for every $x\in[c,M]$.
--
--   The radius $\delta$ sets the initial supremum-norm smallness threshold used to place the smoothed perturbation within radius $R/2$ in the strong norm at the fixed smoothing time. The definition combines the weak positive-strip restrictions with interpolation between weak control and the higher-order ceiling $H$, leaving half of the strong radius available for the subsequent bootstrap.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakSupBasinEntry.lean, lines 22-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_ed.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowStrongSmoothing
import Definitions.hex_0b.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrapGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Explicit faithful general-`m` weak-data radius which enters half of the
strong bootstrap ball after the fixed smoothing time. -/
def paper3WeakSupBasinDeltaGeneralM
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  min (uStar / 16) (min (1 / 4)
    (((R / 2) / (1 + H ^ theta)) ^ (1 / q) / 8))
end
end Chemotaxis.Paper3
end


