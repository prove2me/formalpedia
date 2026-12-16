-- Prove2me | Definitions.hex_ae.hex_ed.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowStrongSmoothing
-- name    : Chemotaxis_Paper3_IntervalDomainMWeakWindowStrongSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:28:58.900825+00:00
-- url     : https://prove2.me/theorems/aeed3820-4490-5039-abef-b00cc07db12d
-- title:
--   Strong norm smoothing ceiling for a weak restart window on the Neumann unit interval
-- statement:
--   On the unit interval with homogeneous Neumann boundary conditions, fix a spatially homogeneous equilibrium $(u_*,v_*)$ of the parabolic–elliptic chemotaxis system. Its defining conditions are $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$. The parameter family has a positive integer dimension parameter $N$, real parameters $\alpha,\gamma,m,\mu,\nu>0$, real parameters $a,b,\beta\ge0$ and a real chemotactic coefficient $\chi_0$ of unrestricted sign. The spatial domain here is one dimensional. For real time horizon $T$, gap parameter $g$ and smoothing exponent $\rho$, the ceiling is defined by
--
--   $$
--   \mathcal S=1+2C(T/4)^{-\rho}+B\,\mathcal M(C,\rho,g/2).
--   $$
--
--   Here $C=(\rho/[e\,g/(2(g+D))])^\rho$ is the full-mode linearized smoothing coefficient after separation of the singular time power, with $D=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$. The infinite-window kernel mass for a positive rate $\eta$ is represented by $\mathcal M(C,\theta,\eta)=C[\eta^{-1}+\eta^{\theta-1}\Gamma(1-\theta)]$. The nonlinear $L^2$ coefficient is $B=2\sqrt{2}[|\chi_0|(F+|q_*|S)+K_{\mathrm r}]$, where $q_*=u_*^m(1+v_*)^{-\beta}$, $F$ is the spatial derivative coefficient for the eliminated chemotactic flux at the cutoff $T/2$, $S$ controls the linear and quadratic elliptic responses, and $K_{\mathrm r}$ is a fixed logistic Taylor coefficient. The positive density interval is $I=[c,M]=[u_*/2,3u_*/2]$ and the signal sensitivity factor is $(1+v)^{-\beta}$.
--
--   The Neumann eigenvalues are $\lambda_k=k^2\pi^2$ for $k\ge0$, with first nonzero eigenvalue $\pi^2$. Let $W_0$ and $W_1$ be the $\ell^2$ norms of the sequences $(\mu+\lambda_k)^{-1}$ and $k\pi/(\mu+\lambda_k)$, respectively. For $d=|\nu\gamma u_*^{\gamma-1}|$ and a fixed elliptic Taylor coefficient $K_{\mathrm e}$, put $A_j=2dW_j$ and $E_j=2K_{\mathrm e}W_j$ for $j=0,1$. Then $S=1+A_0+A_1+(\mu A_0+d)+E_0+E_1+(\mu E_0+K_{\mathrm e})$. The value, gradient and Laplacian coefficients for the elliptic response on the density interval are $V=2\nu M^\gamma W_0$, $G=2\nu M^\gamma W_1$ and $J=\mu V+\nu M^\gamma$, respectively.
--
--   For the flux coefficient, set $A=M^m$ and $L_m=m(c^{m-1}+M^{m-1})$, using the power Lipschitz coefficient $q(c^{q-1}+M^{q-1})$ at $q=m$. At a positive-time cutoff $\tau$, the spatial derivative coefficient for the mild density is $U(\tau)=\pi^{-1/2}M\tau^{-1/2}+|\chi_0|D_{1/4}(\tau)+2\pi^{-1/2}\sqrt T\,M(a+bM^\alpha)$. The factor $\pi^{-1/2}$ is the $L^\infty$ heat gradient coefficient multiplying $t^{-1/2}$. The differentiated chemotactic Duhamel coefficient is $D_\theta(\tau)=(5\sqrt 2/2)(\tau/2)^{-1}AGT+2H_Q(\theta,\tau/2)C_\theta T^{\theta/2}/(\theta/2)$. Here $H_Q(\theta,s)=L_m H_u(\theta,s)G+A H_g(\theta)+A\beta G^2$, where $H_u$ is the mild density Hölder coefficient at cutoff $s$ and $H_g$ is the $\ell^2$ norm of the Neumann gradient Hölder weights multiplied by $2^{1-\theta}(2\nu M^\gamma)$. The weighted heat Hessian coefficient $C_\theta$ is $5\,8^{(\theta+1)/2}/(2\sqrt{4\pi})$ times the Gaussian absolute moment of order $\theta$ in the weighted second-derivative mass bound with time factor $t^{-1+\theta/2}$. With these definitions, $F=L_m U(T/2)G+AJ+A\beta G^2$.
--
--   The auxiliary Taylor facts specify the constants used in these definitions. For $R(z)=z(a-bz^\alpha)$ and $z>0$, its derivative is $R'(z)=a-b(1+\alpha)z^\alpha$. For each $u_*>0$ there is an $L>0$ such that $|R'(x)-R'(y)|\le L|x-y|$ for all $x,y\in I$. At an equilibrium there is a $K_{\mathrm r}>0$ such that $|R(x)+a\alpha(x-u_*)|\le K_{\mathrm r}|x-u_*|^2$ for every $x\in I$. For any real power $q$ and $u_*>0$ there is a $K>0$ such that $|x^q-u_*^q-qu_*^{q-1}(x-u_*)|\le K|x-u_*|^2$ for every $x\in I$. For the elliptic source, $K_{\mathrm e}>0$ bounds the remainder including its coefficient $\nu$, so $|\nu[x^\gamma-u_*^\gamma-\gamma u_*^{\gamma-1}(x-u_*)]|\le K_{\mathrm e}|x-u_*|^2$ for every $x\in I$. The general auxiliary Taylor estimate is that if a real function is differentiable at every point of a convex set $E\subseteq\mathbb R$ and its derivative is $L$-Lipschitz there with $L\ge0$, then $|f(x)-f(y)-f'(y)(x-y)|\le L|x-y|^2$ for all $x,y\in E$.
--
--   The definition fixes the strong norm ceiling used at the general-$m$ weak restart smoothing target. It combines the full-mode linear smoothing contribution evaluated at $T/4$ with the last-half nonlinear $L^2$ coefficient weighted by the restart kernel mass at rate $g/2$. It does not itself assert a strong norm bound for a solution.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakWindowStrongSmoothing.lean, lines 94-103, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_fc.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowNonlinearL2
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
/-- A fixed high-strong-norm ceiling at the faithful general-`m` weak-window
target. -/
def paper3WeakWindowStrongSmoothingBoundGeneralM
    (p : CM2Params) (uStar vStar T gap rho : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap rho
  let B := paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq
  1 + 2 * C * (T / 4) ^ (-rho) +
    B * restartedKernelMassPositive C rho (gap / 2)
end
end Chemotaxis.Paper3
end


