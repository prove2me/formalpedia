-- Prove2me | Definitions.hex_4b.hex_97.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeNormContinuityGeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainStrongTimeNormContinuityGeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:10:32.79514+00:00
-- url     : https://prove2.me/theorems/4b97d074-3027-5e5e-b5ab-95a227a58dc3
-- title:
--   Strong coefficient trajectory for a general chemotactic exponent
-- statement:
--   For a classical solution of the general-$m$ chemotaxis system on $[0,1]$ with homogeneous Neumann boundary conditions and positive lifespan $(0,T)$, fix $u_*\in\mathbb R$ and $\sigma<1$. The trajectory takes values in the space of square-summable cosine coefficients. With $\widehat f_n$ denoting the Neumann cosine coefficient of $f$, it is defined by
--   $$
--   A_\sigma(t)=\begin{cases}\bigl((1+(n\pi)^2)^\sigma\widehat{(u(t,\cdot)-u_*)}_n\bigr)_{n\geq0},&0<t<T,\\0,&t\notin(0,T).\end{cases}
--   $$
--
--   This definition encodes the strong fractional Neumann norm of the density perturbation on the positive lifespan. It makes no assertion about continuity at either endpoint in time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongTimeNormContinuityGeneralM.lean, lines 205-218, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_01.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceMembershipGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Complete strong coefficient trajectory for a faithful general-`m`
classical solution, extended by zero outside its positive lifespan. -/
def intervalDomainMStrongCoeffTrajectory
    (p : CM2Params) (T sigma uStar : ℝ)
    (hsigma1 : sigma < 1)
    (u v : ℝ → intervalDomainPoint → ℝ)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (t : ℝ) : CoeffL2 :=
  if ht : t ∈ Set.Ioo (0 : ℝ) T then
    weightedCoeffToLp 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar (u t))
      (intervalDomainMX2SigmaPerturbation_of_classical_positive
        hsol ht hsigma1.le)
  else 0
end
end Chemotaxis.Paper3
end


