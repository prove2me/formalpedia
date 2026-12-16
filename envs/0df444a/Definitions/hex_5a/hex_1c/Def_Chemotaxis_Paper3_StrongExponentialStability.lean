-- Prove2me | Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
-- name    : Chemotaxis_Paper3_StrongExponentialStability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:52.759653+00:00
-- url     : https://prove2.me/theorems/5a1c0e4a-2cc8-5dc5-9800-e286caed3316
-- title:
--   Strong Neumann spectral distance and an eventual estimate for weak data
-- statement:
--   For a real profile $w$ on the physical interval and a real constant equilibrium $u_*$, the collection defines $c_n$ as the $n$th cosine coefficient of $w-u_*$. For $\sigma\in\mathbb R$, membership in the spectral realization of $D((I-\Delta_N)^\sigma)$ is expressed by summability of the corresponding energy terms. If $\lambda_n$ denotes the $n$th eigenvalue of $-\Delta_N$ with Neumann boundary conditions, the distance is
--   $$
--   \left(\sum_{n=0}^{\infty}(1+\lambda_n)^{2\sigma}|c_n|^2\right)^{1/2}.
--   $$
--   The collection also names an eventual spectral semigroup estimate toward equilibrium without a mass restriction. It uses the supremum distance of the initial profile from equilibrium as its input, and its $C^1$ estimate begins only after a uniform positive smoothing time.
--
--   The summability condition makes the spectral distance meaningful as a strong norm, while the eventual estimate specifies how weak initial data are measured before stronger control is asserted.
-- source:
--   Chemotaxis/Paper3/StrongExponentialStability.lean, lines 23-55, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_23.hex_0f.Def_Chemotaxis_PDE_Interval_FractionalPowerSpace
import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Definitions.hex_dc.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainSectorial
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
/-- Cosine coefficient of the physical perturbation `w-uStar`. -/
def intervalDomainPerturbationCosineCoeff
    (uStar : ℝ) (w : intervalDomainPoint → ℝ) (n : ℕ) : ℂ :=
  (cosineCoeffs (fun x => intervalDomainLift w x - uStar) n : ℂ)
/-- Membership of the perturbation in the spectral Hilbert realization of
`X_2^sigma = D((I-Delta_N)^sigma)`. -/
def IntervalDomainX2SigmaPerturbation
    (sigma uStar : ℝ) (w : intervalDomainPoint → ℝ) : Prop :=
  Summable fun n : ℕ =>
    fractionalPowerEnergyTerm 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar w) n
/-- Strong spectral norm of the perturbation.  Consumers pair this real value
with `IntervalDomainX2SigmaPerturbation`; the membership hypothesis prevents
the usual `tsum`-of-a-nonsummable-series convention from being misread as a
finite norm. -/
def intervalDomainX2SigmaDistance
    (sigma uStar : ℝ) (w : intervalDomainPoint → ℝ) : ℝ :=
  Real.sqrt (∑' n : ℕ,
    fractionalPowerEnergyTerm 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar w) n)
/-- Stage B is the already repaired weak-data interface: the input gauge is
the concrete sup distance and the `C¹` estimate begins only after a uniform
positive smoothing time. -/
abbrev IntervalDomainWeakSupEventualSpectralSemigroupOrbitBound
    (p : CM2Params) : Prop :=
  IntervalDomainSpectralSemigroupOrbitBoundEventualEquilibriumWithoutMass p
    intervalDomainSectorialStabilityNorms
end
end Chemotaxis.Paper3
end


