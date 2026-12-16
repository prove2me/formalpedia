-- Prove2me | Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:42:57.090349+00:00
-- url     : https://prove2.me/theorems/cc416786-240b-58e0-b810-a0585ab2a5ec
-- title:
--   Physical forcing of the conjugated moving heat generator
-- statement:
--   For whole-line fields $u,v$ and reference profiles $U,V$, write $R_\alpha(z)=z(1-z^\alpha)$ for the reaction. The weighted physical forcing is defined by
--   $$
--   F_\eta(t,x)=e^{\eta x}\left[-\chi\left(\partial_x(u^m\partial_xv)(t,x)-\partial_x(U^mV')(x)\right)+R_\alpha(u(t,x))-R_\alpha(U(x))\right].
--   $$
--   The bundle also defines the unweighted physical forcing of the canonical fixed-point trajectory on $[0,T]$, with $M\ge0$ and $T\ge0$, in the frame moving at speed $c$ relative to a traveling-wave profile. With $Q_D$ the flux derivative square budget and $L_R(M)$ the reaction Lipschitz constant, the full square budget is
--   $$
--   Q_F=2\bigl(|\chi|^2Q_D+L_R(M)^2E_W\bigr),
--   $$
--   where $Q_D$ depends on $M$, $\eta$, and the weighted population energies $E_W$ and $E_{W_x}$.
--
--   The forcing definitions isolate the physical flux and reaction differences from the moving heat generator. The full square budget combines their contributions in terms of the weighted population energies.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingTrajectory.lean, lines 29-413, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_2e.Def_Chemotaxis_Paper1_WholeLineCauchyBUCDuhamel
import Definitions.hex_5f.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The physical forcing paired with the full conjugated moving-heat
generator. -/
def weightedGeneratorForcing
    (p : CMParams) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (eta * x) *
    (-p.χ *
        (deriv
            (fun y => (u t y) ^ p.m * deriv (v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x) +
      (reactionFun p.α (u t x) - reactionFun p.α (U x)))
/-- The unweighted physical forcing of the canonical fixed point, observed
in the frame moving at speed `c` and measured relative to a traveling-wave
profile. -/
def canonicalGeneratorForcingRaw
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (Uw Vw : ℝ → ℝ)
    (s x : ℝ) : ℝ :=
  -p.χ *
      (deriv (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
          (x + c * s) -
        deriv (fun y => Uw y ^ p.m * deriv Vw y) x) +
    (reactionFun p.α
        ((wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) -
      reactionFun p.α (Uw x))
/-- Explicit square bound for the full generator forcing in terms of the
weighted population `H1` energies. -/
def weightedGeneratorForcingH1SquareBound
    (p : CMParams) (M eta EW EWx : ℝ) : ℝ :=
  2 *
    (|p.χ| ^ 2 *
        weightedFluxDerivativeH1SquareBound p M eta EW EWx +
      reactionLip p.α M ^ 2 * EW)
end Chemotaxis.Paper1
end
end


