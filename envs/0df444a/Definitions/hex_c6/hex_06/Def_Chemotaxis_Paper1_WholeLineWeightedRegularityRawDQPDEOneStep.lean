-- Prove2me | Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:24:46.560371+00:00
-- url     : https://prove2.me/theorems/c606f798-d510-576b-bb1e-29407afb0b56
-- title:
--   One-step majorants and the wave population profile
-- statement:
--   Write $G$ for the cap growth bound at $(\eta,c,T)$ and set $a=2G\eta$ and $b=2G\,2/\sqrt{4\pi}$. Let $K_{F,Q}$ and $K_{F,W}$ denote the matched squared flux constants, and let $K_{R,Q}$ and $K_{R,W}$ denote their shifted reaction counterparts. The three scalar majorants are
--   $$
--   \begin{aligned}
--   H(q)&=\bigl[a+e^\eta(a+bq^{-1/2})\bigr]F,\\
--   B_F(\tau)&=(a+b\tau^{-1/2})\bigl(\sqrt{K_{F,Q}}X+\sqrt{K_{F,W}}F\bigr),\\
--   B_R&=2G\bigl(\sqrt{K_{R,Q}}X+\sqrt{K_{R,W}}F\bigr).
--   \end{aligned}
--   $$
--   The flux reference constant retains the increment $h$. The bundle also defines the bounded uniformly continuous realization of the whole-line population profile of a traveling wave satisfying the stipulated upper-tail bound and wave regularity, using the uniform population bound $M_\chi$.
--
--   These definitions separate the homogeneous, flux, and shifted reaction contributions to a one-step weighted estimate and provide the reference population profile in the same function space as the trajectory.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean, lines 24-452, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_71.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyBUC
import Definitions.hex_b8.hex_1b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
def rawDQHomogeneousMajorant
    (eta c T q F : ℝ) : ℝ :=
  ((2 * capMildGrowthBound eta c T * eta) +
      Real.exp eta *
        (2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              q ^ (-(1 / 2 : ℝ)))) * F
def rawDQFluxMajorant
    (p : CMParams) (M Brel DU eta c T h X F tau : ℝ) : ℝ :=
  (2 * capMildGrowthBound eta c T * eta +
      (2 * capMildGrowthBound eta c T *
        (2 / Real.sqrt (4 * Real.pi))) *
          tau ^ (-(1 / 2 : ℝ))) *
    (Real.sqrt (matchedFluxRawQSquareConstant p M eta) * X +
      Real.sqrt
        (matchedFluxRawWSquareConstant p M Brel DU eta h) * F)
def rawDQReactionMajorant
    (p : CMParams) (M DU eta c T X F : ℝ) : ℝ :=
  2 * capMildGrowthBound eta c T *
    (Real.sqrt (matchedShiftedReactionRawQSquareConstant p M) * X +
      Real.sqrt
        (matchedShiftedReactionRawWSquareConstant p M eta DU) * F)
/-- Canonical BUC realization of the traveling-wave population profile. -/
def wholeLineTravelingWavePopulationBUC
    (p : CMParams) {c : ℝ} {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw) : WholeLineBUC :=
  wholeLineBUCOfUniformBound Uw
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) (fun y => by
      rw [abs_of_pos (hbound.pos y)]
      exact hbound.le_MChi y)
end Chemotaxis.Paper1
end
end


