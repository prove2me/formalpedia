-- Prove2me | Definitions.hex_78.hex_ba.Def_Chemotaxis_Paper1_WavePositiveParameters
-- name    : Chemotaxis_Paper1_WavePositiveParameters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:59.853528+00:00
-- url     : https://prove2.me/theorems/78baf22c-9f3f-52ee-b9e6-d42ff9235fbb
-- title:
--   Scalar data for a local step with nonnegative chemotactic sensitivity
-- statement:
--   For given model parameters, wave speed $c$, and barrier parameter $D$, the collection specifies a resolvent parameter $\lambda$, a source radius $B$, and a derivative-bound parameter $\Lambda$. It requires $\lambda>0$, $B\ge0$, $\Lambda\ge0$, $\kappa(c)<r_+$, and $\kappa(c)<-r_-$, where $\kappa(c)$ is the wave decay rate and $r_+$ and $r_-$ are the positive and negative Green roots. With $\Delta(c,\lambda)$ the Green normalization and $M_\chi$ the sensitivity-dependent upper height, the defining relation is
--   $$
--   \Lambda=2\Delta(c,\lambda)^{-1}BM_\chi.
--   $$
--   The collection also requires a scalar smallness condition involving the lower-pinned logarithmic-slope coefficient. The excerpt ends before that condition is stated in full.
--
--   These data collect the scalar restrictions for the local Green step and its lower-pinned comparison. The definition does not assert that such data exist.
-- source:
--   Chemotaxis/Paper1/WavePositiveParameters.lean, lines 38-63, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1a.hex_f4.Def_Chemotaxis_Paper1_WaveBarrierEstimates
import Definitions.hex_b2.hex_c6.Def_Chemotaxis_Paper1_WaveLowerPinnedLogSlope
import Definitions.hex_31.hex_fe.Def_Chemotaxis_Paper1_WavePositiveStepComparison
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
structure Paper1PositiveLocalStepScalarData
    (p : CMParams) (c D : ℝ) : Type where
  lam : ℝ
  B : ℝ
  Λ : ℝ
  hlam : 0 < lam
  hrpκ : kappa c < greenRootPlus c lam
  hrmκ : kappa c < -greenRootMinus c lam
  hB : 0 ≤ B
  hΛ : Λ = 2 * (greenDelta c lam)⁻¹ * (B * MChi p)
  hΛ0 : 0 ≤ Λ
  pinnedStep_small :
    (1 / lam) * paperPositivePinnedStepCmono p (MChi p)
      (paperLowerPinnedStepLogSlopeCoeff c lam (kappa c)
        (positiveBranchTailCap p c) D (MChi p) B) < 1
  plateauStep_small :
    (1 / lam) * paperPositivePlateauStepCmono p (MChi p)
      (paperLowerPinnedStepLogSlopeCoeff c lam (kappa c)
        (positiveBranchTailCap p c) D (MChi p) B) < 1
  sourceScalar :
    |(-p.χ * p.m)| * (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ *
          greenWeightedMass1 c lam (kappa c) * B
      + (1 + |p.χ| * (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ
          + (MChi p) ^ p.α
          + |p.χ| * (MChi p) ^ (p.m + p.γ - 1))
      + lam ≤ B
end Chemotaxis.Paper1
end
end


