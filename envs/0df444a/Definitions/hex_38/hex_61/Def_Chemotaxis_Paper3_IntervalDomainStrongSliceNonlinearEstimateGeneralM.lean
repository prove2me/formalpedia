-- Prove2me | Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:22.014282+00:00
-- url     : https://prove2.me/theorems/386190a4-c4f8-5dbe-ac3f-23eda534193c
-- title:
--   Local nonlinear radius and quadratic constant for general diffusion exponents
-- statement:
--   The definitions give a reduced local radius and a fixed quadratic bound for the full nonlinear term with general $m$. If $r_{\mathrm{loc}}$ is the original positivity and trace radius, $E$ is the $C^1$ envelope, and $P$ is the power scaling factor, the reduced radius is
--   $$
--   r_m=\min\left\{r_{\mathrm{loc}},\frac{1}{PE}\right\}.
--   $$
--   The quadratic constant incorporates the uniform signal estimate and the logistic Taylor estimate in the general-$m$ nonlinearity.
--
--   The reduced radius retains the positivity and trace constraints and restricts the $C^1$ size $M$ so that $PM\le1$. The quadratic constant supplies a single bound for the resulting local nonlinear estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongSliceNonlinearEstimateGeneralM.lean, lines 19-226, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a0.hex_28.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshotGeneralM
import Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
import Definitions.hex_32.hex_67.Def_Chemotaxis_Paper3_IntervalDomainUniformNemytskiiConstants
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful general-`m` local radius: the old positivity/trace radius is
retained, and the second factor enforces `P * M ≤ 1` for the power-scaled
Route-A strong radius. -/
def intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
    (p : CM2Params) (sigma uStar : ℝ) : ℝ :=
  min (intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar)
    (1 / (paper3FluxExpansionPowerFactor p uStar *
      intervalDomainX2SigmaC1Envelope sigma))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- One fixed effective general-`m` self-bound constant. -/
def intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  let Q := paper3FluxExpansionFullQuadraticConstantGeneralM
    p uStar vStar Csignal Klog
  (Q + 1) * paper3FluxExpansionPowerFactor p uStar *
    intervalDomainX2SigmaC1Envelope sigma ^ 2
end
end Chemotaxis.Paper3
end


