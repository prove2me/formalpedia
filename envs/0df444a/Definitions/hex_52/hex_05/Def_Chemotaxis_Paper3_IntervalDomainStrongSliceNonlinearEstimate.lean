-- Prove2me | Definitions.hex_52.hex_05.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimate
-- name    : Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:40:17.964915+00:00
-- url     : https://prove2.me/theorems/52053e77-b0f7-5e23-a004-3d6e5a582df1
-- title:
--   Uniform quadratic constant for the nonlinear cosine coefficients
-- statement:
--   The definition combines uniform elliptic signal and logistic Taylor constants into a single trajectory-independent coefficient $K$ for the full nonlinear term on the strong positivity ball. The auxiliary theorem states that for a constant equilibrium $(u_*,v_*)$,
--   $$
--   K>0.
--   $$
--
--   The constant is used to bound the nonlinear cosine coefficients quadratically in the size of the perturbation on the strong positivity ball.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongSliceNonlinearEstimate.lean, lines 194-238, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_aa.hex_ca.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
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
/-- One trajectory-independent quadratic constant for the actual modal
nonlinearity on the strong positivity ball. -/
def intervalDomainX2SigmaUniformNemytskiiConstant
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  let Q := paper3FluxExpansionFullQuadraticConstant
    p uStar vStar Csignal Klog
  (Q + 1) * intervalDomainX2SigmaC1Envelope sigma ^ 2
theorem intervalDomainX2SigmaUniformNemytskiiConstant_pos
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    0 < intervalDomainX2SigmaUniformNemytskiiConstant
      p sigma uStar vStar heq := by
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hC : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hflux : 0 ≤ paper3FluxExpansionL2Constant
      p uStar vStar Csignal := by
    unfold paper3FluxExpansionL2Constant
    dsimp only
    have hU : 0 ≤ uStar + 1 := by linarith [heq.u_pos]
    have hCq : 0 ≤ 2 * p.β * Csignal :=
      mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
    have hK0 : 0 ≤
        |paper3SensitivityFactor p.β vStar| * Csignal +
          |paper3SensitivityFactor p.β vStar| * Csignal +
          (2 * p.β * Csignal) * (2 * Csignal) +
          (uStar + 1) * (2 * p.β * Csignal) * (2 * Csignal) := by
      positivity
    positivity
  have hQ : 0 ≤ paper3FluxExpansionFullQuadraticConstant
      p uStar vStar Csignal Klog := by
    unfold paper3FluxExpansionFullQuadraticConstant
    positivity
  unfold intervalDomainX2SigmaUniformNemytskiiConstant
  dsimp only
  exact mul_pos (by linarith)
    (sq_pos_of_pos (intervalDomainX2SigmaC1Envelope_pos sigma))
end
end Chemotaxis.Paper3
end


