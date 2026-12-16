-- Prove2me | Definitions.hex_0b.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrapGeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainStrongBootstrapGeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:00:44.585289+00:00
-- url     : https://prove2.me/theorems/0ba105e9-c2d2-53f0-8c30-7b9f6dcdb919
-- title:
--   Strong bootstrap radius for general diffusion exponents
-- statement:
--   The definition assigns a uniform strong radius on $[0,1]$ to a constant equilibrium, a fractional exponent, and a gap parameter in the model with general $m$. It uses the linearized smoothing constant and augments the denominator by one.
--
--   The radius is the common smallness scale used to preserve physical positivity and control the quadratic weighted time convolution without specializing to $m=1$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongBootstrapGeneralM.lean, lines 209-222, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A uniform radius on which both physical positivity and the quadratic
weighted convolution close.  The extra `+1` in the denominator makes the
smallness proof denominator-safe without case splits. -/
def intervalDomainStrongBootstrapRadiusGeneralM
    (p : CM2Params) (sigma uStar vStar gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let A :=
    unitIntervalLinearizedStrongSmoothingConstant
        p uStar vStar gap sigma *
      intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
        p sigma uStar vStar heq *
      reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  min (intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar)
    (1 / (8 * A + 1))
end
end Chemotaxis.Paper3
end


