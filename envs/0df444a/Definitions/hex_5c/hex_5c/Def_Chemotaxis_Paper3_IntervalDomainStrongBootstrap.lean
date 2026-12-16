-- Prove2me | Definitions.hex_5c.hex_5c.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrap
-- name    : Chemotaxis_Paper3_IntervalDomainStrongBootstrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:41.562362+00:00
-- url     : https://prove2.me/theorems/5c5c7415-bd89-51d9-af1c-653ba7c8e7aa
-- title:
--   Strong bootstrap radius on the unit interval
-- statement:
--   The definition assigns a uniform radius $R$ to a constant equilibrium $(u_*,v_*)$, a fractional exponent $\sigma$, and a gap parameter $\omega$. It uses a linear smoothing constant and a denominator augmented by one. The auxiliary positivity result states
--   $$
--   0<\omega,\quad 0<\sigma<1\quad\Longrightarrow\quad R>0.
--   $$
--
--   The radius sets a common smallness scale for preserving physical positivity and controlling the quadratic term in the weighted time convolution.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongBootstrap.lean, lines 234-277, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_52.hex_05.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimate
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
/-- A uniform radius on which both physical positivity and the quadratic
weighted convolution close.  The extra `+1` in the denominator makes the
smallness proof denominator-safe without case splits. -/
def intervalDomainStrongBootstrapRadius
    (p : CM2Params) (sigma uStar vStar gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let A :=
    unitIntervalLinearizedStrongSmoothingConstant
        p uStar vStar gap sigma *
      intervalDomainX2SigmaUniformNemytskiiConstant
        p sigma uStar vStar heq *
      reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  min (intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar)
    (1 / (8 * A + 1))
theorem intervalDomainStrongBootstrapRadius_pos
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    0 < intervalDomainStrongBootstrapRadius
      p sigma uStar vStar gap heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstant
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstant_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  unfold intervalDomainStrongBootstrapRadius
  dsimp only
  exact lt_min
    (intervalDomainX2SigmaLocalNemytskiiRadius_pos heq.u_pos)
    (one_div_pos.mpr (by nlinarith [hA]))
end
end Chemotaxis.Paper3
end


