-- Prove2me | Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
-- name    : Chemotaxis_Paper3_IntervalDomainMSectorial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:57.451422+00:00
-- url     : https://prove2.me/theorems/af280c83-fef4-5ee4-8f38-d18af23bdef6
-- title:
--   Sectorial stability constants and distances for general $m$
-- statement:
--   For the general $m$ chemotaxis equation on the unit interval with Neumann boundary conditions, this collection defines the spectral stability constants and the two distances used to measure perturbations. The constants depend on the model parameters and the real inputs $M_0$, $\bar u$, and $v_{\mathrm{low}}$. The critical sensitivity is a function of the equilibrium density $u_*$ computed from the unit interval Neumann spectrum. The distances use the gauges
--   $$
--   C^1 \qquad\text{and}\qquad X_p^\sigma.
--   $$
--   The spectral formulas and the distances are unchanged when the nonlinear equation is replaced by its general $m$ form.
--
--   These definitions specify the spectral thresholds and perturbation measurements for the general $m$ stability analysis.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMSectorial.lean, lines 11-47, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_dc.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainSectorial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
/-- The unit-interval Paper 3 constants, packaged over the faithful
`intervalDomainM` model.  The spectral formulas are unchanged: only the
nonlinear bounded-domain equation carried by the domain package differs. -/
def intervalDomainMSectorialPaper3Constants
    (p : CM2Params) (M0 uBar vLower : ℝ) :
    Paper3Constants intervalDomainM p where
  chiCritical := fun uStar =>
    paperCriticalSensitivity unitIntervalNeumannSpectrum p uStar
      (p.ν / p.μ * uStar ^ p.γ)
  chiStrong1 := fun uStar =>
    chiStrong1Formula p uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong2 := fun uStar => chiStrong2Formula p uStar
  chiStrong3 := fun uStar =>
    chiStrong3Formula p M0 uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong4 := fun uStar => chiStrong4Formula p M0 uStar
  chiMinimal1 := fun uStar => chiMinimal1Formula p 1 uStar uBar vLower
  chiMinimal2 := fun _uStar => chiMinimal2Formula p uBar vLower
  eventualMinimalUBound := fun _uStar => uBar
  gaussianLowerConst := 1
  gaussianLowerConst_pos := by norm_num
/-- The concrete interval `C¹`/sup gauges, repackaged over the faithful
general-`m` domain.  Both interval domains have the same point, norm, and
gradient fields; their only difference is the chemotaxis equation. -/
def intervalDomainMSectorialStabilityNorms :
    StabilityNorms intervalDomainM where
  c1Distance := intervalDomainSectorialC1Distance
  xpSigmaDistance := intervalDomainSectorialXpSigmaDistance
end
end Chemotaxis.Paper3
end


