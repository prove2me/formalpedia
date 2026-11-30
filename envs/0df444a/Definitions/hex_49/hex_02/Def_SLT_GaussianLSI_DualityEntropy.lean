-- Prove2me | Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
-- name    : SLT_GaussianLSI_DualityEntropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:59:52.807997+00:00
-- url     : https://prove2.me/theorems/4902d42c-d7fb-50af-b966-9e3b677a7c75
-- title:
--   Duality Entropy
-- statement:
--   Definitions and structural lemmas for Duality Entropy, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def expIntegralEReal (μ : Measure Ω) (U : Ω → EReal) : ℝ≥0∞ :=
  ∫⁻ ω, (U ω).exp ∂μ
def optimalU (Y : Ω → ℝ) (mean : ℝ) : Ω → EReal :=
  fun ω => if 0 < Y ω then ((log (Y ω) - log mean) : ℝ) else ⊥
def optimalU_mul_Y_toReal (Y : Ω → ℝ) (mean : ℝ) (ω : Ω) : ℝ :=
  if 0 < Y ω then (log (Y ω) - log mean) * Y ω else 0
def expMeasure (μ : Measure Ω) (U : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (exp (U ω)))
def dualEntropySet (μ : Measure Ω) (Y : Ω → ℝ) : Set ℝ :=
  {x | ∃ U : Ω → EReal, Measurable U ∧
        expIntegralEReal μ U = 1 ∧
        -- The integral E[U * Y] is well-defined and equals x
        -- For simplicity, we require U to be real-valued a.e. where Y > 0
        (∃ u : Ω → ℝ, Measurable u ∧
          (∀ᵐ ω ∂μ, 0 < Y ω → U ω = (u ω : EReal)) ∧
          Integrable (fun ω => u ω * Y ω) μ ∧
          x = ∫ ω, u ω * Y ω ∂μ)}
def dualEntropySetReal (μ : Measure Ω) (Y : Ω → ℝ) : Set ℝ :=
  {x | ∃ U : Ω → ℝ, Measurable U ∧
        ∫ ω, exp (U ω) ∂μ = 1 ∧
        Integrable (fun ω => U ω * Y ω) μ ∧
        x = ∫ ω, U ω * Y ω ∂μ}
def expMeasureEReal (μ : Measure Ω) (U : Ω → EReal) : Measure Ω :=
  μ.withDensity (fun ω => (U ω).exp)
end LogSobolev
end


