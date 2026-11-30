-- Prove2me | Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
-- name    : SLT_GaussianLSI_DualEntApp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:01:28.401073+00:00
-- url     : https://prove2.me/theorems/455119dd-d4b8-5802-9ad0-d53a771b5c36
-- title:
--   Dual Ent App
-- statement:
--   Definitions and structural lemmas for Dual Ent App, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
namespace LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
section ExtendedLog
def logExtendedReal (x : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal x)
end ExtendedLog
section IntegralYLogT
def integralYLogT (μ : Measure Ω) (Y T : Ω → ℝ) : EReal :=
  if ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω then
    ((∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) : ℝ)
  else ⊥
end IntegralYLogT
section DualitySetT
def dualEntropySetT (μ : Measure Ω) (Y : Ω → ℝ) : Set EReal :=
  {x | ∃ T : Ω → ℝ,
        Measurable T ∧
        (0 ≤ᵐ[μ] T) ∧
        Integrable T μ ∧
        (0 < ∫ ω, T ω ∂μ) ∧
        x = integralYLogT μ Y T}
end DualitySetT
section Correspondence
end Correspondence
section EReal_sSup
end EReal_sSup
section MainTheorem
end MainTheorem
end LogSobolev
end


