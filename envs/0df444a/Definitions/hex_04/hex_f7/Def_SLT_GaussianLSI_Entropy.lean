-- Prove2me | Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
-- name    : SLT_GaussianLSI_Entropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:53:58.231576+00:00
-- url     : https://prove2.me/theorems/04f7d99a-1771-5197-a4ca-a91700ced05c
-- title:
--   Entropy
-- statement:
--   Definitions and structural lemmas for Entropy, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def entropy (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, f ω * log (f ω) ∂μ - (∫ ω, f ω ∂μ) * log (∫ ω, f ω ∂μ)
notation "Ent[" f "; " μ "]" => entropy μ f
def entropySquare (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  entropy μ (fun ω => (f ω)^2)
end LogSobolev
end


