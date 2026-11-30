-- Prove2me | Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
-- name    : SLT_GaussianLSI_SubAddEnt_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:14:07.51807+00:00
-- url     : https://prove2.me/theorems/060edd61-9b03-5d9e-a4bb-9294c8711ace
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Basic.lean

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
noncomputable def condEntExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x -
           condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x)
end SubAddEnt
end


