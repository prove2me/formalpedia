-- Prove2me | Definitions.hex_5b.hex_55.Def_SLT_EfronStein
-- name    : SLT_EfronStein
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:53:27.042625+00:00
-- url     : https://prove2.me/theorems/5b558590-44bb-5fe8-a45f-5c984a062606
-- title:
--   Efron Stein
-- statement:
--   Definitions and structural lemmas for Efron Stein, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/EfronStein.lean

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
noncomputable def condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => ∫ y, f (Function.update x i y) ∂(μs i)
noncomputable def condExpFirstCoords (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (μ : Measure Ω) : (Fin k → Ω) → ℝ :=
  fun xk => ∫ y : Ω, f (fun i =>
    if h : i.val < k.val then xk ⟨i.val, h⟩ else y) ∂μ
section BasicProperties
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
end BasicProperties
section VarianceDecomposition
variable (f : (Fin n → Ω) → ℝ)
noncomputable def condVarExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => ∫ y, (f (Function.update x i y) - condExpExceptCoord (μs := μs) i f x)^2 ∂(μs i)
end VarianceDecomposition
section KeyInequality
noncomputable def condExpFirstK (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => ∫ y, f (fun j => if j.val < k.val then x j else y j) ∂μˢ
end KeyInequality
section Tensorization
end Tensorization
section MainTheorem
end MainTheorem


