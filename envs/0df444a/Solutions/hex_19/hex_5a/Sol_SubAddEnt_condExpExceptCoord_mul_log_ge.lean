-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_mul_log_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:35.065148+00:00
-- url     : https://prove2.me/submissions/022e0b8d-6559-49d7-b376-2cb863c94c22

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_6f.hex_7a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge_at

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn_slice : ∀ x, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i))
    (x : Fin n → Ω) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x :=
  condExpExceptCoord_mul_log_ge_at i f x (hf_nn_slice x) (hf_slice_int x) (hf_log_slice_int x)
end SubAddEnt
