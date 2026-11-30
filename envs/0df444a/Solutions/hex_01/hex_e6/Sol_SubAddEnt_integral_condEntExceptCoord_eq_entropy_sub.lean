-- Prove2me | solution 1 for SubAddEnt.integral_condEntExceptCoord_eq_entropy_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:38.436536+00:00
-- url     : https://prove2.me/submissions/3fcafb6a-0ef1-4f56-bb6e-52aa4aff0396

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_d6.hex_1d.Thm_SubAddEnt_entropy_decomposition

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
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ =
    LogSobolev.entropy μˢ f -
    LogSobolev.entropy μˢ (condExpExceptCoord (μs := μs) i f) := by
  have h := entropy_decomposition i f hf_int hf_log_int hEf_log_int
  linarith
end SubAddEnt
