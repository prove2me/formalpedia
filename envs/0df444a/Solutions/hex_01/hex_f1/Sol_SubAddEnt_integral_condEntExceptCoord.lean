-- Prove2me | solution 1 for SubAddEnt.integral_condEntExceptCoord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:51.48437+00:00
-- url     : https://prove2.me/submissions/ed298272-5aa9-4e4f-9a8d-150fc696e835

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable
import Theorems.hex_4d.hex_1c.Thm_SubAddEnt_integral_condExpExceptCoord_mul_log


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
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ =
    ∫ x, f x * log (f x) ∂μˢ - integralCondExpMulLog (μs := μs) i f := by
  unfold condEntExceptCoord integralCondExpMulLog
  rw [integral_sub]
  · -- Apply tower property to the first integral
    rw [integral_condExpExceptCoord_mul_log i f hf_log_int]
  · -- E^{(i)}[f log f] is integrable
    exact condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int
  · -- E^{(i)}[f] * log(E^{(i)}[f]) is integrable
    exact hEf_log_int
end SubAddEnt
