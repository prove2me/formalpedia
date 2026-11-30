-- Prove2me | solution 1 for SubAddEnt.integral_condEntExceptCoord_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:21.408281+00:00
-- url     : https://prove2.me/submissions/a262860f-6d30-4315-ac48-f3179cdb7487

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_a9.hex_81.Thm_SubAddEnt_ae_nonneg_slice_of_ae_nonneg
import Theorems.hex_6f.hex_7a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge_at
import Theorems.hex_c8.hex_42.Thm_SubAddEnt_integrable_update_slice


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
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    0 ≤ ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by
  -- Get the slice hypotheses as a.e. statements
  have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
  have hint_ae := integrable_update_slice i f hf_int
  have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int
  -- Use integral_nonneg_of_ae with the a.e. bound from Jensen
  apply integral_nonneg_of_ae
  filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
  -- At this point x, we have the slice hypotheses for this specific x
  -- The conditional entropy at x is nonnegative by Jensen
  show 0 ≤ condEntExceptCoord (μs := μs) i f x
  simp only [condEntExceptCoord]
  have h := condExpExceptCoord_mul_log_ge_at i f x hnn hint hlogint
  linarith
end SubAddEnt
