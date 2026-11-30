-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:18:04.737956+00:00
-- url     : https://prove2.me/submissions/2aaf9c90-f38b-4b7d-9223-5cfe5664dc9a

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) :
    Measurable (condExpFirstK (μs := μs) k f) := by
  unfold condExpFirstK
  -- The substitution map φ : μˢ × μˢ → μˢ that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  -- φ is measurable
  have hφ_meas' : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval
  -- f ∘ φ is measurable
  have hcomp_meas : Measurable (f ∘ φ) := hf_meas.comp hφ_meas'
  -- StronglyMeasurable version for the integral result
  have hsm : StronglyMeasurable (Function.uncurry (fun x y => f (φ (x, y)))) := by
    apply Measurable.stronglyMeasurable
    exact hcomp_meas
  -- Use StronglyMeasurable.integral_prod_right
  exact (hsm.integral_prod_right).measurable
end SubAddEnt
