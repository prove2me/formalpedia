-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:26.933571+00:00
-- url     : https://prove2.me/submissions/123eb771-9468-4b3c-ae71-45762d66234c

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_31.hex_4f.Thm_SubAddEnt_map_select_coords_prod_pi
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
    (hf_int : Integrable f μˢ) :
    Integrable (condExpFirstK (μs := μs) k f) μˢ := by
  unfold condExpFirstK
  -- The substitution map φ : μˢ × μˢ → μˢ that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  -- φ is measurable
  have hφ_meas : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval
  -- Key: φ is measure-preserving from μˢ.prod μˢ to μˢ
  have hφ_mp : MeasurePreserving φ (μˢ.prod μˢ) μˢ := ⟨hφ_meas, map_select_coords_prod_pi k⟩
  -- f ∘ φ is integrable on μˢ.prod μˢ because f is integrable on μˢ
  have hcomp_int : Integrable (f ∘ φ) (μˢ.prod μˢ) :=
    hφ_mp.integrable_comp_of_integrable hf_int
  -- Now use Fubini: x ↦ ∫ f(φ(x, y)) dμˢ(y) is integrable on μˢ
  exact hcomp_int.integral_prod_left
end SubAddEnt
