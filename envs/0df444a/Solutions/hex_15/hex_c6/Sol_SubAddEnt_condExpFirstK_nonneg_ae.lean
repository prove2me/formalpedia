-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_nonneg_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:18:38.459421+00:00
-- url     : https://prove2.me/submissions/7000e167-c7d2-409f-aa9b-d92238e43c9e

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
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    0 ≤ᵐ[μˢ] condExpFirstK (μs := μs) k f := by
  unfold condExpFirstK

  -- Define the substitution map for product
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def

  -- φ is measurable
  have hφ_meas : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval

  -- The map φ : μˢ × μˢ → μˢ is measure-preserving (mixes coordinates from x and y)
  have hφ_ae : ∀ᵐ (p : (Fin n → Ω) × (Fin n → Ω)) ∂(μˢ.prod μˢ), 0 ≤ f (φ p) := by
    -- Construct MeasurePreserving from our lemma
    have hφ_mp : MeasurePreserving φ (μˢ.prod μˢ) μˢ := ⟨hφ_meas, map_select_coords_prod_pi k⟩
    -- Use QuasiMeasurePreserving to transfer a.e. property
    exact hφ_mp.quasiMeasurePreserving.ae hf_nn

  -- Now use Fubini: for a.e. x, ∀ᵐ y, f(φ(x,y)) ≥ 0
  have h_fubini : ∀ᵐ x ∂μˢ, ∀ᵐ y ∂μˢ, 0 ≤ f (φ (x, y)) := by
    exact Measure.ae_ae_of_ae_prod hφ_ae
  filter_upwards [h_fubini] with x hx
  apply integral_nonneg_of_ae
  -- Goal: ∀ᵐ y ∂μˢ, 0 ≤ f (fun j => if j.val < k.val then x j else y j)
  change ∀ᵐ y ∂μˢ, 0 ≤ f (fun j : Fin n => if j.val < k.val then x j else y j)
  exact hx
end SubAddEnt
