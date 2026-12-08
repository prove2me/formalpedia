-- Prove2me | solution 1 for Noba2018.Periodic.inverseMomentTransferFromMass
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:43:53.562008+00:00
-- url     : https://prove2.me/submissions/2c7b2ed4-5513-423c-a35f-a28ab15cc3d5

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν)
    (hM : ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂ν) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), t⁻¹ ∂ν := by
  -- Almost everywhere on `Ioi 0`, the point lies in `Ioi 0`.
  have hμae : ∀ᵐ t ∂(μ.restrict (Ioi 0)), t ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hνae : ∀ᵐ t ∂(ν.restrict (Ioi 0)), t ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  -- The shifted integrand is measurable.
  have hmeas_shift : ∀ s : ℝ, Measurable (fun t : ℝ => (s + t)⁻¹) :=
    fun s => (measurable_const.add measurable_id).inv
  have hmeas_inv : Measurable (fun t : ℝ => t⁻¹) := measurable_id.inv
  -- The shifted lintegral is finite for every finite measure and every `s > 0`:
  -- on `Ioi 0` one has `(s + t)⁻¹ ≤ s⁻¹`.
  have hfin_shift : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (s : ℝ), 0 < s →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ρ) ≠ ⊤ := by
    intro ρ _ s hs
    have hle : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ρ)
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (s⁻¹) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := ρ)] with t ht
      apply ENNReal.ofReal_le_ofReal
      have ht0 : (0 : ℝ) < t := ht
      exact inv_anti₀ hs (by linarith)
    have hconst : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (s⁻¹) ∂ρ)
        = ENNReal.ofReal (s⁻¹) * (ρ.restrict (Ioi 0)) univ := lintegral_const _
    exact ne_top_of_le_ne_top (hconst ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle
  -- Equality of the Bochner integrals lifts to equality of the lintegrals.
  have hshift : ∀ s : ℝ, 0 < s →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂μ)
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ν := by
    intro s hs
    have hμnn : 0 ≤ᵐ[μ.restrict (Ioi 0)] (fun t : ℝ => (s + t)⁻¹) :=
      hμae.mono fun t ht => inv_nonneg.mpr (by have ht0 : (0 : ℝ) < t := ht; linarith)
    have hνnn : 0 ≤ᵐ[ν.restrict (Ioi 0)] (fun t : ℝ => (s + t)⁻¹) :=
      hνae.mono fun t ht => inv_nonneg.mpr (by have ht0 : (0 : ℝ) < t := ht; linarith)
    have eμ : (∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂μ)
        = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hμnn (hmeas_shift s).aestronglyMeasurable
    have eν : (∫ t in Ioi (0 : ℝ), (s + t)⁻¹ ∂ν)
        = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae hνnn (hmeas_shift s).aestronglyMeasurable
    have hto : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂μ).toReal
        = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ν).toReal := by
      rw [← eμ, ← eν]; exact hM s hs
    calc (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂μ)
        = ENNReal.ofReal ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂μ).toReal) :=
          (ENNReal.ofReal_toReal (hfin_shift μ s hs)).symm
      _ = ENNReal.ofReal ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ν).toReal) := by
          rw [hto]
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((s + t)⁻¹) ∂ν :=
          ENNReal.ofReal_toReal (hfin_shift ν s hs)
  -- Monotone convergence as the shift `((n : ℝ) + 1)⁻¹` decreases to `0`.
  have htend : ∀ ρ : Measure ℝ,
      Tendsto (fun n : ℕ => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((((n : ℝ) + 1)⁻¹ + t)⁻¹) ∂ρ)
        atTop (𝓝 (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂ρ)) := by
    intro ρ
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact (hmeas_shift _).ennreal_ofReal.aemeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := ρ)] with t ht n m hnm
      have ht0 : 0 < t := ht
      have hcast : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
      have hle : (((m : ℝ) + 1)⁻¹) ≤ ((n : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hcast
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ + t :=
        add_pos (inv_pos.mpr (by positivity)) ht0
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hpos (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := ρ)] with t ht
      have ht0 : 0 < t := ht
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ + t) atTop (𝓝 (0 + t)) :=
        h1.add_const t
      have h3 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ + t)⁻¹) atTop (𝓝 (t⁻¹)) := by
        have := h2.inv₀ (by simpa using ht0.ne')
        simpa using this
      exact (ENNReal.continuous_ofReal.tendsto _).comp h3
  -- The limiting lintegrals for `μ` and `ν` agree, by uniqueness of limits.
  have hseq : (fun n : ℕ => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((((n : ℝ) + 1)⁻¹ + t)⁻¹) ∂μ)
      = (fun n : ℕ => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((((n : ℝ) + 1)⁻¹ + t)⁻¹) ∂ν) :=
    funext fun n => hshift _ (by positivity)
  have hlim_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂μ)
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂ν :=
    tendsto_nhds_unique (htend μ) (hseq ▸ htend ν)
  -- Integrability for `ν` makes its limiting lintegral finite.
  have hνfin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂ν) ≠ ⊤ := by
    have heq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂ν)
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖t⁻¹‖ ∂ν :=
      lintegral_congr_ae (hνae.mono fun t ht => by
        show ENNReal.ofReal (t⁻¹) = ENNReal.ofReal ‖t⁻¹‖
        rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)])
    rw [heq]
    exact ne_of_lt ((hasFiniteIntegral_iff_norm _).mp hI.2)
  have hμfin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂μ) ≠ ⊤ := hlim_eq ▸ hνfin
  -- Hence `t⁻¹` is integrable with respect to `μ` on `Ioi 0`.
  have hμint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ := by
    refine ⟨hmeas_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖t⁻¹‖ ∂μ)
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂μ :=
      lintegral_congr_ae (hμae.mono fun t ht => by
        show ENNReal.ofReal ‖t⁻¹‖ = ENNReal.ofReal (t⁻¹)
        rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)])
    rw [heq]
    exact lt_top_iff_ne_top.mpr hμfin
  -- Both Bochner integrals are the `toReal` of the common lintegral.
  have eμ : (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ)
      = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (hμae.mono fun t ht => inv_nonneg.mpr ht.le) hmeas_inv.aestronglyMeasurable
  have eν : (∫ t in Ioi (0 : ℝ), t⁻¹ ∂ν)
      = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (hνae.mono fun t ht => inv_nonneg.mpr ht.le) hmeas_inv.aestronglyMeasurable
  exact ⟨hμint, by rw [eμ, eν, hlim_eq]⟩
