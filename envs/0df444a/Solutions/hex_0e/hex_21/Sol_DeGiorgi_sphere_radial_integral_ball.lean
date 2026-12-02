-- Prove2me | solution 1 for DeGiorgi.sphere_radial_integral_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:41:52.039165+00:00
-- url     : https://prove2.me/submissions/74696f1c-1ca8-440a-9461-e01ce1e0a008

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
section
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 400000 in
omit [NeZero d] in
private lemma indicator_integrable_on_sphere_prod
    {R : ℝ} {F : E → ℝ} (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    Integrable
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        (Metric.ball (0 : E) R).indicator F (p.2.1 • (p.1 : E)))
      ((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set σ := (volume : Measure E).toSphere
  set ρ := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  set G := (Metric.ball (0 : E) R).indicator F
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  have hcomp : ((fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) ∘ homeomorphUnitSphereProd E) = G ∘ Subtype.val := by
    funext ⟨z, hz⟩
    simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    show G (‖z‖ • (‖z‖⁻¹ • z)) = G z
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hz)),
      one_smul]
  rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  have hG_int : Integrable G volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hF
  exact hG_int.integrableOn
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    ∫ z in Metric.ball (0 : E) R, F z ∂volume =
    ∫ ω in Set.univ,
      (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)))
      ∂(volume : Measure E).toSphere := by
  set G : E → ℝ := (Metric.ball (0 : E) R).indicator F
  have hstep1 : ∫ z in Metric.ball (0 : E) R, F z ∂volume = ∫ z, G z ∂volume := by
    simp [G, integral_indicator measurableSet_ball]
  have hstep1' : ∫ z, G z ∂volume =
      ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl,
      restrict_compl_singleton]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  have hstep2 :
      ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        G (p.2.1 • (p.1 : E))
        ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    convert hmp.integral_comp hemb (fun p => G (p.2.1 • (p.1 : E))) using 1
    congr 1
    ext ⟨z, hz⟩
    simp [homeomorphUnitSphereProd, homeomorphSphereProd, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hz ⊢
    congr 1
    have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hG_simp : ∀ (ω : Metric.sphere (0 : E) 1) (r : Set.Ioi (0 : ℝ)),
      G (r.1 • (ω : E)) = if r.1 < R then F (r.1 • (ω : E)) else 0 := by
    intro ⟨ω, hω⟩ ⟨r, hr⟩
    simp only [G, Set.indicator, Metric.mem_ball, dist_zero_right]
    have hω_norm : ‖ω‖ = 1 := by simpa using hω
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hω_norm, mul_one]
  rw [hstep1, hstep1', hstep2]
  set σ := (volume : Measure E).toSphere
  set n := Module.finrank ℝ E - 1
  set ρ := Measure.volumeIoiPow n
  have hInteg : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
      G (p.2.1 • (p.1 : E))) (σ.prod ρ) :=
    indicator_integrable_on_sphere_prod hF
  have hFubini :
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        G (p.2.1 • (p.1 : E)) ∂σ.prod ρ =
      ∫ ω : Metric.sphere (0 : E) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (ω : E)) ∂ρ) ∂σ :=
    integral_prod
      (f := fun (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) =>
        G (p.2.1 • (p.1 : E)))
      hInteg
  rw [hFubini]
  rw [setIntegral_univ]
  congr 1
  ext ω
  simp only [ρ, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
    (by filter_upwards with ⟨r, hr⟩; exact ENNReal.ofReal_lt_top)]
  have h5b : ∫ r : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))
      ∂(Measure.comap Subtype.val volume) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ n • G (r • (ω : E)) ∂volume := by
    have : (fun (r : Set.Ioi (0 : ℝ)) =>
        (ENNReal.ofReal (r.1 ^ n)).toReal • G (r.1 • (ω : E))) =
        (fun (r : Set.Ioi (0 : ℝ)) => r.1 ^ n • G (r.1 • (ω : E))) := by
      ext ⟨r, hr⟩
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rw [this]
    exact integral_subtype_comap (α := ℝ) measurableSet_Ioi
      (fun r => r ^ n • G (r • (ω : E)))
  rw [h5b]
  have hfin : n = d - 1 := by simp [n]
  rw [show (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E))) =
    ∫ r in Set.Ioi (0 : ℝ),
      (Set.Ioo (0 : ℝ) R).indicator (fun r => r ^ (d - 1 : ℕ) • F (r • (ω : E))) r from by
    rw [setIntegral_indicator measurableSet_Ioo,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  rw [hfin]
  have hr_pos : 0 < r := hr
  simp only [Set.indicator, Set.mem_Ioo, hr_pos, true_and, smul_eq_mul]
  rw [hG_simp ω ⟨r, hr⟩]
  by_cases hlt : r < R
  · simp [hlt]
  · simp [hlt, mul_zero]
end DeGiorgi
