-- Prove2me | solution 1 for ParallelLpSCO.EpochDA.lemma_1
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:04:23.500066+00:00
-- url     : https://prove2.me/submissions/782f60b2-4590-4e1b-845f-a26e56b8c6ad

import Mathlib
import Definitions.hex_22.hex_e3.Def_ParallelLpSCO_EpochDA_Basics

open MeasureTheory ParallelLpSCO.EpochDA

noncomputable def halfI : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

noncomputable def sgnU (u : unitInterval) : ℝ :=
  (Set.Iic halfI).indicator 1 u - (Set.Ioi halfI).indicator 1 u

lemma sgnU_abs (u : unitInterval) : |sgnU u| = 1 := by
  unfold sgnU
  by_cases h : u ≤ halfI
  · have : ¬ halfI < u := not_lt.mpr h
    simp [Set.indicator, h, this]
  · have h' : halfI < u := lt_of_not_ge h
    simp [Set.indicator, h, h']

lemma sgnU_meas : Measurable sgnU := by
  unfold sgnU
  exact (measurable_one.indicator measurableSet_Iic).sub (measurable_one.indicator measurableSet_Ioi)

lemma sgnU_int : Integrable sgnU := by
  refine Integrable.mono' (integrable_const (1:ℝ)) sgnU_meas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs, sgnU_abs]

lemma sgnU_integral : ∫ u, sgnU u = 0 := by
  unfold sgnU
  rw [integral_sub, integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Ioi]
  · simp [Measure.real, halfI]; norm_num
  · exact (integrable_const (1:ℝ)).indicator measurableSet_Iic
  · exact (integrable_const (1:ℝ)).indicator measurableSet_Ioi

lemma gamma_pos (x : Vec 1) : 0 < gamma 2 1 x := by
  unfold gamma ggDensity ggNormalizer
  apply mul_pos _ (Real.exp_pos _)
  apply inv_pos.mpr
  have h1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 + 1/2 by norm_num)
  have h2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 + ((1:ℕ):ℝ)/2 by norm_num)
  have h3 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 + ((1:ℕ):ℝ)/2 by norm_num)
  positivity

lemma gamma_neg (x : Vec 1) : gamma 2 1 (-x) = gamma 2 1 x := by
  simp [gamma, ggDensity, ParallelLpSCO.EpochDA.lpNorm]

lemma gamma_meas : Measurable (gamma (d := 1) 2 1) := by
  unfold gamma ggDensity ParallelLpSCO.EpochDA.lpNorm
  fun_prop

noncomputable def gBad : Oracle 1 := fun z u => (gamma 2 1 z)⁻¹ • (fun _ : Fin 1 => sgnU u)

lemma vol_top : volume (Set.univ : Set (Vec 1)) = ⊤ := by
  simp [volume_pi]

lemma norm_gBad (ξ : Vec 1) (u : unitInterval) :
    ‖pgreg 2 1 (0 : Vec 1) 0 ξ (gBad (0 + ξ) u)‖ = (gamma 2 1 ξ)⁻¹ := by
  have hpos := gamma_pos ξ
  have hneg : gamma 2 1 ((0 : Vec 1) - 0 - ξ) = gamma 2 1 ξ := by
    rw [sub_self, zero_sub, gamma_neg]
  simp only [pgreg, gBad, zero_add, hneg, div_self hpos.ne', one_smul, norm_smul]
  rw [pi_norm_const]
  simp [sgnU_abs, hpos.le]

theorem solution : ¬ (∀ (p : ℝ) (hp : 2 ≤ p) (d : ℕ) (f : Vec d → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (g : Oracle d) (hgm : Measurable (Function.uncurry g)) (hgi : ∀ z, Integrable (g z))
    (hg : ∀ z, IsSubgrad f z (∫ u, g z u))
    (ρ : ℝ) (hρ : 0 < ρ) (xbar x : Vec d),
    let μ : Measure (Vec d × unitInterval) := (ggLaw d p ρ).prod (volume : Measure unitInterval)
    let est : Vec d × unitInterval → Vec d := fun ξu => pgreg p ρ xbar x ξu.1 (g (xbar + ξu.1) ξu.2)
    (Integrable est μ ∧
      HasFDerivAt (fHat p ρ f)
        (∑ i, (∫ ξu, est ξu ∂μ) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
        x) ∧
    (∀ G : ℝ, 0 ≤ G → (∀ z, qMoment p g z ≤ ENNReal.ofReal (G ^ conjExp p)) →
      x ∈ lpBall p xbar ρ →
      ∫⁻ ξu, ENNReal.ofReal (ParallelLpSCO.EpochDA.lpNorm (conjExp p) (est ξu) ^ conjExp p) ∂μ ≤
        ENNReal.ofReal (3 * G ^ conjExp p))) := by
  intro H
  have hgm : Measurable (Function.uncurry gBad) := by
    unfold gBad
    exact Measurable.smul (f := fun zu : Vec 1 × unitInterval => (gamma 2 1 zu.1)⁻¹)
      (g := fun zu : Vec 1 × unitInterval => fun _ : Fin 1 => sgnU zu.2)
      (gamma_meas.comp measurable_fst).inv (measurable_pi_lambda _ fun _ => sgnU_meas.comp measurable_snd)
  have hgi : ∀ z, Integrable (gBad z) := by
    intro z
    unfold gBad
    have := (show Integrable (fun u : unitInterval => fun _ : Fin 1 => sgnU u) from
      Integrable.of_eval fun _ => sgnU_int).smul ((gamma 2 1 z)⁻¹)
    exact this
  have hg : ∀ z, IsSubgrad (fun _ : Vec 1 => (0:ℝ)) z (∫ u, gBad z u) := by
    intro z
    have : (∫ u, gBad z u) = 0 := by
      unfold gBad
      rw [integral_smul]
      have : (∫ u, (fun _ : Fin 1 => sgnU u)) = 0 := by
        have e : (fun u : unitInterval => (fun _ : Fin 1 => sgnU u)) =
            fun u => sgnU u • (fun _ : Fin 1 => (1:ℝ)) := by
          funext u i; simp
        rw [e, integral_smul_const, sgnU_integral, zero_smul]
      rw [this, smul_zero]
    refine ⟨Set.mem_univ _, fun b _ => ?_⟩
    simp [this]
  have h := (H 2 le_rfl 1 (fun _ => 0) (convexOn_const 0 convex_univ) gBad hgm hgi hg 1 one_pos 0 0).1.1
  have h2 := h.integral_norm_prod_left
  simp only [norm_gBad, integral_const, smul_eq_mul, probReal_univ, one_mul] at h2
  -- h2 : Integrable (fun ξ => (gamma 2 1 ξ)⁻¹) (ggLaw 1 2 1)
  unfold ggLaw at h2
  rw [integrable_withDensity_iff (gamma_meas.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
  have h3 : Integrable (fun _ : Vec 1 => (1:ℝ)) volume := by
    refine h2.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (gamma_pos ξ).le, inv_mul_cancel₀ (gamma_pos ξ).ne']
  rw [integrable_const_iff] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · exact absurd vol_top (measure_ne_top _ _)
