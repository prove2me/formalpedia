-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.tv_fourier_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:44.653463+00:00
-- url     : https://prove2.me/submissions/f60f9fa8-bbf0-484a-a59a-88545a78f038

import Mathlib
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
open MeasureTheory FourierTransform SchwartzMap BrickworkPorterThomas.Convergence
open scoped ContDiff
namespace BPTPlanch
lemma innerₗ_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext x y; simp [real_inner_comm]
lemma mult_formula (h : ℝ → ℂ) (hi : Integrable h) (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    ∫ ξ, 𝓕 h ξ * ψ ξ = ∫ x, h x * 𝓕 ψ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi hψ
  rw [innerₗ_flip] at this
  simp only [smul_eq_mul] at this
  exact this
lemma plancherel_of_L1 (h : ℝ → ℂ) (hi : Integrable h) (h2 : MemLp (𝓕 h) 2) :
    MemLp h 2 ∧ eLpNorm h 2 volume = eLpNorm (𝓕 h) 2 volume := by
  set F2 : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp _
  set u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ F2
  have hF2 : (F2 : ℝ → ℂ) =ᵐ[volume] 𝓕 h := h2.coeFn_toLp
  have hpair : ∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x • (u : ℝ → ℂ) x = ∫ x, φ x • h x := by
    intro φ
    have e1 : ∫ x, φ x • (u : ℝ → ℂ) x = Lp.toTemperedDistribution u φ :=
      (Lp.toTemperedDistribution_apply u φ).symm
    rw [e1, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    have e2 : ∫ x, (𝓕⁻ φ) x • (F2 : ℝ → ℂ) x = ∫ ξ, 𝓕 h ξ * (𝓕⁻ φ) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hF2] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [e2, mult_formula h hi _ (𝓕⁻ φ).integrable]
    congr 1; funext x
    rw [← fourier_coe, FourierInvPair.fourier_fourierInv_eq, smul_eq_mul, mul_comm]
  have hae : (u : ℝ → ℂ) =ᵐ[volume] h := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
      hi.locallyIntegrable fun g hg hgs => ?_
    have hgc : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    have hgd : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have := hpair (hgc.toSchwartzMap hgd)
    simp only [smul_eq_mul] at this
    simp only [Complex.real_smul]
    exact this
  have hmem : MemLp h 2 := (Lp.memLp u).ae_eq hae
  refine ⟨hmem, ?_⟩
  have hn : ‖u‖ = ‖F2‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map F2
  rw [Lp.norm_def, Lp.norm_def] at hn
  rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hF2]
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
lemma density_set (f : ℝ → ℝ) (hf : IsDensity f) (s : Set ℝ) (hs : MeasurableSet s) :
    (densityLaw f s).toReal = ∫ x in s, f x := by
  unfold densityLaw
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1.integrableOn
    (Filter.Eventually.of_forall hf.2.1), ENNReal.toReal_ofReal
    (setIntegral_nonneg hs fun x _ => hf.2.1 x)]
lemma tv_le (f g : ℝ → ℝ) (hf : IsDensity f) (hg : IsDensity g) (J : Set ℝ) (hJ : MeasurableSet J)
    (δ : ℝ) (hfL : 1 - δ ≤ ∫ x in J, f x) (hgL : 1 - δ ≤ ∫ x in J, g x) :
    dTV f g ≤ (1 / 2) * (∫ x in J, |f x - g x|) + δ := by
  have hfi := hf.2.2.1
  have hgi := hg.2.2.1
  have hD : Integrable (fun x => f x - g x) := hfi.sub hgi
  have hDa : Integrable (fun x => |f x - g x|) := hD.abs
  unfold dTV FoundationsRL.DECLower.tvDist
  apply ciSup_le
  rintro ⟨s, hs⟩
  simp only
  rw [density_set f hf s hs, density_set g hg s hs, ← integral_sub hfi.integrableOn hgi.integrableOn]
  set a := ∫ x in s, (f x - g x)
  set b := ∫ x in sᶜ, (f x - g x)
  have hab : a + b = 0 := by
    rw [integral_add_compl hs hD, integral_sub hfi hgi, hf.2.2.2, hg.2.2.2, sub_self]
  have ha : |a| ≤ ∫ x in s, |f x - g x| := abs_integral_le_integral_abs
  have hb : |b| ≤ ∫ x in sᶜ, |f x - g x| := abs_integral_le_integral_abs
  have htot : (∫ x in s, |f x - g x|) + ∫ x in sᶜ, |f x - g x| = ∫ x, |f x - g x| :=
    integral_add_compl hs hDa
  have hJsplit : (∫ x in J, |f x - g x|) + ∫ x in Jᶜ, |f x - g x| = ∫ x, |f x - g x| :=
    integral_add_compl hJ hDa
  have hout : ∫ x in Jᶜ, |f x - g x| ≤ (∫ x in Jᶜ, f x) + ∫ x in Jᶜ, g x := by
    rw [← integral_add hfi.integrableOn hgi.integrableOn]
    refine setIntegral_mono hDa.integrableOn (hfi.add hgi).integrableOn fun x => ?_
    have := hf.2.1 x; have := hg.2.1 x
    rw [abs_le]; constructor <;> linarith
  have hfc : (∫ x in J, f x) + ∫ x in Jᶜ, f x = 1 := by rw [integral_add_compl hJ hfi, hf.2.2.2]
  have hgc : (∫ x in J, g x) + ∫ x in Jᶜ, g x = 1 := by rw [integral_add_compl hJ hgi, hg.2.2.2]
  have hba : b = -a := by linarith
  rw [hba, abs_neg] at hb
  linarith
end BPTPlanch
open BPTPlanch in
theorem solution (f g : ℝ → ℝ) (L δ : ℝ)
    (hf : IsDensity f) (hg : IsDensity g)
    (hfL : 1 - δ ≤ ∫ x in Set.Icc 0 L, f x) (hgL : 1 - δ ≤ ∫ x in Set.Icc 0 L, g x) :
    ENNReal.ofReal (dTV f g) ≤
      (ENNReal.ofReal (L / (8 * Real.pi)) *
          ∫⁻ t, ‖charDensity f t - charDensity g t‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal δ := by
  set J := Set.Icc (0 : ℝ) L
  have hJ : MeasurableSet J := measurableSet_Icc
  have htv := tv_le f g hf hg J hJ δ hfL hgL
  have hδ : 0 ≤ δ := by
    have : ∫ x in J, f x ≤ 1 := by
      rw [← hf.2.2.2]; exact setIntegral_le_integral hf.2.2.1 (Filter.Eventually.of_forall hf.2.1)
    linarith
  set X := ∫ x in J, |f x - g x|
  have hX0 : 0 ≤ X := setIntegral_nonneg hJ fun x _ => abs_nonneg _
  calc ENNReal.ofReal (dTV f g) ≤ ENNReal.ofReal ((1 / 2) * X + δ) := ENNReal.ofReal_le_ofReal htv
    _ = ENNReal.ofReal ((1 / 2) * X) + ENNReal.ofReal δ := ENNReal.ofReal_add (by positivity) hδ
    _ ≤ _ := by
      gcongr
      set h : ℝ → ℂ := fun x => ((f x - g x : ℝ) : ℂ)
      have hi : Integrable h := (hf.2.2.1.sub hg.2.2.1).ofReal
      set I := ∫⁻ t, ‖charDensity f t - charDensity g t‖ₑ ^ 2
      have hpi : 0 < Real.pi := Real.pi_pos
      set c : ℝ := -(2 * Real.pi)⁻¹
      have hc : c ≠ 0 := by simp [c, hpi.ne']
      have hΔ : ∀ t, charDensity f t - charDensity g t = 𝓕 h (c * t) := by
        intro t
        have hint : ∀ u : ℝ → ℝ, Integrable u →
            Integrable (fun x => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * (u x : ℂ)) := by
          intro u hu
          refine Integrable.bdd_mul (c := 1) hu.ofReal (by fun_prop) ?_
          exact Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I]
        unfold charDensity
        rw [← integral_sub (hint f hf.2.2.1) (hint g hg.2.2.1), Real.fourier_real_eq_integral_exp_smul]
        congr 1; funext v
        simp only [h, smul_eq_mul]
        have : -2 * Real.pi * v * (c * t) = t * v := by
          simp only [c]; field_simp
        rw [this]; push_cast; ring
      have hFc : Continuous (𝓕 h) :=
        VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
          continuous_inner hi
      set G : ℝ → ENNReal := fun ξ => ‖𝓕 h ξ‖ₑ ^ 2
      have hGm : Measurable G := by fun_prop
      have hI : I = ENNReal.ofReal (2 * Real.pi) * ∫⁻ ξ, G ξ := by
        have e1 : I = ∫⁻ t, G (c * t) := by
          simp only [I, G]; congr 1; funext t; rw [hΔ]
        rw [e1, ← lintegral_map hGm (measurable_const_mul c), Real.map_volume_mul_left hc,
          lintegral_smul_measure]
        congr 2
        simp only [c, inv_neg, inv_inv, abs_neg]
        rw [abs_of_pos (by positivity)]
      rcases le_or_gt L 0 with hL | hL
      · have hJ0 : volume J = 0 := by
          rcases hL.lt_or_eq with hlt | heq
          · show volume (Set.Icc 0 L) = 0
            rw [Set.Icc_eq_empty (by linarith)]; simp
          · show volume (Set.Icc 0 L) = 0
            rw [heq]; simp
        have : X = 0 := by simp only [X]; exact setIntegral_measure_zero _ hJ0
        rw [this, mul_zero, ENNReal.ofReal_zero]; exact bot_le
      rcases eq_or_ne I ⊤ with hItop | hIfin
      · rw [hItop, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity),
          ENNReal.top_rpow_of_pos (by norm_num)]
        exact le_top
      have h2pi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      have hGfin : ∫⁻ ξ, G ξ ≠ ⊤ := by
        intro htop; apply hIfin; rw [hI, htop, ENNReal.mul_top h2pi]
      have hsnorm : ∀ u : ℝ → ℂ, eLpNorm u 2 volume = (∫⁻ ξ, ‖u ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        intro u
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      have hmem : MemLp (𝓕 h) 2 := by
        refine ⟨hFc.aestronglyMeasurable, ?_⟩
        rw [hsnorm]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hGfin
      obtain ⟨_, hpl⟩ := plancherel_of_L1 h hi hmem
      have hX : ENNReal.ofReal X = eLpNorm h 1 (volume.restrict J) := by
        rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi.integrableOn]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [h]; rw [Complex.norm_real, Real.norm_eq_abs]
      have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict J) (f := h)
        (p := 1) (q := 2) (by norm_num) hi.aestronglyMeasurable.restrict
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at hH
      have hmono : eLpNorm h 2 (volume.restrict J) ≤ eLpNorm h 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hexp : (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) := by
        norm_num
      rw [hexp] at hH
      have hXle : ENNReal.ofReal X ≤ eLpNorm (𝓕 h) 2 volume * ENNReal.ofReal L ^ (1 / 2 : ℝ) := by
        rw [hX, ← hpl]; exact hH.trans (by gcongr)
      rw [hsnorm] at hXle
      have hGeq : ∫⁻ ξ, G ξ = ENNReal.ofReal ((2 * Real.pi)⁻¹) * I := by
        rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
      have ha : ENNReal.ofReal (1 / 4) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
        congr 1
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hR : ENNReal.ofReal (L / (8 * Real.pi)) * I =
          ENNReal.ofReal (1 / 4) * (∫⁻ ξ, G ξ) * ENNReal.ofReal L := by
        rw [hGeq, show ENNReal.ofReal (L / (8 * Real.pi)) =
            ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal L by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring]
        ring
      calc ENNReal.ofReal (1 / 2 * X) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal X :=
            ENNReal.ofReal_mul (by norm_num)
        _ ≤ ENNReal.ofReal (1 / 2) *
              ((∫⁻ ξ, G ξ) ^ (1 / 2 : ℝ) * ENNReal.ofReal L ^ (1 / 2 : ℝ)) := by gcongr
        _ = (ENNReal.ofReal (1 / 4) * (∫⁻ ξ, G ξ) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ha]
            ring
        _ = _ := by rw [hR]
