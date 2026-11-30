-- Prove2me | solution 1 for AvramDividend.Classical.ubv_levy_transition_right_generator_of_global_C2_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:50:23.928313+00:00
-- url     : https://prove2.me/submissions/bb29e7d4-1d92-469b-9e58-451cc4a7516b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_7e.hex_e2.Thm_AvramDividend_Classical_avram_locmoll_global_lipschitz_exponential_remainder
import Theorems.hex_2d.hex_20.Thm_AvramDividend_Classical_avram_locmoll_standing_exp_deficit_limit
import Theorems.hex_e9.hex_96.Thm_AvramDividend_Classical_avram_locmoll_weighted_dominated_continuous_test
import Theorems.hex_e7.hex_09.Thm_AvramDividend_Classical_avram_locmoll_quadratic_source_integrable
import Theorems.hex_61.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_quadratic_jump_integrable
import Theorems.hex_4a.hex_3d.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_smalltime
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_20.hex_c8.Thm_AvramDividend_Classical_levy_transition_exponential_right_generator
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Recover the generator by the weighted exponential remainder and envelope. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hUBV : ¬ X.BoundedVariation)
    (w : ℝ → ℝ) (hwC2 : ContDiff ℝ 2 w)
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ u v : ℝ, |w u - w v| ≤ L * |u - v|)
    (x : ℝ) (hgen : X.GeneratorIntegrable w x) :
    Tendsto
      (fun h : ℝ =>
        h⁻¹ * ((∫ ω, w (x + X.X (Real.toNNReal h) ω) ∂P) - w x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (X.generator w x)) := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨H,G,K,hK,hH,hG,hdom,hbound,hH1,hG1,hEq,hGEq⟩ :=
    avram_locmoll_global_lipschitz_exponential_remainder w hwC2 L hL hLip x
  obtain ⟨hDi,hDj,hpsi,hDlim⟩ := avram_locmoll_standing_exp_deficit_limit X hX
  let V (h : ℝ) (ω : Ω) := Real.exp (X.X h.toNNReal ω)
  let W (u : ℝ) := (u-1)^2
  let D (z : ℝ) := Real.exp z-1-z
  let J (F : ℝ → ℝ) := ∫ z in Iio (0 : ℝ), W (Real.exp z)*F (Real.exp z) ∂X.ν
  have hWi (h : ℝ) : Integrable (fun ω => W (V h ω)) P := by
    simpa [W,V] using avram_locmoll_quadratic_source_integrable X h.toNNReal 0 le_rfl
  have hWj : IntegrableOn (fun z => W (Real.exp z)) (Iio 0) X.ν := by
    simpa [W] using avram_locmoll_quadratic_jump_integrable X 0 le_rfl
  have hGi (h : ℝ) : Integrable (fun ω => W (V h ω)*G (V h ω)) P := by
    simp_rw [V,W,hGEq]
    exact ((hWi h).add (hDi _)).const_mul K
  have hGj : IntegrableOn (fun z => W (Real.exp z)*G (Real.exp z)) (Iio 0) X.ν := by
    simp_rw [W,hGEq]
    exact (hWj.add hDj).const_mul K
  have hWlim : Tendsto (fun h : ℝ => (∫ ω, W (V h ω) ∂P)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 + ∫ z in Iio (0 : ℝ), W (Real.exp z) ∂X.ν)) := by
    simpa [W,V] using avram_locmoll_quadratic_weighted_smalltime X 0 1 le_rfl zero_le_one
  have hGlim : Tendsto (fun h : ℝ => (∫ ω, W (V h ω)*G (V h ω) ∂P)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2*G 1+J G)) := by
    have ht := (hWlim.add hDlim).const_mul K
    have hJ : J G = K*((∫ z in Iio (0 : ℝ), W (Real.exp z) ∂X.ν) +
        (∫ z in Iio (0 : ℝ), D z ∂X.ν)) := by
      dsimp [J,W,D]
      simp_rw [hGEq]
      rw [integral_const_mul,integral_add hWj hDj]
    rw [hG1,hJ]
    convert ht using 1
    · funext h
      simp only [W,V,hGEq]
      rw [integral_const_mul,integral_add (hWi h) (hDi _)]
      ring
    · dsimp [D]
      ring
  have hHlim := avram_locmoll_weighted_dominated_continuous_test X H G hH hG
    hdom hbound hGi hGj hGlim
  have hHmeas : Measurable (fun z => H (Real.exp z)) :=
    (hH.comp_continuous Real.continuous_exp (fun z => Real.exp_pos z)).measurable
  have hXm (h : ℝ) : Measurable (X.X h.toNNReal) :=
    (X.adapted _).mono (𝓕.le _) le_rfl
  have hHi (h : ℝ) : Integrable (fun ω => W (V h ω)*H (V h ω)) P := by
    apply (hGi h).mono'
    · exact ((hWi h).aestronglyMeasurable.mul
        (hHmeas.comp (hXm h)).aestronglyMeasurable)
    · filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hdom _ (Real.exp_pos _)) (sq_nonneg _)
  have hHj : IntegrableOn (fun z => W (Real.exp z)*H (Real.exp z)) (Iio 0) X.ν := by
    apply hGj.mono'
    · exact (hWj.aestronglyMeasurable.mul hHmeas.aestronglyMeasurable)
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hdom _ (Real.exp_pos _)) (sq_nonneg _)
  let k (z : ℝ) := Real.exp z-1-z*(Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) z
  have hki : IntegrableOn k (Iio 0) X.ν := by
    simpa only [k,one_mul] using exp_compensated_jump_integrable_levy X 1 zero_le_one
  have hgenEq : X.generator w x = deriv w x*X.ψ 1 + X.σ^2*H 1+J H := by
    have hEq' : (fun z => SpectrallyNegativeLevy.generatorIntegrand w x z) =
        fun z => deriv w x*k z + W (Real.exp z)*H (Real.exp z) := by
      funext z
      unfold SpectrallyNegativeLevy.generatorIntegrand
      dsimp [k,W]
      rw [hEq z]
      have hOne : (1 : ℝ → ℝ) = (fun _ : ℝ => (1 : ℝ)) := rfl
      rw [hOne]
      ring
    change X.σ^2/2*iteratedDeriv 2 w x+X.c*deriv w x+
      (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand w x z ∂X.ν) = _
    rw [hEq',integral_add (hki.const_mul _) hHj,integral_const_mul,hH1]
    change _ = deriv w x*(X.c*1+X.σ^2*1^2/2+
      (∫ z in Iio (0 : ℝ), (Real.exp (1*z)-1-1*z*(Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) z) ∂X.ν))+
      X.σ^2*((iteratedDeriv 2 w x-deriv w x)/2)+J H
    simp only [one_mul,one_pow,mul_one]
    change _ = deriv w x*(X.c+X.σ^2/2+(∫ z in Iio (0 : ℝ), k z ∂X.ν))+
      X.σ^2*((iteratedDeriv 2 w x-deriv w x)/2)+J H
    dsimp [J]
    ring
  have hA := levy_transition_exponential_right_generator X 1 0 zero_le_one
  rw [generator_exp_eq_psi X 1 0] at hA
  have hA' : Tendsto (fun h : ℝ => ((∫ ω, V h ω ∂P)-1)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.ψ 1)) := by
    simpa [V,div_eq_mul_inv,mul_comm] using hA
  have ht := (hA'.const_mul (deriv w x)).add hHlim
  rw [hgenEq,add_assoc]
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (deriv w x*X.ψ 1+(X.σ^2*H 1+J H)))
  convert ht using 1
  funext h
  have hVi : Integrable (V h) P := by simpa [V] using (X.laplace h.toNNReal 1 zero_le_one).1
  have hlin : Integrable (fun ω => deriv w x*(V h ω-1)) P :=
    (hVi.sub (integrable_const _)).const_mul _
  have hpay : (∫ ω, w (x+X.X h.toNNReal ω) ∂P) =
      w x+deriv w x*((∫ ω, V h ω ∂P)-1)+(∫ ω, W (V h ω)*H (V h ω) ∂P) := by
    have he : (fun ω => w (x+X.X h.toNNReal ω)) =
        (fun ω => w x+deriv w x*(V h ω-1)+W (V h ω)*H (V h ω)) := by
      funext ω; exact hEq _
    have hadd : Integrable (fun ω => w x+deriv w x*(V h ω-1)) P :=
      (integrable_const (w x)).add hlin
    rw [he,integral_add hadd (hHi h),
      integral_add (integrable_const (w x)) hlin,integral_const_mul,
      integral_sub hVi (integrable_const (1:ℝ))]
    simp
  rw [hpay]
  change _ = deriv w x*(((∫ ω, V h ω ∂P)-1)/h) +
    (∫ ω, W (V h ω)*H (V h ω) ∂P)/h
  ring
