-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:37.305695+00:00
-- url     : https://prove2.me/submissions/ef86023a-675b-46b8-980e-4f2167e1ce4b

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt

open MeasureTheory ProbabilityTheory STOC2027BoolCSP.Approximation
open scoped InnerProductSpace

private theorem normalCDF_eq_cdf' (x : ℝ) :
    WeakSimplex.normalCDF x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, ← WeakSimplex.normalCDF_eq_measure_Iic,
    ENNReal.toReal_ofReal (WeakSimplex.normalCDF_pos x).le]

private theorem r_eq (z : ℝ) : phi z / cdf (gaussianReal 0 1) z = WeakSimplex.r z := by
  rw [← normalCDF_eq_cdf']; rfl

private theorem H_eq (z : ℝ) :
    z + phi z / cdf (gaussianReal 0 1) z = WeakSimplex.H z := by
  rw [r_eq]; rfl

/-- Lebesgue integrals against `ϕ` on a half-line are Gaussian integrals of the truncation. -/
private theorem setIntegral_mul_phi (g : ℝ → ℝ) (b : ℝ) :
    ∫ x in Set.Iic b, g x * phi x = ∫ x, (Set.Iic b).indicator g x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Iic b
  · simp [hx, phi, mul_comm]
  · simp [hx]

private theorem centering_eq (a b : ℝ) :
    centering a b = ∫ x, x * WeakSimplex.tiltedHalfLine a b x ∂gaussianReal 0 1 := by
  unfold centering
  rw [setIntegral_mul_phi (fun x => x * Real.exp (a * x)) b]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Iic b <;> simp [WeakSimplex.tiltedHalfLine, hx]

private theorem integrable_mul_tilted {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (fun x => x * WeakSimplex.tiltedHalfLine a b x) (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  refine Integrable.mono' (hid.norm.const_mul (Real.exp (a * b)))
    (measurable_id.mul (WeakSimplex.measurable_tiltedHalfLine a b)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (WeakSimplex.tiltedHalfLine_nonneg a b x), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  by_cases hx : x ∈ Set.Iic b
  · rw [WeakSimplex.tiltedHalfLine, Set.indicator_of_mem hx]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)
  · simp [WeakSimplex.tiltedHalfLine, hx, Real.exp_nonneg]

private theorem centering_strictMono {a₁ a₂ : ℝ} (h1 : 0 ≤ a₁) (h12 : a₁ < a₂) (b : ℝ) :
    centering a₁ b < centering a₂ b := by
  rw [centering_eq, centering_eq, ← sub_pos,
    ← integral_sub (integrable_mul_tilted (h1.trans h12.le) b) (integrable_mul_tilted h1 b)]
  set g : ℝ → ℝ := fun x => x * WeakSimplex.tiltedHalfLine a₂ b x -
    x * WeakSimplex.tiltedHalfLine a₁ b x with hg
  have hnn : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg, WeakSimplex.tiltedHalfLine]
    by_cases hx : x ∈ Set.Iic b
    · simp only [Set.indicator_of_mem hx]
      rcases le_or_gt 0 x with h0 | h0
      · have : Real.exp (a₁ * x) ≤ Real.exp (a₂ * x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h12.le h0)
        nlinarith
      · have : Real.exp (a₂ * x) ≤ Real.exp (a₁ * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        nlinarith
    · simp [Set.indicator_of_notMem hx]
  have hpos : ∀ x, x < min b 0 → 0 < g x := by
    intro x hx
    have hxb : x ∈ Set.Iic b := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
    have hx0 : x < 0 := lt_of_lt_of_le hx (min_le_right _ _)
    simp only [hg, WeakSimplex.tiltedHalfLine, Set.indicator_of_mem hxb]
    have : Real.exp (a₂ * x) < Real.exp (a₁ * x) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hint : Integrable g (gaussianReal 0 1) :=
    (integrable_mul_tilted (h1.trans h12.le) b).sub (integrable_mul_tilted h1 b)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  haveI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hsub : Set.Iio (min b 0) ⊆ Function.support g := fun x hx => (hpos x hx).ne'
  exact (isOpen_Iio.measure_pos _ Set.nonempty_Iio).trans_le (measure_mono hsub)

private theorem centering_zero (z : ℝ) : centering (WeakSimplex.r z) (WeakSimplex.H z) = 0 := by
  rw [centering_eq]
  exact WeakSimplex.integral_mul_centeredTiltedHalfLine z

private theorem tilt_H (z : ℝ) : tilt (WeakSimplex.H z) = WeakSimplex.r z := by
  have hex : ∃ a : ℝ, 0 < a ∧ centering a (WeakSimplex.H z) = 0 :=
    ⟨WeakSimplex.r z, WeakSimplex.r_pos z, centering_zero z⟩
  obtain ⟨hpos, hc⟩ := Classical.epsilon_spec hex
  change 0 < tilt (WeakSimplex.H z) at hpos
  change centering (tilt (WeakSimplex.H z)) (WeakSimplex.H z) = 0 at hc
  have h0 := centering_zero z
  rcases lt_trichotomy (tilt (WeakSimplex.H z)) (WeakSimplex.r z) with h | h | h
  · have := centering_strictMono hpos.le h (WeakSimplex.H z); linarith
  · exact h
  · have := centering_strictMono (WeakSimplex.r_pos z).le h (WeakSimplex.H z); linarith

private theorem normalPDF_neg' (x : ℝ) : WeakSimplex.normalPDF (-x) = WeakSimplex.normalPDF x := by
  simp only [WeakSimplex.normalPDF, gaussianPDFReal]
  congr 2
  ring

private theorem H_neg_le (t : ℝ) (ht : 0 < t) : WeakSimplex.H (-t) ≤ 1 / t := by
  have hl := WeakSimplex.mills_lower t ht
  have hc := WeakSimplex.normalCDF_pos (-t)
  have hp := WeakSimplex.normalPDF_pos t
  have hr : WeakSimplex.r (-t) ≤ t + 1 / t := by
    unfold WeakSimplex.r
    rw [normalPDF_neg', div_le_iff₀ hc]
    have : WeakSimplex.normalPDF t = (t + 1 / t) * (t / (1 + t ^ 2) * WeakSimplex.normalPDF t) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  unfold WeakSimplex.H
  linarith


private theorem Fpot_H (z : ℝ) : Fpot (WeakSimplex.H z) = WeakSimplex.localLogMass z := by
  unfold Fpot
  rw [tilt_H z, setIntegral_mul_phi (fun x => Real.exp (WeakSimplex.r z * x))]
  have : (Set.Iic (WeakSimplex.H z)).indicator (fun x => Real.exp (WeakSimplex.r z * x)) =
      WeakSimplex.centeredTiltedHalfLine z := rfl
  rw [this, WeakSimplex.integral_centeredTiltedHalfLine,
    Real.log_mul (Real.exp_pos _).ne' (WeakSimplex.normalCDF_pos z).ne', Real.log_exp,
    WeakSimplex.localLogMass]
  ring

private theorem H_surj (b : ℝ) (hb : 0 < b) : ∃ z, WeakSimplex.H z = b := by
  have hlo : WeakSimplex.H (-(1 / b)) ≤ b := by
    have := H_neg_le (1 / b) (by positivity)
    simpa using this
  have hhi : b ≤ WeakSimplex.H b := by
    unfold WeakSimplex.H; linarith [WeakSimplex.r_pos b]
  have hab : -(1 / b) ≤ b := by
    have : 0 < 1 / b := by positivity
    linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab WeakSimplex.continuous_H.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨z, hz⟩

private theorem potential_H {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (s : WeakSimplex.Coord m) :
    potential R (fun i => WeakSimplex.H (s i)) = WeakSimplex.adaptivePotential R 0 s := by
  unfold potential WeakSimplex.adaptivePotential
  rw [WeakSimplex.qform_eq_dotProduct]
  have hd : WeakSimplex.Coord.toFun (WeakSimplex.displacement 0 s) =
      fun i => WeakSimplex.H (s i) := by
    funext i
    simp [WeakSimplex.displacement, WeakSimplex.Coord.toFun, WeakSimplex.coordinateMap,
      WeakSimplex.Coord.ofFun]
  rw [hd]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Fpot_H (s i)

/-- Symmetry of a centered Gaussian under negation. -/
private theorem multivariateGaussian_map_neg {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    (multivariateGaussian 0 R).map (fun x => -x) = multivariateGaussian 0 R := by
  unfold multivariateGaussian
  have hstd : (stdGaussian (EuclideanSpace ℝ (Fin m))).map
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := stdGaussian_map _
  have hneg : (fun x : EuclideanSpace ℝ (Fin m) => -x) =
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hstd]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

private theorem orthantProb_eq_lower {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    orthantProb R = (multivariateGaussian 0 R).real (WeakSimplex.lowerOrthant 0) := by
  unfold orthantProb
  conv_rhs => rw [← multivariateGaussian_map_neg R]
  rw [map_measureReal_apply (by fun_prop) (WeakSimplex.measurableSet_lowerOrthant 0)]
  congr 1
  ext x
  simp [WeakSimplex.lowerOrthant]

section Orthant

variable {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (s : WeakSimplex.Coord m)

private theorem prod_centered_nonneg (x : WeakSimplex.Coord m) :
    0 ≤ ∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i) :=
  Finset.prod_nonneg fun i _ => WeakSimplex.centeredTiltedHalfLine_nonneg (s i) (x i)

private theorem measurable_prod_centered :
    Measurable (fun x : WeakSimplex.Coord m ↦
      ∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i)) := by
  apply Finset.measurable_prod
  intro i _
  exact (WeakSimplex.measurable_centeredTiltedHalfLine (s i)).comp (by
    simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)

private theorem centered_le (z x : ℝ) :
    WeakSimplex.centeredTiltedHalfLine z x ≤ Real.exp (WeakSimplex.r z * WeakSimplex.H z) := by
  by_cases hx : x ≤ WeakSimplex.H z
  · simp only [WeakSimplex.centeredTiltedHalfLine, WeakSimplex.tiltedHalfLine, Set.mem_Iic, hx,
      Set.indicator_of_mem]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (WeakSimplex.r_pos z).le)
  · simp [WeakSimplex.centeredTiltedHalfLine, WeakSimplex.tiltedHalfLine, hx, Real.exp_nonneg]

private theorem integrable_prod_centered :
    Integrable (fun x : WeakSimplex.Coord m ↦
      ∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i)) (multivariateGaussian 0 R) := by
  apply Integrable.of_bound (C := ∏ i, Real.exp (WeakSimplex.r (s i) * WeakSimplex.H (s i)))
  · exact (measurable_prod_centered s).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_centered_nonneg s x)]
    exact Finset.prod_le_prod
      (fun i _ ↦ WeakSimplex.centeredTiltedHalfLine_nonneg (s i) (x i))
      (fun i _ ↦ centered_le (s i) (x i))

/-- The tilted change of measure at a stationary point `s + a - R a = 0`, `a = r(s)`. -/
private theorem lowerOrthant_eq_tilted (hR : R.PosSemidef)
    (hcomp : s + WeakSimplex.coordinateMap WeakSimplex.r s -
      WeakSimplex.matrixMul R (WeakSimplex.coordinateMap WeakSimplex.r s) =
      (0 : ℝ) • WeakSimplex.allOnesVector m) :
    (multivariateGaussian 0 R) (WeakSimplex.lowerOrthant 0) =
      ENNReal.ofReal (Real.exp (-WeakSimplex.qform R (WeakSimplex.coordinateMap WeakSimplex.r s) / 2) *
        ∫ x, ∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i) ∂multivariateGaussian 0 R) := by
  classical
  set a := WeakSimplex.coordinateMap WeakSimplex.r s with ha
  let E : Set (WeakSimplex.Coord m) := {y | ∀ i, y i ≤ WeakSimplex.H (s i)}
  let F : WeakSimplex.Coord m → ℝ := E.indicator (fun _ => 1)
  have hE : MeasurableSet E := by
    have : E = ⋂ i, {y : WeakSimplex.Coord m | y i ≤ WeakSimplex.H (s i)} := by
      ext y; simp [E]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (by simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
      measurable_const
  have hF : Measurable F := measurable_const.indicator hE
  have hcompi : ∀ i, s i + a i - (WeakSimplex.matrixMul R a) i = 0 := by
    intro i
    have hi := congrArg (fun y : WeakSimplex.Coord m ↦ y i) hcomp
    simpa [ha] using hi
  have hshift : ∀ x, (x + WeakSimplex.matrixMul R a ∈ E ↔ x ∈ WeakSimplex.lowerOrthant 0) := by
    intro x
    have hHa : ∀ i, WeakSimplex.H (s i) = s i + a i := fun i => by
      simp [ha, WeakSimplex.H, WeakSimplex.coordinateMap, WeakSimplex.Coord.ofFun]
    simp only [E, Set.mem_setOf_eq, WeakSimplex.lowerOrthant, PiLp.add_apply]
    constructor
    · intro h i; have := h i; have := hcompi i; rw [hHa] at *; linarith
    · intro h i; have := h i; have := hcompi i; rw [hHa]; linarith
  have hprod : ∀ x : WeakSimplex.Coord m,
      (∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i)) = Real.exp ⟪a, x⟫_ℝ * F x := by
    intro x
    by_cases hx : x ∈ E
    · have hxi : ∀ i, x i ≤ WeakSimplex.H (s i) := hx
      simp only [F, Set.indicator_of_mem hx, mul_one]
      calc (∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i))
          = ∏ i, Real.exp (WeakSimplex.r (s i) * x i) := by
            apply Finset.prod_congr rfl
            intro i _
            simp [WeakSimplex.centeredTiltedHalfLine, WeakSimplex.tiltedHalfLine, hxi i]
        _ = Real.exp (∑ i, WeakSimplex.r (s i) * x i) := (Real.exp_sum _ _).symm
        _ = Real.exp ⟪a, x⟫_ℝ := by
            congr 1
            rw [PiLp.inner_apply]
            apply Finset.sum_congr rfl
            intro i _
            simp [ha, WeakSimplex.coordinateMap, WeakSimplex.Coord.ofFun, mul_comm]
    · obtain ⟨i, hi⟩ : ∃ i, ¬x i ≤ WeakSimplex.H (s i) := by
        simpa only [E, Set.mem_setOf_eq] using not_forall.mp hx
      simp only [F, Set.indicator_of_notMem hx, mul_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [WeakSimplex.centeredTiltedHalfLine, WeakSimplex.tiltedHalfLine, hi]
  have hg_int := integrable_prod_centered R s
  calc (multivariateGaussian 0 R) (WeakSimplex.lowerOrthant 0)
      = ∫⁻ x, ENNReal.ofReal (F (x + WeakSimplex.matrixMul R a)) ∂multivariateGaussian 0 R := by
        rw [← lintegral_indicator_one (WeakSimplex.measurableSet_lowerOrthant 0)]
        congr 1
        funext x
        by_cases hx : x ∈ WeakSimplex.lowerOrthant 0
        · rw [Set.indicator_of_mem hx]
          simp [F, Set.indicator_of_mem ((hshift x).2 hx)]
        · rw [Set.indicator_of_notMem hx]
          simp [F, Set.indicator_of_notMem (mt (hshift x).1 hx)]
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (⟪a, x⟫_ℝ - WeakSimplex.qform R a / 2) * F x)
          ∂multivariateGaussian 0 R :=
        (WeakSimplex.integral_exp_inner_sub_quadratic_mul hR a hF).symm
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-WeakSimplex.qform R a / 2)) *
          ENNReal.ofReal (∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i))
          ∂multivariateGaussian 0 R := by
        congr 1
        funext x
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hprod, ← mul_assoc, ← Real.exp_add]
        congr 3
        ring
    _ = ENNReal.ofReal (Real.exp (-WeakSimplex.qform R a / 2)) *
          ∫⁻ x, ENNReal.ofReal (∏ i, WeakSimplex.centeredTiltedHalfLine (s i) (x i))
          ∂multivariateGaussian 0 R := by
        rw [lintegral_const_mul]
        exact (measurable_prod_centered s).ennreal_ofReal
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (prod_centered_nonneg s)),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

end Orthant

theorem solution (m : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) (hR_pd : R.PosDef)
    (hR_diag : ∀ i, R i i = 1) :
    ∃ bstar : Fin m → ℝ, (∀ i, 0 < bstar i) ∧
      (∀ b : Fin m → ℝ, (∀ i, 0 < b i) → potential R b ≤ potential R bstar) ∧
      potential R bstar ≤ Real.log (orthantProb R) := by
  classical
  obtain ⟨sS, hmax⟩ := WeakSimplex.exists_adaptivePotential_maximizer R hR_pd 0
  refine ⟨fun i => WeakSimplex.H (sS i), fun i => WeakSimplex.H_pos _, ?_, ?_⟩
  · intro b hb
    choose z hz using fun i => H_surj (b i) (hb i)
    have hb' : b = fun i => WeakSimplex.H ((WeakSimplex.Coord.ofFun z) i) := by
      funext i; simp [WeakSimplex.Coord.ofFun, hz i]
    rw [hb', potential_H, potential_H]
    exact hmax _
  · rw [potential_H, WeakSimplex.adaptivePotential_value_identity hR_pd 0 sS hmax]
    set a := WeakSimplex.coordinateMap WeakSimplex.r sS with ha
    have hcomp := WeakSimplex.adaptivePotential_compatibility hR_pd 0 sS hmax
    have heq := lowerOrthant_eq_tilted R sS hR_pd.posSemidef hcomp
    have hprod := WeakSimplex.centered_product_of_posDef R hR_pd hR_diag
      (fun i => WeakSimplex.centeredTiltedHalfLine (sS i))
      (fun i => WeakSimplex.measurable_centeredTiltedHalfLine (sS i))
      (fun i x => WeakSimplex.centeredTiltedHalfLine_nonneg (sS i) x)
      (fun i => WeakSimplex.isBounded_range_centeredTiltedHalfLine (sS i))
      (fun i => WeakSimplex.isLogConcave_centeredTiltedHalfLine (sS i))
      (fun i => WeakSimplex.integral_centeredTiltedHalfLine_pos (sS i))
      (fun i => WeakSimplex.integral_mul_centeredTiltedHalfLine (sS i))
    simp only at hprod
    simp_rw [WeakSimplex.integral_centeredTiltedHalfLine] at hprod
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
    have haa : ⟪a, a⟫_ℝ = ∑ i, WeakSimplex.r (sS i) ^ 2 := by
      rw [PiLp.inner_apply]
      simp [ha, WeakSimplex.coordinateMap, WeakSimplex.Coord.ofFun, pow_two]
    have hq : WeakSimplex.qform R a = ⟪a, WeakSimplex.matrixMul R a⟫_ℝ := rfl
    have hP : orthantProb R = Real.exp (-WeakSimplex.qform R a / 2) *
        ∫ x, ∏ i, WeakSimplex.centeredTiltedHalfLine (sS i) (x i) ∂multivariateGaussian 0 R := by
      rw [orthantProb_eq_lower, measureReal_def, heq, ENNReal.toReal_ofReal]
      exact mul_nonneg (Real.exp_nonneg _)
        (integral_nonneg (prod_centered_nonneg sS))
    have hΦ : Real.exp (∑ i, Real.log (WeakSimplex.normalCDF (sS i))) =
        ∏ i, WeakSimplex.normalCDF (sS i) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => Real.exp_log (WeakSimplex.normalCDF_pos _)
    have hval : Real.exp ((∑ i, Real.log (WeakSimplex.normalCDF (sS i))) +
        (⟪a, a⟫_ℝ - ⟪a, WeakSimplex.matrixMul R a⟫_ℝ) / 2) ≤ orthantProb R := by
      rw [hP, ← hq, haa]
      calc Real.exp ((∑ i, Real.log (WeakSimplex.normalCDF (sS i))) +
            ((∑ i, WeakSimplex.r (sS i) ^ 2) - WeakSimplex.qform R a) / 2)
          = Real.exp (-WeakSimplex.qform R a / 2) *
            (Real.exp (∑ i, WeakSimplex.r (sS i) ^ 2 / 2) * ∏ i, WeakSimplex.normalCDF (sS i)) := by
            rw [← hΦ, ← Real.exp_add, ← Real.exp_add, ← Finset.sum_div]
            congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
    have hpos : 0 < orthantProb R := (Real.exp_pos _).trans_le hval
    exact (Real.le_log_iff_exp_le hpos).2 hval
