-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.haar_mass_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:27:42.965533+00:00
-- url     : https://prove2.me/submissions/ce18c27a-ea21-45ca-9814-70257d5632a6

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_c6.hex_73.Thm_BrickworkPorterThomas_Convergence_haar_mass_moments
open MeasureTheory BrickworkPorterThomas.Convergence
namespace BPT_F3L
variable {κ : Type} [Fintype κ] [DecidableEq κ]
instance haarSU_prob : IsProbabilityMeasure (haarSU κ) := ⟨Measure.haarMeasure_self⟩
instance haarSU_haar : (haarSU κ).IsHaarMeasure := by unfold haarSU; infer_instance
lemma haarSU_map_mul_right (g : SU κ) : (haarSU κ).map (· * g) = haarSU κ := by
  have : IsProbabilityMeasure ((haarSU κ).map (· * g)) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
instance haarSU_right : (haarSU κ).IsMulRightInvariant := ⟨fun g => haarSU_map_mul_right g⟩
lemma haarSU_map_inv : (haarSU κ).map Inv.inv = haarSU κ := by
  have : Measure.IsHaarMeasure (haarSU κ).inv :=
    { toIsFiniteMeasureOnCompacts := inferInstance, toIsMulLeftInvariant := inferInstance,
      toIsOpenPosMeasure := inferInstance }
  have : IsProbabilityMeasure (haarSU κ).inv := by
    rw [Measure.inv]; exact Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarSU κ).inv (haarSU κ)
lemma ext_moments (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ j : ℕ, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂ν) : μ = ν := by
  have haeμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr hμ
  have haeν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr hν
  have hpi : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ x ∂m, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) m := by
    intro m _ hae p
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
      (p.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    refine Integrable.of_bound p.continuous.aestronglyMeasurable C ?_
    filter_upwards [hae] with x hx using hC x hx
  have hpoly : ∀ p : Polynomial ℝ, ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
    intro p
    have hmono : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ x ∂m, x ∈ Set.Icc (0 : ℝ) 1) →
        ∫ x, p.eval x ∂m = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ x, x ^ i ∂m := by
      intro m _ hae
      simp_rw [Polynomial.eval_eq_sum_range]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
      · intro i _
        exact (hpi m hae (Polynomial.C (p.coeff i) * Polynomial.X ^ i)).congr
          (Filter.Eventually.of_forall fun x => by simp)
    rw [hmono μ haeμ, hmono ν haeν]
    simp_rw [h]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hfi : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], Integrable (fun x => f x) m :=
    fun m _ => f.integrable m
  have key : ∀ ε > 0, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => f x)
      f.continuous.continuousOn ε hε
    have happ : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], (∀ᵐ x ∂m, x ∈ Set.Icc (0 : ℝ) 1) →
        |∫ x, f x ∂m - ∫ x, p.eval x ∂m| ≤ ε := by
      intro m _ hae
      rw [← integral_sub (hfi m) (hpi m hae p)]
      have := norm_integral_le_of_norm_le_const (μ := m) (f := fun x => f x - p.eval x) (C := ε)
        (by filter_upwards [hae] with x hx
            rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp x hx).le)
      simpa using this
    have h1 := happ μ haeμ
    have h2 := happ ν haeν
    rw [hpoly p] at h1
    calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        = |(∫ x, f x ∂μ - ∫ x, p.eval x ∂ν) - (∫ x, f x ∂ν - ∫ x, p.eval x ∂ν)| := by ring_nf
      _ ≤ |∫ x, f x ∂μ - ∫ x, p.eval x ∂ν| + |∫ x, f x ∂ν - ∫ x, p.eval x ∂ν| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (by positivity)
    linarith
  have := abs_nonpos_iff.mp this
  linarith
open ProbabilityTheory in
lemma beta_support (α β : ℝ) : betaMeasure α β (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [betaMeasure, withDensity_apply _ isClosed_Icc.measurableSet.compl]
  refine setLIntegral_eq_zero isClosed_Icc.measurableSet.compl fun x hx => ?_
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact betaPDF_eq_zero_of_nonpos hx.le
  · exact betaPDF_eq_zero_of_one_le hx.le
open ProbabilityTheory in
lemma beta_ratio (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    beta (α + j) β / beta α β = ∏ i ∈ Finset.range j, (α + i) / (α + β + i) := by
  induction j with
  | zero => simp [div_self (beta_pos hα hβ).ne']
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hb := (beta_pos hα hβ).ne'
    have h1 : α + j ≠ 0 := by positivity
    have h2 : α + β + j ≠ 0 := by positivity
    simp only [beta]
    push_cast
    rw [show α + ((j : ℝ) + 1) = (α + j) + 1 by ring]
    rw [show α + (j : ℝ) + 1 + β = (α + j + β) + 1 by ring, Real.Gamma_add_one h1, Real.Gamma_add_one (by rw [show α + j + β = α + β + j by ring]; exact h2)]
    have g1 : Real.Gamma (α + j) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have g2 : Real.Gamma (α + j + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have g3 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have g4 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have g5 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show α + j + β = α + β + j by ring] at g2 ⊢
    field_simp
open ProbabilityTheory in
lemma beta_moment (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    ∫ x, x ^ j ∂betaMeasure α β = ∏ i ∈ Finset.range j, (α + i) / (α + β + i) := by
  rw [← beta_ratio α β hα hβ j]
  have hαj : 0 < α + j := by positivity
  have hpt : ∀ x : ℝ, x ^ j * betaPDFReal α β x =
      (beta (α + j) β / beta α β) * betaPDFReal (α + j) β x := by
    intro x
    unfold betaPDFReal
    split_ifs with hx
    · have hb := (beta_pos hα hβ).ne'
      have hb2 := (beta_pos hαj hβ).ne'
      rw [show α + j - 1 = (α - 1) + (j : ℝ) by ring, Real.rpow_add hx.1, Real.rpow_natCast]
      field_simp
    · simp
  have hint1 : ∫ x, x ^ j ∂betaMeasure α β = ∫ x, x ^ j * betaPDFReal α β x := by
    rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [betaPDF, smul_eq_mul]
      rw [ENNReal.toReal_ofReal]
      · ring
      · unfold betaPDFReal; split_ifs with hx
        · exact mul_nonneg (mul_nonneg (by simp [(beta_pos hα hβ).le])
            (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (by linarith [hx.2]) _)
        · exact le_rfl
    · exact (measurable_betaPDFReal α β).ennreal_ofReal
    · exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hint2 : ∫ x, betaPDFReal (α + j) β x = 1 := by
    have := lintegral_betaPDF_eq_one hαj hβ
    rw [integral_eq_lintegral_of_nonneg_ae]
    · simp only [betaPDF] at this; rw [this]; simp
    · refine Filter.Eventually.of_forall fun x => ?_
      unfold betaPDFReal; split_ifs with hx
      · exact mul_nonneg (mul_nonneg (by simp [(beta_pos hαj hβ).le])
          (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (by linarith [hx.2]) _)
      · exact le_rfl
    · exact (measurable_betaPDFReal _ _).aestronglyMeasurable
  rw [hint1]
  simp_rw [hpt]
  rw [integral_const_mul, hint2, mul_one]
lemma norm_pres (V : Matrix κ κ ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) (u : κ → ℂ) :
    ∑ y, ‖(Matrix.mulVec V u) y‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 := by
  have hc : ∀ w : κ → ℂ, ((∑ y, ‖w y‖ ^ 2 : ℝ) : ℂ) = dotProduct (star w) w := by
    intro w
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [hc, hc, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec]
open ProbabilityTheory in
lemma col_law (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (T : Finset (Bits N)) (hT : 0 < T.card) (hT2 : T.card < 2 ^ N) :
    (haarSU (Bits N)).map (fun V => ∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2) =
        betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ) := by
  set R : SU (Bits N) → ℝ := fun V => ∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2 with hR
  have hRc : Continuous R := continuous_finset_sum _ fun y _ =>
    ((continuous_apply y).comp (Continuous.matrix_mulVec continuous_subtype_val
      continuous_const)).norm.pow 2
  have hα : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hβ : (0 : ℝ) < ((2 ^ N - T.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hT2
  have : IsProbabilityMeasure (betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ)) :=
    isProbabilityMeasureBeta hα hβ
  have : IsProbabilityMeasure ((haarSU (Bits N)).map R) :=
    Measure.isProbabilityMeasure_map hRc.aemeasurable
  have hRmem : ∀ V, R V ∈ Set.Icc (0 : ℝ) 1 := by
    intro V
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    calc R V ≤ ∑ y, ‖(Matrix.mulVec V.val u) y‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := by
          rw [norm_pres V.val (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1 u, hu]
  apply ext_moments
  · rw [Measure.map_apply hRc.measurable isClosed_Icc.measurableSet.compl]
    have : R ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext V; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_not]; exact hRmem V
    rw [this, measure_empty]
  · exact beta_support _ _
  · intro j
    rw [integral_map hRc.aemeasurable (continuous_pow j).aestronglyMeasurable,
      haar_mass_moments N u hu T j, beta_moment _ _ hα hβ j]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast [Nat.cast_sub hT2.le]
    ring_nf
end BPT_F3L
open BPT_F3L in
theorem solution (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (T : Finset (Bits N)) (hT : 0 < T.card) (hT2 : T.card < 2 ^ N) :
    (haarSU (Bits N)).map (fun V => ∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2) =
        ProbabilityTheory.betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ) ∧
    (haarSU (Bits N)).map (fun V => ∑ y ∈ T, ‖(Matrix.vecMul u V.val) y‖ ^ 2) =
        ProbabilityTheory.betaMeasure T.card ((2 ^ N - T.card : ℕ) : ℝ) := by
  refine ⟨col_law N u hu T hT hT2, ?_⟩
  have hu' : ∑ y, ‖(star u) y‖ ^ 2 = 1 := by simpa using hu
  set R' : SU (Bits N) → ℝ := fun V => ∑ y ∈ T, ‖(Matrix.mulVec V.val (star u)) y‖ ^ 2 with hR'
  have hR'c : Continuous R' := continuous_finset_sum _ fun y _ =>
    ((continuous_apply y).comp (Continuous.matrix_mulVec continuous_subtype_val
      continuous_const)).norm.pow 2
  have hfun : (fun V : SU (Bits N) => ∑ y ∈ T, ‖(Matrix.vecMul u V.val) y‖ ^ 2) = R' ∘ Inv.inv := by
    funext V
    simp only [Function.comp, hR']
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : (V⁻¹ : SU (Bits N)).val = star V.val := rfl
    rw [h1, ← norm_star (Matrix.vecMul u V.val y)]
    congr 2
    rw [← Pi.star_apply, Matrix.star_vecMul, Matrix.star_eq_conjTranspose]
  rw [hfun, ← Measure.map_map hR'c.measurable continuous_inv.measurable, haarSU_map_inv]
  exact col_law N (star u) hu' T hT hT2
