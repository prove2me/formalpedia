-- Prove2me | solution 1 for RGGThreshold.rbf_sphCDF_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:58:33.008143+00:00
-- url     : https://prove2.me/submissions/3a9cf7d4-7952-49b4-a318-32d3cc85f3cb

import Mathlib
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF
import Theorems.hex_2a.hex_7f.Thm_GaussianPerimeter_uniformSphere_inner_eq_of_norm_eq
import Theorems.hex_9e.hex_a2.Thm_ContrastiveDuality_sphere_inner_beta

open MeasureTheory ProbabilityTheory Set

namespace RBFsph

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

lemma nontrivial_euc (m : ℕ) (hm : 1 ≤ m) : Nontrivial (Euc m) :=
  ⟨⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0, by
    intro h
    have := congrArg (fun v : Euc m => v ⟨0, hm⟩) h
    simp at this⟩⟩

lemma unif_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGDetect.unifSphere m) := by
  have := nontrivial_euc m hm
  exact (inferInstance : IsProbabilityMeasure (GaussianPerimeter.uniformSphere (Euc m)))

lemma firstCoord_eq (m : ℕ) (hm : 1 ≤ m) :
    (RGGThreshold.firstCoord : RGGDetect.Sph m → ℝ) =
      fun u : RGGDetect.Sph m => inner ℝ (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (u : Euc m) := by
  funext u
  simp [RGGThreshold.firstCoord, EuclideanSpace.inner_single_left, show 0 < m by omega]

lemma meas_inner (m : ℕ) (y : Euc m) :
    Measurable (fun u : RGGDetect.Sph m => inner ℝ y (u : Euc m)) :=
  (continuous_const.inner continuous_subtype_val).measurable

lemma inner_le_eq (m : ℕ) (hm : 1 ≤ m) (x : Euc m) (hx : ‖x‖ = 1) (c : ℝ) :
    RGGDetect.unifSphere m {u | inner ℝ x (u : Euc m) ≤ c} =
      RGGDetect.unifSphere m {u | RGGThreshold.firstCoord u ≤ c} := by
  have := nontrivial_euc m hm
  have := unif_prob m hm
  rw [firstCoord_eq m hm]
  have h1 : ∀ y : Euc m, {u : RGGDetect.Sph m | inner ℝ y (u : Euc m) ≤ c} =
      {u : RGGDetect.Sph m | inner ℝ (-y) (u : Euc m) < -c}ᶜ := by
    intro y; ext u; simp [inner_neg_left]
  have hms : ∀ y : Euc m, MeasurableSet {u : RGGDetect.Sph m | inner ℝ (-y) (u : Euc m) < -c} :=
    fun y => measurableSet_lt (meas_inner m _) measurable_const
  rw [h1, h1, measure_compl (hms _) (measure_ne_top _ _), measure_compl (hms _) (measure_ne_top _ _)]
  have hn : ‖-x‖ = ‖-EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ := by simp [hx]
  have := GaussianPerimeter.uniformSphere_inner_eq_of_norm_eq (E := Euc m) hn (-c)
  change GaussianPerimeter.uniformSphere (Euc m) Set.univ - GaussianPerimeter.uniformSphere (Euc m) _ =
    GaussianPerimeter.uniformSphere (Euc m) Set.univ - GaussianPerimeter.uniformSphere (Euc m) _
  rw [this]

lemma prod_le (m : ℕ) (hm : 1 ≤ m) (c : ℝ) :
    ((RGGDetect.unifSphere m).prod (RGGDetect.unifSphere m))
        {q | inner ℝ (q.1 : Euc m) (q.2 : Euc m) ≤ c} =
      RGGDetect.unifSphere m {u | RGGThreshold.firstCoord u ≤ c} := by
  have := unif_prob m hm
  have hS : MeasurableSet {q : RGGDetect.Sph m × RGGDetect.Sph m |
      inner ℝ (q.1 : Euc m) (q.2 : Euc m) ≤ c} :=
    measurableSet_le ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).measurable measurable_const
  rw [Measure.prod_apply hS]
  have : ∀ x : RGGDetect.Sph m, RGGDetect.unifSphere m (Prod.mk x ⁻¹'
      {q : RGGDetect.Sph m × RGGDetect.Sph m | inner ℝ (q.1 : Euc m) (q.2 : Euc m) ≤ c}) =
      RGGDetect.unifSphere m {u | RGGThreshold.firstCoord u ≤ c} := by
    intro x
    have hx : ‖(x : Euc m)‖ = 1 := by simp
    exact inner_le_eq m hm (x : Euc m) hx c
  simp_rw [this]
  rw [lintegral_const, measure_univ, mul_one]

lemma unif_map_val (m : ℕ) :
    ContrastiveDuality.uniformSphere m = (RGGDetect.unifSphere m).map Subtype.val := by
  unfold ContrastiveDuality.uniformSphere RGGDetect.unifSphere
  dsimp only
  rw [Measure.map_smul, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ]

lemma beta_law (m : ℕ) (hm : 2 ≤ m) :
    ((RGGDetect.unifSphere m).prod (RGGDetect.unifSphere m)).map
        (fun q => (inner ℝ (q.1 : Euc m) (q.2 : Euc m) + 1) / 2) =
      betaMeasure (((m : ℝ) - 1) / 2) (((m : ℝ) - 1) / 2) := by
  have := unif_prob m (by omega)
  have hlaw1 : ((RGGDetect.unifSphere m).prod (RGGDetect.unifSphere m)).map
      (fun q : RGGDetect.Sph m × RGGDetect.Sph m => (q.1 : Euc m)) =
      ContrastiveDuality.uniformSphere m := by
    rw [unif_map_val, show (fun q : RGGDetect.Sph m × RGGDetect.Sph m => (q.1 : Euc m)) =
      Subtype.val ∘ Prod.fst from rfl, ← Measure.map_map measurable_subtype_coe measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hlaw2 : ((RGGDetect.unifSphere m).prod (RGGDetect.unifSphere m)).map
      (fun q : RGGDetect.Sph m × RGGDetect.Sph m => (q.2 : Euc m)) =
      ContrastiveDuality.uniformSphere m := by
    rw [unif_map_val, show (fun q : RGGDetect.Sph m × RGGDetect.Sph m => (q.2 : Euc m)) =
      Subtype.val ∘ Prod.snd from rfl, ← Measure.map_map measurable_subtype_coe measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  exact ContrastiveDuality.sphere_inner_beta hm _ _ _
    (measurable_subtype_coe.comp measurable_fst) (measurable_subtype_coe.comp measurable_snd)
    hlaw1 hlaw2 (indepFun_prod measurable_subtype_coe measurable_subtype_coe)

lemma betaPDFReal_nonneg' {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 ≤ betaPDFReal α α x := by
  unfold betaPDFReal
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.2 (beta_pos hα hα).le)
      (Real.rpow_nonneg h.1.le _)) (Real.rpow_nonneg (by linarith [h.2]) _)
  · exact le_rfl

lemma beta_real_Iic {α : ℝ} (hα : 0 < α) (r : ℝ) :
    (betaMeasure α α).real (Iic r) = ∫ x in Iic r, betaPDFReal α α x := by
  rw [measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (betaPDFReal_nonneg' hα))
      (measurable_betaPDFReal α α).aestronglyMeasurable]
  rfl

lemma gamma_const (k : ℕ) (hk : 3 ≤ k) :
    Real.Gamma ((k : ℝ) / 2) / (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma (((k : ℝ) - 1) / 2)) =
      1 / (2 * Real.sqrt k) * (1 / beta (((k : ℝ) - 1) / 2) (((k : ℝ) - 1) / 2)) /
        (4 : ℝ) ^ (((k : ℝ) - 1) / 2 - 1) := by
  set α : ℝ := ((k : ℝ) - 1) / 2 with hα
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hα0 : 0 < α := by rw [hα]; linarith
  have hdup := Real.Gamma_mul_Gamma_add_half α
  have e1 : α + 1 / 2 = (k : ℝ) / 2 := by rw [hα]; ring
  have e2 : 2 * α = α + α := by ring
  rw [e1] at hdup
  have hGa := Real.Gamma_pos_of_pos hα0
  have hGk := Real.Gamma_pos_of_pos (show (0 : ℝ) < k / 2 by linarith)
  have hG2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < α + α by linarith)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h4 : (4 : ℝ) ^ (α - 1) * (2 * (2 : ℝ) ^ (1 - 2 * α)) = 1 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), mul_left_comm,
      ← Real.rpow_add (by norm_num)]
    rw [show 2 * (α - 1) + (1 - 2 * α) = -1 by ring, Real.rpow_neg_one]; norm_num
  have hq : 0 < (2 : ℝ) ^ (1 - 2 * α) := Real.rpow_pos_of_pos (by norm_num) _
  have h4' : (4 : ℝ) ^ (α - 1) = 1 / (2 * (2 : ℝ) ^ (1 - 2 * α)) :=
    eq_one_div_of_mul_eq_one_left h4
  rw [h4', Real.sqrt_mul (by linarith), beta, ← e2]
  field_simp
  linear_combination hdup

lemma pdf_eq (k : ℕ) (hk : 3 ≤ k) (s : ℝ) :
    RGGThreshold.sphPDF k s = 1 / (2 * Real.sqrt k) *
      betaPDFReal (((k : ℝ) - 1) / 2) (((k : ℝ) - 1) / 2) (1 / (2 * Real.sqrt k) * (s + Real.sqrt k)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  set x := 1 / (2 * Real.sqrt k) * (s + Real.sqrt k) with hx
  have hx' : x = (1 + s / Real.sqrt k) / 2 := by rw [hx]; field_simp; ring
  unfold RGGThreshold.sphPDF betaPDFReal
  by_cases hs : |s| < Real.sqrt k
  · have hs' := abs_lt.1 hs
    have hx0 : 0 < x := by
      rw [hx']; have : -1 < s / Real.sqrt k := by rw [lt_div_iff₀ hsk]; linarith
      linarith
    have hx1 : x < 1 := by
      rw [hx']; have : s / Real.sqrt k < 1 := by rw [div_lt_iff₀ hsk]; linarith
      linarith
    rw [if_pos hs, if_pos ⟨hx0, hx1⟩]
    have hprod : x * (1 - x) = (1 - s ^ 2 / k) / 4 := by
      have : s ^ 2 / k = (s / Real.sqrt k) ^ 2 := by rw [div_pow, hsq]
      rw [hx', this]; ring
    have hpos : 0 ≤ 1 - s ^ 2 / k := by
      rw [sub_nonneg, div_le_one (by linarith), ← hsq]
      nlinarith [abs_nonneg s, sq_abs s]
    rw [mul_assoc (1 / beta _ _), ← Real.mul_rpow hx0.le (by linarith), hprod,
      Real.div_rpow hpos (by norm_num), gamma_const k hk,
      show ((k : ℝ) - 1) / 2 - 1 = ((k : ℝ) - 3) / 2 by ring]
    ring
  · rw [if_neg hs, if_neg]
    · simp
    · rintro ⟨hx0, hx1⟩
      apply hs
      rw [abs_lt]
      rw [hx'] at hx0 hx1
      constructor
      · have : -1 < s / Real.sqrt k := by linarith
        rwa [lt_div_iff₀ hsk, neg_one_mul] at this
      · have : s / Real.sqrt k < 1 := by linarith
        rwa [div_lt_iff₀ hsk, one_mul] at this

lemma cov (k : ℕ) (hk : 3 ≤ k) (t : ℝ) :
    ∫ x in Iic ((t / Real.sqrt k + 1) / 2), betaPDFReal (((k : ℝ) - 1) / 2) (((k : ℝ) - 1) / 2) x =
      ∫ s in Iic t, RGGThreshold.sphPDF k s := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  set a : ℝ := 1 / (2 * Real.sqrt k) with ha
  have ha0 : 0 < a := by positivity
  set α : ℝ := ((k : ℝ) - 1) / 2
  set r := (t / Real.sqrt k + 1) / 2 with hr
  have hr' : r = a * (t + Real.sqrt k) := by rw [hr, ha]; field_simp
  set H : ℝ → ℝ := (Iic r).indicator (fun x => a * betaPDFReal α α x) with hH
  have hpt : ∀ s, (Iic t).indicator (RGGThreshold.sphPDF k) s = H (a * (s + Real.sqrt k)) := by
    intro s
    by_cases hst : s ≤ t
    · have : a * (s + Real.sqrt k) ≤ r := by rw [hr']; nlinarith
      rw [indicator_of_mem (show s ∈ Iic t from hst), hH, indicator_of_mem (show _ ∈ Iic r from this),
        pdf_eq k hk s]
    · have : ¬ a * (s + Real.sqrt k) ≤ r := by rw [hr']; push Not at hst ⊢; nlinarith
      rw [indicator_of_notMem (show s ∉ Iic t from hst), hH,
        indicator_of_notMem (show _ ∉ Iic r from this)]
  have hI : ∫ s in Iic t, RGGThreshold.sphPDF k s = ∫ s, H (a * (s + Real.sqrt k)) := by
    rw [← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hI, integral_add_right_eq_self (fun s => H (a * s)) (Real.sqrt k),
    Measure.integral_comp_mul_left H a, hH, integral_indicator measurableSet_Iic,
    integral_const_mul, abs_of_pos (inv_pos.2 ha0), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ ha0.ne', one_mul]

end RBFsph

open RBFsph in
theorem solution (k : ℕ) (hk : 3 ≤ k) (t : ℝ) :
    RGGThreshold.sphCDF k t = ∫ x in Set.Iic t, RGGThreshold.sphPDF k x := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hα : (0 : ℝ) < ((k : ℝ) - 1) / 2 := by linarith
  have hset : {y : RGGDetect.Sph k | Real.sqrt k * RGGThreshold.firstCoord y ≤ t} =
      {y | RGGThreshold.firstCoord y ≤ t / Real.sqrt k} := by
    ext y; simp only [mem_ofPred_eq]; rw [le_div_iff₀ hsk, mul_comm]
  have hg : Measurable (fun q : RGGDetect.Sph k × RGGDetect.Sph k =>
      (inner ℝ (q.1 : Euc k) (q.2 : Euc k) + 1) / 2) :=
    ((((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).add continuous_const).div_const 2).measurable
  have hpre : (fun q : RGGDetect.Sph k × RGGDetect.Sph k =>
      (inner ℝ (q.1 : Euc k) (q.2 : Euc k) + 1) / 2) ⁻¹' Iic ((t / Real.sqrt k + 1) / 2) =
      {q | inner ℝ (q.1 : Euc k) (q.2 : Euc k) ≤ t / Real.sqrt k} := by
    ext q; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  unfold RGGThreshold.sphCDF
  rw [hset, measureReal_def, ← prod_le k (by omega), ← hpre, ← Measure.map_apply hg measurableSet_Iic,
    beta_law k (by omega), ← measureReal_def, beta_real_Iic hα, cov k hk]
