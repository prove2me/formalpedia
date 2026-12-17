-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.logarithm_regularizer
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-17T00:06:45.871135+00:00
-- url     : https://prove2.me/submissions/82339b25-7d94-4031-9a74-6e948698645b

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_b2.hex_02.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_strong_integral
import Theorems.hex_61.hex_6c.Thm_QAlgorithms_Papers_Independent_Gap48_P07_logarithmic_stieltjes

-- Portions adapted from bhiaibogf, Prove2Me submission 4c381f37-09c6-494e-ae87-6eddc8e53e4c (Apache-2.0).
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06
open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain GraphCore restrictGraph)
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage)

namespace KernelLaw

set_option linter.unusedSectionVars false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

-- Bounds and Bochner integrability for the orbit of a bounded semigroup.
private theorem time_zero {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) : T 0 x = x := by
  rw [hT.1.1, ContinuousLinearMap.id_apply]

private theorem time_add {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) : T (s + t) x = T s (T t x) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [time_zero hT]
  rcases ht.eq_or_lt with rfl | ht
  · simp [time_zero hT]
  rw [hT.1.2.1 s t hs ht, ContinuousLinearMap.comp_apply]

private theorem semigroup_norm {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 ≤ t) :
    ‖T t‖ ≤ semigroupBound T := by
  obtain ⟨M, _, hM⟩ := hT.1.2.2.1
  exact le_csSup (⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩ :
    BddAbove {r | ∃ s : ℝ, 0 ≤ s ∧ r = ‖T s‖}) ⟨t, ht, rfl⟩

private theorem semigroup_nonneg {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    0 ≤ semigroupBound T := (norm_nonneg (T 0)).trans (semigroup_norm hT le_rfl)

private theorem orbit_norm {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖T t x‖ ≤ semigroupBound T * ‖x‖ :=
  ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (semigroup_norm hT ht) (norm_nonneg x))

private theorem orbit_continuous {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Continuous (fun s : ℝ≥0 => T (s : ℝ) x) :=
  (hT.2 x).comp_continuous NNReal.continuous_coe fun s => s.2

-- The real Laplace transform determines a finite positive measure.
private def exponential (z : ℝ) (s : ℝ≥0) : ℝ := Real.exp (-(s : ℝ) * z)

private theorem exp_bound {z : ℝ} (hz : 0 ≤ z) (s : ℝ≥0) : ‖exponential z s‖ ≤ 1 := by
  rw [exponential, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.2) hz)

private theorem exp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℝ} (hz : 0 ≤ z) :
    Integrable (exponential z) μ :=
  Integrable.of_bound ((by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable)
    1 (Eventually.of_forall (exp_bound hz))

private theorem pos_laplace_unique (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z > (0 : ℝ), ∫ s, exponential z s ∂μ = ∫ s, exponential z s ∂ν) : μ = ν := by
  let f : ℝ≥0 → ℝ := (↑)
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply hf.map_injective
  apply Kyprianou.Ch08.StageB.p2m81_finite_measure_eq_of_positive_laplace_eq_public
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · intro z hz
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-z * x))) := by fun_prop
    rw [lintegral_map hm hf.measurable, lintegral_map hm hf.measurable]
    have he : (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-z * f s))) =
        fun s => ENNReal.ofReal (exponential z s) := by ext s; simp [exponential, f, mul_comm]
    simp only [he, ← ofReal_integral_eq_lintegral_ofReal (exp_int _ hz.le)
      (Eventually.of_forall fun s => (Real.exp_pos (-(s:ℝ)*z)).le), h z hz]

private def measureEval (μ : Measure ℝ≥0) (T : ℝ → X →L[ℂ] X) (x : X) : X :=
  ∫ s : ℝ≥0, T (s : ℝ) x ∂μ

private theorem orbit_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : Integrable (fun s : ℝ≥0 => T (s : ℝ) x) μ :=
  Integrable.of_bound (orbit_continuous hT x).aestronglyMeasurable _
    (Eventually.of_forall fun s => orbit_norm hT s.2 x)

private theorem measureEval_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    ‖measureEval μ T x‖ ≤ μ.real univ * (semigroupBound T * ‖x‖) := by
  calc _ ≤ ∫ s : ℝ≥0, ‖T (s : ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
       _ ≤ ∫ _ : ℝ≥0, semigroupBound T * ‖x‖ ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
            (Eventually.of_forall fun s => orbit_norm hT s.2 x)
       _ = _ := by rw [integral_const, smul_eq_mul]

-- Represent a signed measure by the difference of two finite positive measures.
private structure RealKernel where
  pos : Measure ℝ≥0
  neg : Measure ℝ≥0
  finite_pos : IsFiniteMeasure pos := by infer_instance
  finite_neg : IsFiniteMeasure neg := by infer_instance

attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg

private def RealKernel.value (k : RealKernel) (z : ℝ) : ℝ :=
  (∫ s, exponential z s ∂k.pos) - ∫ s, exponential z s ∂k.neg

private def RealKernel.eval (k : RealKernel) (T : ℝ → X →L[ℂ] X) (x : X) : X :=
  measureEval k.pos T x - measureEval k.neg T x

private def RealKernel.ofMeasure (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : RealKernel := ⟨μ, 0, inferInstance, inferInstance⟩

private theorem RealKernel.eval_eq_of_value_eq (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (h : ∀ z > (0 : ℝ), k.value z = l.value z) (x : X) :
    k.eval T x = l.eval T x := by
  have he : k.pos + l.neg = l.pos + k.neg := by
    apply pos_laplace_unique
    intro z hz
    rw [integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le),
      integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le)]
    have hh := h z hz
    unfold RealKernel.value at hh
    linarith
  have he' := congrArg (fun μ => measureEval μ T x) he
  unfold measureEval at he'
  rw [integral_add_measure (orbit_int _ hT x) (orbit_int _ hT x),
    integral_add_measure (orbit_int _ hT x) (orbit_int _ hT x)] at he'
  unfold RealKernel.eval measureEval
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he')

private def conv (μ ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  (μ.prod ν).map (fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2)

private instance (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (conv μ ν) := Measure.isFiniteMeasure_map _ _

private theorem positive_conv_value (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℝ} (_hz : 0 ≤ z) : ∫ s, exponential z s ∂conv μ ν =
      (∫ s, exponential z s ∂μ) * (∫ s, exponential z s ∂ν) := by
  rw [conv, integral_map (by fun_prop) (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable]
  simp_rw [show ∀ p : ℝ≥0 × ℝ≥0, exponential z (p.1 + p.2) = exponential z p.1 * exponential z p.2 from
    fun p => by simp only [exponential, NNReal.coe_add]; rw [← Real.exp_add]; congr 1; ring]
  exact integral_prod_mul _ _

private theorem positive_conv_eval (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval (conv μ ν) T x = measureEval μ T (measureEval ν T x) := by
  unfold measureEval conv
  rw [integral_map (by fun_prop) (orbit_continuous hT x).aestronglyMeasurable]
  have hc : Continuous (fun p : ℝ≥0 × ℝ≥0 => T ↑(p.1 + p.2) x) :=
    (orbit_continuous hT x).comp (continuous_fst.add continuous_snd)
  rw [integral_prod _ (Integrable.of_bound hc.aestronglyMeasurable _
    (Eventually.of_forall fun p : ℝ≥0 × ℝ≥0 => orbit_norm hT (p.1+p.2).2 x))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← (T (s : ℝ)).integral_comp_comm (orbit_int ν hT x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change T ((s : ℝ) + (t : ℝ)) x = T (s : ℝ) (T (t : ℝ) x)
  exact time_add hT s.2 t.2 x

private theorem measureEval_add_measure (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval (μ + ν) T x = measureEval μ T x + measureEval ν T x :=
  integral_add_measure (orbit_int μ hT x) (orbit_int ν hT x)

private theorem measureEval_add (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    measureEval μ T (x + y) = measureEval μ T x + measureEval μ T y := by
  simp only [measureEval, map_add, integral_add (orbit_int μ hT x) (orbit_int μ hT y)]

private theorem measureEval_sub (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    measureEval μ T (x - y) = measureEval μ T x - measureEval μ T y := by
  simp only [measureEval, map_sub, integral_sub (orbit_int μ hT x) (orbit_int μ hT y)]

private theorem measureEval_smul (μ : Measure ℝ≥0) (T : ℝ → X →L[ℂ] X) (c : ℂ) (x : X) :
    measureEval μ T (c • x) = c • measureEval μ T x := by
  simp only [measureEval, map_smul, integral_smul]

private def RealKernel.mul (k l : RealKernel) : RealKernel :=
  ⟨conv k.pos l.pos + conv k.neg l.neg, conv k.pos l.neg + conv k.neg l.pos, inferInstance, inferInstance⟩

private theorem RealKernel.value_mul (k l : RealKernel) {z : ℝ} (hz : 0 ≤ z) :
    (k.mul l).value z = k.value z * l.value z := by
  simp only [RealKernel.mul, RealKernel.value, integral_add_measure (exp_int _ hz) (exp_int _ hz),
    positive_conv_value _ _ hz]
  ring

private theorem RealKernel.eval_mul (k l : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (k.mul l).eval T x = k.eval T (l.eval T x) := by
  simp only [RealKernel.mul, RealKernel.eval, measureEval_add_measure _ _ hT,
    positive_conv_eval _ _ hT x, measureEval_sub _ hT]
  abel

private theorem RealKernel.eval_comm (k l : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    k.eval T (l.eval T x) = l.eval T (k.eval T x) := by
  rw [← k.eval_mul l hT, ← l.eval_mul k hT]
  exact (k.mul l).eval_eq_of_value_eq (l.mul k) hT
    (fun z hz => by rw [k.value_mul l hz.le, l.value_mul k hz.le, mul_comm]) x
private theorem RealKernel.eval_sub (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    k.eval T (x-y) = k.eval T x - k.eval T y := by
  simp only [RealKernel.eval, measureEval_sub _ hT]
  abel

private theorem RealKernel.eval_smul (k : RealKernel) (T : ℝ → X →L[ℂ] X) (c : ℂ) (x : X) :
    k.eval T (c • x) = c • k.eval T x := by
  simp only [RealKernel.eval, measureEval_smul, smul_sub]

private theorem RealKernel.eval_add (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x y : X) :
    k.eval T (x+y) = k.eval T x + k.eval T y := by
  simp only [RealKernel.eval, measureEval_add _ hT]
  abel

private theorem RealKernel.eval_bound (k : RealKernel) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    ‖k.eval T x‖ ≤ (k.pos.real univ + k.neg.real univ) * (semigroupBound T * ‖x‖) := by
  calc _ ≤ ‖measureEval k.pos T x‖ + ‖measureEval k.neg T x‖ := norm_sub_le _ _
       _ ≤ _ := by rw [add_mul]; exact add_le_add (measureEval_bound _ hT _) (measureEval_bound _ hT _)

-- Split the chosen complex density into real and imaginary signed kernels.
private theorem density_orbit_int (μ : Measure ℝ≥0) {c : ℝ≥0 → ℂ} (hc : Integrable c μ)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Integrable (fun s : ℝ≥0 => c s • T (s : ℝ) x) μ := by
  refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
    (hc.aestronglyMeasurable.smul (orbit_continuous hT x).aestronglyMeasurable) ?_
  exact .of_forall fun s => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (orbit_norm hT s.2 x) (norm_nonneg _)

private def densityKernel (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ) : RealKernel :=
  ⟨μ.withDensity (fun s => ENNReal.ofReal (c s)), μ.withDensity (fun s => ENNReal.ofReal (-c s)),
    isFiniteMeasure_withDensity_ofReal hc.2, isFiniteMeasure_withDensity_ofReal hc.neg.2⟩

private theorem densityKernel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ≥0} {c : ℝ≥0 → ℝ} (hc : Integrable c μ) {f : ℝ≥0 → E}
    (hp : Integrable (fun s => max (c s) 0 • f s) μ)
    (hn : Integrable (fun s => max (-c s) 0 • f s) μ) :
    (∫ s, f s ∂(densityKernel μ c hc).pos) - (∫ s, f s ∂(densityKernel μ c hc).neg) =
      ∫ s, c s • f s ∂μ := by
  simp only [densityKernel]
  have hp' : AEMeasurable (fun s => ENNReal.ofReal (c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.aemeasurable
  have hn' : AEMeasurable (fun s => ENNReal.ofReal (-c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.neg.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp' (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hn' (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  rw [← integral_sub hp hn]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← sub_smul, max_zero_sub_eq_self]

private theorem densityKernel_value (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {z : ℝ} (hz : 0 ≤ z) : (densityKernel μ c hc).value z = ∫ s, c s * exponential z s ∂μ := by
  apply densityKernel_integral hc
  · refine hc.norm.mono' ((hc.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (le_abs_self _) (abs_nonneg _))
  · refine hc.norm.mono' ((hc.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (-c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (neg_le_abs _) (abs_nonneg _))

private theorem densityKernel_eval (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (densityKernel μ c hc).eval T x = ∫ s, c s • T (s : ℝ) x ∂μ := by
  apply densityKernel_integral hc
  · refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
      ((hc.aemeasurable.max aemeasurable_const).aestronglyMeasurable.smul
        (orbit_continuous hT x).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _)) (orbit_norm hT s.2 x)
      (norm_nonneg _) (abs_nonneg _)
  · refine (hc.norm.mul_const (semigroupBound T * ‖x‖)).mono'
      ((hc.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable.smul
        (orbit_continuous hT x).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _)) (orbit_norm hT s.2 x)
      (norm_nonneg _) (abs_nonneg _)

private theorem kernelOfRep {f : ℂ → ℂ} {d} (hd : FiniteRep f d)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) : ∃ kr ki : RealKernel,
    (∀ z > (0 : ℝ), kr.value z = (f (z : ℂ)).re ∧ ki.value z = (f (z : ℂ)).im) ∧
    ∀ x : X, (∫ s, d.2 s • T (s : ℝ) x ∂d.1) = kr.eval T x + Complex.I • ki.eval T x := by
  classical
  have : IsFiniteMeasure d.1 := hd.1
  have hRe : Integrable (fun s => (d.2 s).re) d.1 := Complex.reCLM.integrable_comp hd.2.1
  have hIm : Integrable (fun s => (d.2 s).im) d.1 := Complex.imCLM.integrable_comp hd.2.1
  let kr := densityKernel d.1 (fun s => (d.2 s).re) hRe
  let ki := densityKernel d.1 (fun s => (d.2 s).im) hIm
  refine ⟨kr, ki, ?_, ?_⟩
  · intro z hz
    have he := (hd.2.2 (z : ℂ) (by simpa using hz)).2
    have hi := (hd.2.2 (z : ℂ) (by simpa using hz)).1
    have hexp (s : ℝ≥0) : Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) = (exponential z s : ℂ) := by
      unfold exponential
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    constructor
    · rw [show kr.value z = ∫ s, (d.2 s).re * exponential z s ∂d.1 from densityKernel_value _ _ hRe hz.le]
      have hr := congrArg Complex.reCLM he
      rw [← Complex.reCLM.integral_comp_comm hi] at hr
      calc _ = ∫ s, Complex.reCLM (Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) * d.2 s) ∂d.1 := by
                  refine integral_congr_ae (.of_forall fun s => ?_)
                  dsimp only
                  rw [hexp]
                  simp [mul_comm]
           _ = _ := hr.symm
    · rw [show ki.value z = ∫ s, (d.2 s).im * exponential z s ∂d.1 from densityKernel_value _ _ hIm hz.le]
      have hr := congrArg Complex.imCLM he
      rw [← Complex.imCLM.integral_comp_comm hi] at hr
      calc _ = ∫ s, Complex.imCLM (Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) * d.2 s) ∂d.1 := by
                  refine integral_congr_ae (.of_forall fun s => ?_)
                  dsimp only
                  rw [hexp]
                  simp [mul_comm]
           _ = _ := hr.symm
  · intro x
    change (∫ s, d.2 s • T (s : ℝ) x ∂d.1) = _
    have hsplit : ∀ s : ℝ≥0, d.2 s • T (s : ℝ) x =
        ((d.2 s).re : ℂ) • T (s : ℝ) x + Complex.I • (((d.2 s).im : ℂ) • T (s : ℝ) x) := by
      intro s
      rw [← mul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]
    simp_rw [hsplit]
    have hire : Integrable (fun s => ((d.2 s).re : ℂ) • T (s : ℝ) x) d.1 :=
      density_orbit_int _ (Complex.ofRealCLM.integrable_comp hRe) hT x
    have hiim : Integrable (fun s => ((d.2 s).im : ℂ) • T (s : ℝ) x) d.1 :=
      density_orbit_int _ (Complex.ofRealCLM.integrable_comp hIm) hT x
    have hiim' : Integrable (fun s => Complex.I • (((d.2 s).im : ℂ) • T (s : ℝ) x)) d.1 :=
      Integrable.smul Complex.I hiim
    rw [integral_add hire hiim', integral_smul]
    change (∫ s, (d.2 s).re • T (s : ℝ) x ∂d.1) + Complex.I • (∫ s, (d.2 s).im • T (s : ℝ) x ∂d.1) = _
    rw [← densityKernel_eval _ _ hRe hT x, ← densityKernel_eval _ _ hIm hT x]

private def complexExponential (z : ℂ) (s : ℝ≥0) : ℂ := Complex.exp (-((s : ℝ) : ℂ) * z)

private theorem complexExp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (complexExponential z) μ := by
  refine Integrable.of_bound (by fun_prop [complexExponential]) 1 (.of_forall fun s => ?_)
  rw [complexExponential, Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg s.2 hz

private def RealKernel.symbol (k : RealKernel) (z : ℂ) : ℂ :=
  (∫ s, complexExponential z s ∂k.pos) - ∫ s, complexExponential z s ∂k.neg

private theorem RealKernel.symbol_ofReal (k : RealKernel) (z : ℝ) :
    k.symbol (z : ℂ) = (k.value z : ℂ) := by
  have h (s : ℝ≥0) : complexExponential (z : ℂ) s = (exponential z s : ℂ) := by
    rw [complexExponential, exponential, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [RealKernel.symbol, RealKernel.value, h, Complex.ofReal_sub, integral_complex_ofReal]

private theorem RealKernel.symbol_mul (k l : RealKernel) {z : ℂ} (hz : 0 ≤ z.re) :
    (k.mul l).symbol z = k.symbol z * l.symbol z := by
  have hp (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      ∫ s, complexExponential z s ∂conv μ ν =
        (∫ s, complexExponential z s ∂μ) * (∫ s, complexExponential z s ∂ν) := by
    rw [conv, integral_map (by fun_prop)
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable]
    simp_rw [show ∀ p : ℝ≥0 × ℝ≥0, complexExponential z (p.1 + p.2) =
      complexExponential z p.1 * complexExponential z p.2 from fun p => by
        simp only [complexExponential, NNReal.coe_add, Complex.ofReal_add]
        rw [← Complex.exp_add]; congr 1; ring]
    exact integral_prod_mul _ _
  simp only [RealKernel.mul, RealKernel.symbol, integral_add_measure (complexExp_int _ hz)
    (complexExp_int _ hz), hp]
  ring

private theorem norm_complexExp {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg hs hz
private theorem laplaceImage_finiteRep {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩
private def RealKernel.plus (k l : RealKernel) : RealKernel :=
  ⟨k.pos + l.pos, k.neg + l.neg, inferInstance, inferInstance⟩

private theorem RealKernel.plus_symbol (k l : RealKernel) {z : ℂ} (hz : 0 ≤ z.re) :
    (k.plus l).symbol z = k.symbol z + l.symbol z := by
  simp only [RealKernel.plus, RealKernel.symbol,
    integral_add_measure (complexExp_int _ hz) (complexExp_int _ hz)]
  abel

private theorem RealKernel.plus_eval (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : (k.plus l).eval T x = k.eval T x + l.eval T x := by
  simp only [RealKernel.plus, RealKernel.eval, measureEval_add_measure _ _ hT]
  abel

private theorem RealKernel.laplaceImage (k : RealKernel) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → f z = k.symbol z) : LaplaceImage f := by
  let μ := k.pos + k.neg
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (k.pos + k.neg))
  have hp : k.pos ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : k.neg ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p : ℝ≥0 → ℂ := fun s => ((k.pos.rnDeriv μ s).toReal : ℂ)
  let n : ℝ≥0 → ℂ := fun s => ((k.neg.rnDeriv μ s).toReal : ℂ)
  have hip : Integrable p μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  have hin : Integrable n μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  refine ⟨μ, fun s => p s - n s, inferInstance, hip.sub hin, fun z hz => ?_⟩
  have hbound : ∀ s, ‖complexExponential z s‖ ≤ 1 := fun s => norm_complexExp hz.le s.2
  have hm : Continuous (complexExponential z) := by fun_prop [complexExponential]
  have hint (d : ℝ≥0 → ℂ) (hd : Integrable d μ) :
      Integrable (fun s => complexExponential z s * d s) μ := by
    refine hd.norm.mono' (hm.aestronglyMeasurable.mul hd.aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound s)
  refine ⟨hint _ (hip.sub hin), ?_⟩
  rw [hf z hz, RealKernel.symbol]
  change _ = ∫ s, complexExponential z s * (p s - n s) ∂μ
  simp only [mul_sub]
  rw [integral_sub (hint p hip) (hint n hin)]
  rw [← Measure.withDensity_rnDeriv_eq _ _ hp, ← Measure.withDensity_rnDeriv_eq _ _ hn,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
  simp only [p, n, Complex.real_smul, mul_comm]

private theorem changeRep {f : ℂ → ℂ} {μ : Measure ℝ≥0} {c : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hm : μ ≪ ν) :
    FiniteRep f (ν, fun s => (μ.rnDeriv ν s).toReal • c s) := by
  haveI : IsFiniteMeasure μ := h.1
  refine ⟨inferInstanceAs (IsFiniteMeasure ν), (integrable_rnDeriv_smul_iff hm).mpr h.2.1, ?_⟩
  intro z hz
  simp only [mul_smul_comm]
  exact ⟨(integrable_rnDeriv_smul_iff hm).mpr (h.2.2 z hz).1,
    (h.2.2 z hz).2.trans (integral_rnDeriv_smul hm).symm⟩

private theorem repSum {f g : ℂ → ℂ} {μ : Measure ℝ≥0} {c d : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (k : FiniteRep g (μ,d)) :
    FiniteRep (f+g) (μ,fun s => c s + d s) := by
  refine ⟨h.1,h.2.1.add k.2.1, fun z hz => ?_⟩
  obtain ⟨hi,he⟩ := h.2.2 z hz
  obtain ⟨ki,ke⟩ := k.2.2 z hz
  simp only [Pi.add_apply, mul_add]
  exact ⟨hi.add ki, (congrArg₂ (· + ·) he ke).trans (integral_add hi ki).symm⟩

private theorem commonRep {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    ∃ (μ : Measure ℝ≥0) (c d : ℝ≥0 → ℂ), FiniteRep f (μ,c) ∧ FiniteRep g (μ,d) := by
  obtain ⟨μ,c,hμ,hc,hr⟩ := hf
  obtain ⟨ν,d,hν,hd,hs⟩ := hg
  exact ⟨μ+ν,_,_,changeRep (μ := μ) (c := c) ⟨hμ,hc,hr⟩ _
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    changeRep (μ := ν) (c := d) ⟨hν,hd,hs⟩ _
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩

private theorem repImage {f : ℂ → ℂ} {d} (h : FiniteRep f d) : LaplaceImage f :=
  ⟨d.1,d.2,h⟩

private theorem imAdd {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    LaplaceImage (f+g) := by
  obtain ⟨μ,c,d,h,k⟩ := commonRep hf hg
  exact repImage (repSum h k)

private theorem repScalar {f : ℂ → ℂ} {μ : Measure ℝ≥0} {c : ℝ≥0 → ℂ}
    (h : FiniteRep f (μ,c)) (a : ℂ) :
    FiniteRep (a • f) (μ, fun s => a * c s) := by
  refine ⟨h.1, h.2.1.const_mul a, fun z hz => ?_⟩
  obtain ⟨hi,he⟩ := h.2.2 z hz
  simp only [Pi.smul_apply, smul_eq_mul, he, mul_left_comm _ a, integral_const_mul]
  exact ⟨hi.const_mul _,trivial⟩

private theorem imScalar {f : ℂ → ℂ} (hf : LaplaceImage f) (a : ℂ) :
    LaplaceImage (a • f) := by
  obtain ⟨⟨μ,c⟩,h⟩ := laplaceImage_finiteRep hf
  exact repImage (repScalar h a)

private theorem repOne : FiniteRep 1 (Measure.dirac 0, fun _ => 1) := by
  refine ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac (0:ℝ≥0))),integrable_const _,fun z _ => ?_⟩
  simp [integrable_dirac]

private theorem imCongr {f g : ℂ → ℂ} (hf : LaplaceImage f)
    (he : ∀ z : ℂ, 0 < z.re → g z = f z) : LaplaceImage g := by
  obtain ⟨μ,c,hμ,hc,hr⟩ := hf
  exact ⟨μ,c,hμ,hc,fun z hz => ⟨(hr z hz).1, (he z hz).trans (hr z hz).2⟩⟩

private theorem densitySymbol (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    (densityKernel μ c hc).symbol z = ∫ s, (c s : ℂ) * complexExponential z s ∂μ := by
  change _ = ∫ s, c s • complexExponential z s ∂μ
  have hi (d : ℝ≥0 → ℝ) (h : Integrable d μ) :
      Integrable (fun s => max (d s) 0 • complexExponential z s) μ := by
    have h' : Integrable (fun s => max (d s) 0) μ := by
      refine h.norm.mono' (h.aemeasurable.max aemeasurable_const).aestronglyMeasurable (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine h'.norm.mono' (h'.aestronglyMeasurable.smul
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable) ?_
    exact .of_forall fun s => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexExp hz s.2)
  exact densityKernel_integral hc (hi _ hc) (hi _ hc.neg)

private def paired (k l : RealKernel) : ℂ → ℂ := k.symbol + Complex.I • l.symbol

private theorem pairedImage (k l : RealKernel) : LaplaceImage (paired k l) :=
  imAdd (k.laplaceImage fun _ _ => rfl) (imScalar (l.laplaceImage fun _ _ => rfl) _)

private theorem splitImage {f : ℂ → ℂ} (hf : LaplaceImage f) :
    ∃ k l : RealKernel, ∀ z : ℂ, 0 < z.re → f z = paired k l z := by
  obtain ⟨μ,c,hμ,hc,h⟩ := hf
  have hr : Integrable (fun s => (c s).re) μ := Complex.reCLM.integrable_comp hc
  have hi : Integrable (fun s => (c s).im) μ := Complex.imCLM.integrable_comp hc
  refine ⟨densityKernel μ _ hr,densityKernel μ _ hi,fun z hz => ?_⟩
  have hi' (d : ℝ≥0 → ℝ) (hd : Integrable d μ) :
      Integrable (fun s => (d s : ℂ) * complexExponential z s) μ := by
    have hh : Integrable (fun s => (d s : ℂ)) μ := Complex.ofRealCLM.integrable_comp hd
    refine hh.norm.mono' (hh.aestronglyMeasurable.mul
      (by fun_prop [complexExponential] : Continuous (complexExponential z)).aestronglyMeasurable) ?_
    exact .of_forall fun s => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexExp hz.le s.2)
  rw [(h z hz).2, paired, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    densitySymbol _ _ _ hz.le, densitySymbol _ _ _ hz.le, ← integral_const_mul,
    ← integral_add (hi' _ hr) ((hi' _ hi).const_mul _)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [complexExponential]
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im, mul_comm]

private def flipK (k : RealKernel) : RealKernel := ⟨k.neg,k.pos,inferInstance,inferInstance⟩

private theorem imMul {f g : ℂ → ℂ} (hf : LaplaceImage f) (hg : LaplaceImage g) :
    LaplaceImage (f*g) := by
  obtain ⟨k,l,h⟩ := splitImage hf
  obtain ⟨p,q,j⟩ := splitImage hg
  apply imCongr (pairedImage ((k.mul p).plus (flipK (l.mul q))) ((k.mul q).plus (l.mul p)))
  intro z hz
  have hn (w : RealKernel) : (flipK w).symbol z = - w.symbol z := by
    simp [flipK, RealKernel.symbol]
  simp only [Pi.mul_apply,h z hz,j z hz,paired,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    RealKernel.plus_symbol _ _ hz.le,hn,RealKernel.symbol_mul _ _ hz.le]
  linear_combination (l.symbol z * q.symbol z) * Complex.I_sq
private def nonnegativeMap (μ : Measure ℝ) : Measure ℝ≥0 := μ.map Real.toNNReal

private instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (nonnegativeMap μ) :=
  Measure.isFiniteMeasure_map _ _

private theorem nonnegativeMap_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂nonnegativeMap μ = ∫ s : ℝ, f s ∂μ := by
  have h : Continuous (fun s : ℝ≥0 => f (s : ℝ)) := hf.comp_continuous NNReal.continuous_coe fun s => s.2
  rw [nonnegativeMap, integral_map measurable_real_toNNReal.aemeasurable h.aestronglyMeasurable]
  exact integral_congr_ae (hμ.mono fun s hs => by simp [Real.coe_toNNReal s hs])

private def complexLaplace (μ : Measure ℝ≥0) (z : ℂ) : ℂ := ∫ s, complexExponential z s ∂μ

private def atom (c : ℝ) (s : ℝ≥0) : Measure ℝ≥0 := ENNReal.ofReal c • Measure.dirac s
private instance (c : ℝ) (s : ℝ≥0) : IsFiniteMeasure (atom c s) :=
  ⟨by simp [atom]⟩

private theorem atom_laplace {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (z : ℂ) :
    complexLaplace (atom c s) z = (c : ℂ) * complexExponential z s := by
  rw [atom, complexLaplace, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, Complex.real_smul]

private theorem atom_eval {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (T : ℝ → X →L[ℂ] X) (x : X) :
    measureEval (atom c s) T x = c • T (s : ℝ) x := by
  rw [atom, measureEval, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc]

private theorem atom_mass {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) : (atom c s).real univ = c := by
  simp [atom, measureReal_def, ENNReal.toReal_ofReal hc]

private theorem add_mass (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).real univ = μ.real univ + ν.real univ := by
  simp only [measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem nonnegativeMap_mass (μ : Measure ℝ) : (nonnegativeMap μ).real univ = μ.real univ := by
  rw [measureReal_def, measureReal_def, nonnegativeMap,
    Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ]

private def window (a b : ℝ) : Measure ℝ≥0 := nonnegativeMap (volume.restrict (Ioc a b))

private instance (a b : ℝ) : IsFiniteMeasure (window a b) := inferInstanceAs
  (IsFiniteMeasure (nonnegativeMap (volume.restrict (Ioc a b))))

private theorem window_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂window a b = ∫ u in a..b, f u := by
  rw [window, nonnegativeMap_integral _ hf, intervalIntegral.integral_of_le hab]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ha.trans hs.1.le

private def averageMeasure (t : ℝ) : Measure ℝ≥0 := ENNReal.ofReal t⁻¹ • window 0 t

private instance (t : ℝ) : IsFiniteMeasure (averageMeasure t) :=
  ⟨by
    simp only [averageMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem average_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {t : ℝ} (ht : 0 < t) (x : X) :
    measureEval (averageMeasure t) T x = continuousCesaro T t x := by
  rw [measureEval, averageMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    window_integral (hT.2 x) le_rfl ht.le, continuousCesaro, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le, ← Complex.ofReal_inv, Complex.coe_smul]

private theorem exp_interval (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    (∫ u in a..b, Complex.exp (-(u : ℂ) * z)) =
      (Complex.exp (-(a : ℂ) * z) - Complex.exp (-(b : ℂ) * z)) / z := by
  let F : ℝ → ℂ := fun u => -(Complex.exp (-(u : ℂ) * z)) / z
  have hF (u : ℝ) : HasDerivAt F (Complex.exp (-(u : ℂ) * z)) u := by
    have hg : HasDerivAt (fun v : ℝ => -(v : ℂ) * z) (-z) u := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.neg.mul_const z :
        HasDerivAt (fun v : ℝ => -(Complex.ofRealCLM v) * z) (-1 * z) u)
    have he : -(Complex.exp (-(u : ℂ) * z) * -z) / z = Complex.exp (-(u : ℂ) * z) := by
      field_simp
    rw [← he]
    exact hg.cexp.neg.div_const z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * z)).intervalIntegrable _ _)]
  unfold F
  ring

private theorem exp_on_positive (z : ℂ) : ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (Ici 0) :=
  (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z))).continuousOn

private theorem average_laplace {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    complexLaplace (averageMeasure t) z = cesaroSymbol t z := by
  rw [complexLaplace, averageMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  change t⁻¹ • (∫ s : ℝ≥0, Complex.exp (-((s : ℝ) : ℂ) * z) ∂window 0 t) = _
  rw [window_integral (exp_on_positive z) le_rfl ht.le, exp_interval z hz, cesaroSymbol, if_neg hz,
    Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  ring

private def endpointDifference (t : ℝ≥0) : RealKernel := ⟨Measure.dirac 0, Measure.dirac t, inferInstance, inferInstance⟩

private theorem endpoint_symbol (t : ℝ≥0) (z : ℂ) :
    (endpointDifference t).symbol z = 1 - Complex.exp (-((t : ℝ) : ℂ) * z) := by
  simp [endpointDifference, RealKernel.symbol, complexExponential]

private theorem endpoint_eval (t : ℝ≥0) {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    (endpointDifference t).eval T x = x - T (t : ℝ) x := by
  simp [endpointDifference, RealKernel.eval, measureEval, time_zero hT]

private theorem ofMeasure_symbol (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (z : ℂ) :
    (RealKernel.ofMeasure μ).symbol z = complexLaplace μ z := by
  simp [RealKernel.ofMeasure, RealKernel.symbol, complexLaplace]

private theorem ofMeasure_eval (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (T : ℝ → X →L[ℂ] X) (x : X) :
    (RealKernel.ofMeasure μ).eval T x = measureEval μ T x := by
  simp [RealKernel.ofMeasure, RealKernel.eval, measureEval]

private def weightedVolume := volume.withDensity (fun u : ℝ => ENNReal.ofReal (Real.exp (-u)))
private def resolventMeasure := nonnegativeMap (weightedVolume.restrict (Ioi 0))

private instance : IsFiniteMeasure resolventMeasure := by
  have H : IsFiniteMeasure (weightedVolume.restrict (Ioi 0)) := by
    constructor
    rw [Measure.restrict_apply_univ, weightedVolume, withDensity_apply _ measurableSet_Ioi]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  exact inferInstanceAs (IsFiniteMeasure (nonnegativeMap (weightedVolume.restrict (Ioi 0))))

private theorem resolvent_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂resolventMeasure = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • f s := by
  unfold resolventMeasure
  rw [nonnegativeMap_integral _ hf ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => hs.le)]
  rw [weightedVolume, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem resolvent_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    measureEval resolventMeasure T x = semigroupResolventOne T x := by
  rw [measureEval, resolvent_integral (hT.2 x), semigroupResolventOne]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← Complex.coe_smul, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem resolvent_laplace {z : ℂ} (hz : 0 < z.re) :
    complexLaplace resolventMeasure z = (1 + z)⁻¹ := by
  rw [complexLaplace, show (complexExponential z) = fun s : ℝ≥0 => Complex.exp (-((s : ℝ) : ℂ) * z) from rfl,
    resolvent_integral (exp_on_positive z)]
  have he (s : ℝ) : Real.exp (-s) • Complex.exp (-(s : ℂ) * z) = Complex.exp (-(1 + z) * (s : ℂ)) := by
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]; congr 1; ring
  simp_rw [he]
  have hZ : (1 + z).re > 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi (a := -(1 + z)) (c := 0) (by simp; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private def resolventKernel : RealKernel := RealKernel.ofMeasure resolventMeasure

private theorem resolventKernel_symbol (z : ℂ) (hz : 0 < z.re) :
    resolventKernel.symbol z = (1 + z)⁻¹ := (ofMeasure_symbol _ _).trans (resolvent_laplace hz)

private theorem resolventKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    resolventKernel.eval T x = semigroupResolventOne T x := (ofMeasure_eval _ _ _).trans (resolvent_eval hT x)

private theorem average_resolvent {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {t : ℝ} (ht : 0 < t) (w : X) :
    continuousCesaro T t (semigroupResolventOne T w) +
      t⁻¹ • (semigroupResolventOne T w - T t (semigroupResolventOne T w)) =
        continuousCesaro T t w := by
  let C := RealKernel.ofMeasure (averageMeasure t)
  let E := endpointDifference t.toNNReal
  let R := resolventKernel
  have hC (z : ℂ) (hz : 0 < z.re) : C.symbol z = cesaroSymbol t z := by
    exact (ofMeasure_symbol _ _).trans (average_laplace ht (by rintro rfl; simp at hz))
  have hE (z : ℂ) : E.symbol z = 1 - Complex.exp (-(t : ℂ) * z) := by
    rw [endpoint_symbol, Real.coe_toNNReal _ ht.le]
  let F : RealKernel := ⟨ENNReal.ofReal t⁻¹ • E.pos, ENNReal.ofReal t⁻¹ • E.neg,
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩
  have hF (z : ℂ) : F.symbol z = (t:ℂ)⁻¹ * E.symbol z := by
    simp only [F, RealKernel.symbol, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
      Complex.real_smul, Complex.ofReal_inv, mul_sub]
  have hFe (w : X) : F.eval T w = t⁻¹ • (w - T t w) := by
    simp only [F, RealKernel.eval, measureEval, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
    rw [← smul_sub]
    congr 1
    change E.eval T w = _
    rw [endpoint_eval _ hT, Real.coe_toNNReal _ ht.le]
  have := C.finite_pos
  have := C.finite_neg
  have := F.finite_pos
  have := F.finite_neg
  let S : RealKernel := ⟨C.pos + F.pos, C.neg + F.neg, inferInstance, inferInstance⟩
  have hS (z : ℂ) (hz : 0 < z.re) : S.symbol z = C.symbol z + F.symbol z := by
    simp only [S, RealKernel.symbol, integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le)]
    ring
  have hSe (w : X) : S.eval T w = C.eval T w + F.eval T w := by
    simp only [S, RealKernel.eval, measureEval_add_measure _ _ hT]
    abel
  have hSC : ∀ z > (0 : ℝ), (S.mul R).value z = C.value z := by
    intro z hz
    have hz' : 0 < (z : ℂ).re := by simpa using hz
    apply Complex.ofReal_injective
    rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal, RealKernel.symbol_mul _ _ hz'.le,
      hS _ hz', hF, hC _ hz', hE, resolventKernel_symbol _ hz', cesaroSymbol]
    have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have h1 : (1 + (z : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + z ≠ 0)
    rw [if_neg hz0]
    field_simp
  have h := (S.mul R).eval_eq_of_value_eq C hT hSC w
  rw [RealKernel.eval_mul _ _ hT, resolventKernel_eval hT, hSe, hFe] at h
  simpa only [C, ofMeasure_eval, average_eval hT ht] using h

private theorem cesaro_zero_limit {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    Tendsto (fun t => continuousCesaro T t x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousWithinAt (fun s => T s x) (Ici 0) 0 := hT.2 x 0 (by simp)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht' : 0 < t := ht.1
  have hint : IntervalIntegrable (fun s => T s x) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht'.le]
      exact (hT.2 x).mono Icc_subset_Ici_self)
  rw [dist_eq_norm, continuousCesaro, ← Complex.ofReal_inv, Complex.coe_smul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht'.le]
  have hsub : t⁻¹ • (∫ s in (0 : ℝ)..t, T s x) - x =
      t⁻¹ • ∫ s in (0 : ℝ)..t, (T s x - x) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => T s x - x) (C := ε / 2) (a := 0) (b := t)
  have h (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖T s x - x‖ ≤ ε / 2 := by
    rw [uIoc_of_le ht'.le] at hs
    have htiny : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt ht.2
    exact le_of_lt (by simpa only [time_zero hT, dist_eq_norm] using hsmall hs.1.le htiny)
  have H := mul_le_mul_of_nonneg_left (hb h) (inv_nonneg.mpr ht'.le)
  rw [sub_zero, abs_of_pos ht'] at H
  calc _ ≤ t⁻¹ * (ε / 2 * t) := H
       _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ ht'.ne', mul_one]
       _ < ε := half_lt_self hε

private theorem resolvent_injective {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) :
    Function.Injective (resolventKernel.eval T) := by
  intro x y hxy
  have hz : semigroupResolventOne T (x - y) = 0 := by
    rw [← resolventKernel_eval hT, RealKernel.eval_sub _ hT, hxy, sub_self]
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (cesaro_zero_limit hT (x - y))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  simpa [hz, continuousCesaro] using (average_resolvent hT ht (x-y))

-- Adapted from fizzyinc3, Prove2Me submission 48566e30-da0b-4803-8327-2c7ac665563f (Apache-2.0).
private theorem g73o_inv_sq_int : IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(1 + t)⁻¹) (l := 0)
    ?_ ?_ ?_ ?_
  · exact ((continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num)).neg.continuousWithinAt
  · intro t ht
    have ht' : (0 : ℝ) < t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    have := (((hasDerivAt_id t).const_add 1).inv h1).neg
    refine this.congr_deriv ?_
    simp only [id, neg_div, neg_neg, one_div]
  · intro t _; positivity
  · have : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    simpa using this.neg


private def lk (p : ℝ × ℝ) := (((1+p.1)^2)⁻¹ * p.1) * Real.exp (-p.1 * p.2)
private def axes : Measure ℝ := volume.restrict (Ioi 0)
private instance : SFinite axes := by unfold axes; infer_instance

private theorem lkInt : Integrable lk (axes.prod axes) := by
  apply (integrable_prod_iff (by fun_prop [lk])).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0) (((1+t)^2)⁻¹*t)
  · refine Integrable.congr g73o_inv_sq_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hn (s : ℝ) : 0 ≤ lk (t,s) := by unfold lk; dsimp; positivity
    simp only [Real.norm_of_nonneg (hn _)]
    simp only [lk,axes]
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos ht)]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
    field_simp

private def mixLog (z : ℂ) :=
  ∫ t in Ioi (0:ℝ), (↑(((1+t)^2)⁻¹ * t) : ℂ) * (z+t)⁻¹

private theorem lkPair (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun p => lk p • complexExponential z p.2.toNNReal) (axes.prod axes) := by
  refine lkInt.norm.mono' (by fun_prop [lk,complexExponential]) (.of_forall fun p => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_complexExp hz.le p.2.toNNReal.2)

private theorem lkSlice (z : ℂ) (hz : 0 < z.re) (t : ℝ) (ht : 0 < t) :
    (∫ s, lk (t,s) • complexExponential z s.toNNReal ∂axes) =
    (↑(((1+t)^2)⁻¹ * t) : ℂ) * (z+t)⁻¹ := by
  have h : (∫ s, lk (t,s) • complexExponential z s.toNNReal ∂axes) =
      ∫ s in Ioi (0:ℝ), (↑(((1+t)^2)⁻¹ * t) : ℂ) * Complex.exp (-(z+t)*(s:ℂ)) := by
    unfold axes
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp only [lk,complexExponential,Complex.real_smul,Real.coe_toNNReal _ (le_of_lt hs),
      Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    ring
  rw [h,integral_const_mul,integral_exp_mul_complex_Ioi (a := -(z+t)) (by simp; linarith)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]

private theorem mixLogIm : LaplaceImage mixLog := by
  let μ := axes.prod axes
  let ν := μ.withDensity (fun p => ENNReal.ofReal (lk p))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal lkInt.2
  let φ := fun p : ℝ × ℝ => p.2.toNNReal
  have hm : Measurable φ := measurable_real_toNNReal.comp measurable_snd
  refine ⟨ν.map φ,fun _ => 1,inferInstance,integrable_const _,fun z hz => ?_⟩
  simp only [mul_one]
  refine ⟨complexExp_int _ hz.le,?_⟩
  change mixLog z = ∫ s, complexExponential z s ∂ν.map φ
  rw [integral_map hm.aemeasurable (complexExp_int _ hz.le).aestronglyMeasurable]
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop [lk])
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp : ∀ᵐ p ∂μ, 0 ≤ lk p := by
    have h : ∀ᵐ t ∂axes, 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := axes)).ae h] with p hp
    unfold lk
    exact mul_nonneg (mul_nonneg (by positivity) hp.le) (Real.exp_pos _).le
  refine Eq.trans ?_ (integral_congr_ae (μ := μ)
    (f := fun p => lk p • complexExponential z (φ p))
    (hp.mono fun p h => by simp [ENNReal.toReal_ofReal h]))
  rw [integral_prod _ (lkPair z hz)]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (lkSlice z hz t ht).symm)

private def res (z : ℂ) := (1 + z)⁻¹
private def logA (z : ℂ) := z * logarithmicStieltjes z / (1 + z)
private def logB (z : ℂ) := (z - 1) / (z + 1)

private theorem logAIm (hr : LaplaceImage res) (hb : LaplaceImage logB) : LaplaceImage logA := by
  let F := fun t : ℝ => Complex.ofReal (((1+t)^2)⁻¹)
  have hi : Integrable F axes := Complex.ofRealCLM.integrable_comp g73o_inv_sq_int
  apply imCongr (imAdd (imScalar hr (∫ t, F t ∂axes)) (imMul hb mixLogIm))
  intro z hz
  have hJ : Integrable (fun t : ℝ => (↑(((1+t)^2)⁻¹ * t) : ℂ) * (z+t)⁻¹) axes := by
    refine (lkPair z hz).integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact lkSlice z hz t ht
  have hs := (logarithmic_stieltjes.2 z hz).2
  simp only [logA,hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mixLog]
  unfold axes at hi hJ ⊢
  rw [← integral_const_mul,← integral_div,← integral_mul_const,← integral_const_mul,
    ← integral_add (hi.mul_const _) (hJ.const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
  have ha : z + t ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  have hc : z + 1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  have hd : (1:ℂ) + t ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+t ≠ 0)
  simp only [res,logB,F,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_one,add_comm (1:ℂ) z]
  field_simp
  ring

private theorem resRep : FiniteRep res (resolventMeasure,fun _ => 1) := by
  refine ⟨inferInstanceAs (IsFiniteMeasure resolventMeasure),integrable_const _,fun z hz => ?_⟩
  simp only [mul_one]
  exact ⟨complexExp_int _ hz.le,(resolvent_laplace hz).symm⟩

private theorem resAct {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    hpEval T res x = semigroupResolventOne T x := by
  obtain ⟨B,hB,_,h⟩ := (hp_strong_integral T hT).1 res (repImage resRep)
  rw [hB,(h _ resRep x).2,← resolvent_eval hT]
  simp [measureEval]

private theorem regInj {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (hi : InjectiveGraph (negativeGenerator T)) : Function.Injective (hpEval T logRegularizer) := by
  have H := hp_strong_integral T hT
  have hu := repImage repOne
  have hr := repImage resRep
  let d : ℂ → ℂ := 1 + (-1:ℂ) • res
  have hd : LaplaceImage d := imAdd hu (imScalar hr _)
  have he : logRegularizer = res*d := by
    funext z
    simp only [logRegularizer,Pi.mul_apply,d,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,res]
    by_cases h : 1+z = 0
    · simp [h]
    · field_simp
      ring
  have ed (x : X) : hpEval T d x = x - semigroupResolventOne T x := by
    unfold d; rw [(H.2.2.1 _ _ hu (imScalar hr (-1)) x).1,H.2.2.2 _ _ hr,H.2.1,resAct hT,
      neg_one_smul,sub_eq_add_neg]
  have eq (x : X) : (semigroupResolventOne T x,hpEval T d x) ∈ negativeGenerator T := by
    change semigroupResolventOne T (semigroupResolventOne T x + hpEval T d x) = _
    rw [ed,add_sub_cancel]
  rw [he]
  intro x y h
  rw [(H.2.2.1 _ _ hr hd _).2.1,(H.2.2.1 _ _ hr hd _).2.1,resAct hT,resAct hT,
    ← resolventKernel_eval hT,← resolventKernel_eval hT] at h
  have k := resolvent_injective hT h
  have j := hi _ _ _ (eq x) (by rw [k]; exact eq y)
  rw [ed,ed,j] at k
  exact sub_left_inj.mp k

end KernelLaw
open KernelLaw
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
theorem solution (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T) :
    LaplaceImage (fun z => z * logarithmicStieltjes z / (1 + z)) ∧
    LaplaceImage (fun z : ℂ => (z - 1) / (z + 1)) ∧
    LaplaceImage (fun z : ℂ => z * Complex.log z / (1 + z) ^ 2) ∧
    LaplaceImage logRegularizer ∧
    (InjectiveGraph (negativeGenerator T) → HPRegularizer T Complex.log logRegularizer ∧
      HPRegularizable T Complex.log) := by
  have hu := repImage repOne
  have hr := repImage resRep
  have hn (z : ℂ) (hz : 0 < z.re) : 1 + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hb : LaplaceImage logB := by
    apply imCongr (imAdd hu (imScalar hr (-2)))
    intro z hz
    have h := hn z hz
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,logB,res,add_comm z 1]
    field_simp
    ring
  have ha := logAIm hr hb
  have hc : LaplaceImage (fun z : ℂ => z * Complex.log z / (1 + z) ^ 2) := by
    apply imCongr (imMul ha hb)
    intro z hz
    by_cases h : z = 1
    · simp [h,logB]
    have h' := hn z hz
    have h'' := sub_ne_zero.mpr h
    simp only [Pi.mul_apply,logA,logB,logarithmicStieltjes,if_neg h,add_comm z 1]
    field_simp
  have hd : LaplaceImage logRegularizer := by
    apply imCongr (imMul hr (imAdd hu (imScalar hr (-1))))
    intro z hz
    have h := hn z hz
    simp only [logRegularizer,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,res]
    field_simp
    ring
  refine ⟨ha,hb,hc,hd,fun hi => ?_⟩
  have hreg : HPRegularizer T Complex.log logRegularizer := by
    refine ⟨hd,imCongr hc ?_,regInj hT hi⟩
    intro z _
    simp only [Pi.mul_apply,logRegularizer,div_mul_eq_mul_div]
  exact ⟨hreg,fun z hz => (Complex.differentiableAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).differentiableWithinAt,_,hreg⟩
end
