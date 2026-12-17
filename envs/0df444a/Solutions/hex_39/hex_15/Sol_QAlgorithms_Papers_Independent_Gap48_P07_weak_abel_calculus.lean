-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.weak_abel_calculus
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T23:53:24.345256+00:00
-- url     : https://prove2.me/submissions/690f10c3-1686-4a96-b885-d56be7af8d67

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_b2.hex_02.Thm_QAlgorithms_Papers_Independent_Gap48_P07_hp_strong_integral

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

private def DataRep (f : ℂ → ℂ) (d : Measure ℝ≥0 × (ℝ≥0 → ℂ)) : Prop :=
  Integrable d.2 d.1 ∧ ∀ t : ℝ, 0 < t →
    Integrable (fun s : ℝ≥0 => Complex.exp (-((s : ℝ) : ℂ) * (t : ℂ)) * d.2 s) d.1 ∧
    f t = ∫ s, Complex.exp (-((s : ℝ) : ℂ) * (t : ℂ)) * d.2 s ∂d.1

private def action (d : Measure ℝ≥0 × (ℝ≥0 → ℂ)) (T : ℝ → X →L[ℂ] X) (x : X) : X :=
  ∫ s, d.2 s • T (s:ℝ) x ∂d.1
private theorem dataKernel {f : ℂ → ℂ} {d} (hd : DataRep f d)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) : ∃ kr ki : RealKernel,
    (∀ z > (0 : ℝ), kr.value z = (f (z : ℂ)).re ∧ ki.value z = (f (z : ℂ)).im) ∧
    ∀ x : X, action d T x = kr.eval T x + Complex.I • ki.eval T x := by
  classical
  have hRe : Integrable (fun s => (d.2 s).re) d.1 := Complex.reCLM.integrable_comp hd.1
  have hIm : Integrable (fun s => (d.2 s).im) d.1 := Complex.imCLM.integrable_comp hd.1
  let kr := densityKernel d.1 (fun s => (d.2 s).re) hRe
  let ki := densityKernel d.1 (fun s => (d.2 s).im) hIm
  refine ⟨kr, ki, ?_, ?_⟩
  · intro z hz
    have he := (hd.2 z hz).2
    have hi := (hd.2 z hz).1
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

private theorem finiteWitness {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩
private def dampedExp (z : ℂ) (s : ℝ≥0) : ℂ := Complex.exp (-((s : ℝ) : ℂ) * z)

private theorem de_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (dampedExp z) μ := by
  refine Integrable.of_bound (by fun_prop [dampedExp]) 1 (.of_forall fun s => ?_)
  rw [dampedExp, Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg s.2 hz

private def RealKernel.wSymbol (k : RealKernel) (z : ℂ) : ℂ :=
  (∫ s, dampedExp z s ∂k.pos) - ∫ s, dampedExp z s ∂k.neg

private theorem RealKernel.wSymbol_ofReal (k : RealKernel) (z : ℝ) :
    k.wSymbol (z : ℂ) = (k.value z : ℂ) := by
  have h (s : ℝ≥0) : dampedExp (z : ℂ) s = (exponential z s : ℂ) := by
    rw [dampedExp, exponential, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [RealKernel.wSymbol, RealKernel.value, h, Complex.ofReal_sub, integral_complex_ofReal]

private def RealKernel.wPlus (k l : RealKernel) : RealKernel :=
  ⟨k.pos + l.pos, k.neg + l.neg, inferInstance, inferInstance⟩

private theorem RealKernel.wPlus_symbol (k l : RealKernel) {z : ℂ} (hz : 0 ≤ z.re) :
    (k.wPlus l).wSymbol z = k.wSymbol z + l.wSymbol z := by
  simp only [RealKernel.wPlus, RealKernel.wSymbol,
    integral_add_measure (de_int _ hz) (de_int _ hz)]
  abel

private theorem RealKernel.wPlus_eval (k l : RealKernel) {T : ℝ → X →L[ℂ] X}
    (hT : BoundedC0 T) (x : X) : (k.wPlus l).eval T x = k.eval T x + l.eval T x := by
  simp only [RealKernel.wPlus, RealKernel.eval, measureEval_add_measure _ _ hT]
  abel


private def weakFlip (k : RealKernel) : RealKernel := ⟨k.neg,k.pos,inferInstance,inferInstance⟩
private theorem actProduct {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {f g : ℂ → ℂ} {d u v} (hf : DataRep f d) (hg : DataRep g u)
    (hfg : DataRep (f*g) v) (x : X) :
    action v T x = action d T (action u T x) := by
  obtain ⟨k,l,h,e⟩ := dataKernel hf hT
  obtain ⟨p,q,h',e'⟩ := dataKernel hg hT
  obtain ⟨a,b,h'',e''⟩ := dataKernel hfg hT
  have hr := a.eval_eq_of_value_eq ((k.mul p).wPlus (weakFlip (l.mul q))) hT
  have hi := b.eval_eq_of_value_eq ((k.mul q).wPlus (l.mul p)) hT
  have hp (m n : RealKernel) (z : ℝ) (hz : 0 < z) : (m.wPlus n).value z = m.value z + n.value z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, ← RealKernel.wSymbol_ofReal, ← RealKernel.wSymbol_ofReal,
      ← RealKernel.wSymbol_ofReal, RealKernel.wPlus_symbol _ _ (show 0 ≤ (z : ℂ).re from hz.le)]
  have hn (m : RealKernel) (z : ℝ) : (weakFlip m).value z = -m.value z := by simp [weakFlip,RealKernel.value]
  have he (m : RealKernel) : (weakFlip m).eval T x = -m.eval T x := by simp [weakFlip,RealKernel.eval]
  specialize hr (fun z hz => by
    rw [hp _ _ z hz, hn, RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le,
      (h'' z hz).1,(h z hz).1,(h z hz).2,(h' z hz).1,(h' z hz).2,Pi.mul_apply,Complex.mul_re,sub_eq_add_neg]) x
  specialize hi (fun z hz => by
    rw [hp _ _ z hz, RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le,
      (h'' z hz).2,(h z hz).1,(h z hz).2,(h' z hz).1,(h' z hz).2,Pi.mul_apply,Complex.mul_im]) x
  simp only [e'',hr,hi,RealKernel.wPlus_eval _ _ hT,he,RealKernel.eval_mul _ _ hT,e,e',
    RealKernel.eval_add _ hT,RealKernel.eval_smul,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

private def damp (a : ℝ) (d : Measure ℝ≥0 × (ℝ≥0 → ℂ)) :=
  (d.1,fun s : ℝ≥0 => (exponential a s : ℂ) * d.2 s)

private theorem dampBound {a : ℝ} (ha : 0 ≤ a) (d : Measure ℝ≥0 × (ℝ≥0 → ℂ)) (s : ℝ≥0) :
    ‖(damp a d).2 s‖ ≤ ‖d.2 s‖ := by
  simp only [damp, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_bound ha s)

private theorem dampInt {a : ℝ} (ha : 0 ≤ a) {d : Measure ℝ≥0 × (ℝ≥0 → ℂ)}
    (h : Integrable d.2 d.1) : Integrable (damp a d).2 d.1 :=
  h.norm.mono' ((by fun_prop [exponential] : Continuous fun s => (exponential a s : ℂ)).aestronglyMeasurable.mul
    h.aestronglyMeasurable) (.of_forall (dampBound ha d))

private theorem dampProd (t a : ℝ) (s : ℝ≥0) (v : ℂ) :
    Complex.exp (-((s : ℝ) : ℂ) * (t : ℂ)) * ((exponential a s : ℂ) * v) =
    Complex.exp (-((s : ℝ) : ℂ) * ((t:ℂ)+a)) * v := by
  rw [exponential,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,← mul_assoc,
    ← Complex.exp_add,mul_add]

private theorem shiftRep {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} {d} (hd : FiniteRep f d) :
    DataRep (fun z => f (z + a)) (damp a d) := by
  refine ⟨dampInt ha.le hd.2.1, fun t ht => ?_⟩
  simp only [damp,dampProd]
  exact hd.2.2 _ (by simp; linarith)

private theorem shiftRadon {a : ℝ} (ha : 0 < a) (m : LaplaceRadon) :
    DataRep (fun z => radonLaplace m (z + a)) (damp a (m.variation,m.phase)) := by
  have h (b : ℝ) (hb : 0 < b) : Integrable (fun s : ℝ≥0 =>
      Complex.exp (-((s : ℝ) : ℂ) * (b:ℂ)) * m.phase s) m.variation := by
    simpa only [neg_mul,mul_comm (b:ℂ)] using m.transformable b hb
  constructor
  · simpa only [damp,exponential,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg] using h a ha
  · intro t ht
    simp only [damp,dampProd,radonLaplace]
    exact ⟨by simpa only [Complex.ofReal_add] using h (t+a) (by linarith),trivial⟩

private theorem weakDamp {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {d : Measure ℝ≥0 × (ℝ≥0 → ℂ)} (hd : Integrable d.2 d.1)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    {w : ℕ → X} {y : X} (hw : ∀ l : X →L[ℂ] ℂ, Tendsto (fun n => l (w n)) atTop (𝓝 (l y)))
    (l : X →L[ℂ] ℂ) :
    Tendsto (fun n => l (action (damp (u n) d) T (w n))) atTop (𝓝 (l (action d T y))) := by
  obtain ⟨C,hC⟩ := banach_steinhaus
    (g := fun n => NormedSpace.inclusionInDoubleDualLi ℂ (w n)) (fun L => by
      obtain ⟨C,hC⟩ := (hw L).norm.bddAbove_range
      exact ⟨C,fun n => hC ⟨n,rfl⟩⟩)
  simp only [LinearIsometry.norm_map] at hC
  have hh (v : Measure ℝ≥0 × (ℝ≥0 → ℂ)) (h : Integrable v.2 v.1) (x : X) :
      l (action v T x) = ∫ s, v.2 s * l (T (s : ℝ) x) ∂v.1 := by
    unfold action
    rw [← l.integral_comp_comm (density_orbit_int _ h hT x)]
    simp only [map_smul,smul_eq_mul]
  simp only [hh d hd,show ∀ n, l (action (damp (u n) d) T (w n)) =
    ∫ s, (damp (u n) d).2 s * l (T (s:ℝ) (w n)) ∂d.1 from
    fun n => hh _ (dampInt (hp n).le hd) _]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖d.2 s‖ * (‖l‖ * (semigroupBound T * C))) ?_ ?_ (hd.norm.mul_const _) ?_
  · exact Eventually.of_forall fun n => (dampInt (hp n).le hd).aestronglyMeasurable.mul
      (l.continuous.comp (orbit_continuous hT (w n))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => .of_forall fun s => ?_
    rw [norm_mul]
    refine mul_le_mul (dampBound (hp n).le d s) ?_ (norm_nonneg _) (norm_nonneg _)
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((orbit_norm hT s.2 _).trans (mul_le_mul_of_nonneg_left (hC n) (semigroup_nonneg hT))) (norm_nonneg _))
  · refine .of_forall fun s => ?_
    have h : Tendsto (fun n => (exponential (u n) s : ℂ)) atTop (𝓝 1) := by
      simpa [exponential] using! ((by fun_prop [exponential] :
        Continuous fun a => (exponential a s : ℂ)).tendsto 0).comp hu
    simpa only [one_mul] using! (h.mul (tendsto_const_nhds (x := d.2 s))).mul (hw (l.comp (T s)))

end KernelLaw
open KernelLaw
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
theorem solution (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T)
    (m : LaplaceRadon) (e : ℂ → ℂ) (he : LaplaceImage e)
    (hef : LaplaceImage (e * radonLaplace m)) (x y : X) (hxy : WeakAbel T m x y) :
    hpEval T (e * radonLaplace m) x = hpEval T e y := by
  obtain ⟨d,hd⟩ := finiteWitness he
  obtain ⟨v,hv⟩ := finiteWitness hef
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have hn := tendsto_nhdsWithin_iff.mp hu |>.1
  have h n := actProduct hT (shiftRep (hp n) hd) (shiftRadon (hp n) m)
    (shiftRep (hp n) hv) x
  have eq (n : ℕ) : action (damp (u n) (m.variation,m.phase)) T x = abelIntegral T m (u n) x := by
    simp only [action,damp,exponential,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      abelIntegral,neg_mul,mul_comm (u n : ℂ)]
  simp_rw [eq] at h
  have heq {f} (hf : LaplaceImage f) {a} (ha : FiniteRep f a) (w : X) :
      hpEval T f w = action a T w := by
    obtain ⟨B,hB,_,hb⟩ := (hp_strong_integral T hT).1 f hf
    exact (hB w).trans (hb a ha w).2
  rw [heq hef hv,heq he hd]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  have H := weakDamp (d := v) hT hv.2.1 hn hp (w := fun _ => x) (y := x) (fun _ => tendsto_const_nhds) l
  simp_rw [h] at H
  exact tendsto_nhds_unique H (weakDamp (d := d) hT hd.2.1 hn hp
    (w := fun n => abelIntegral T m (u n) x) (fun L => (hxy.2 L).comp hu) l)

end
