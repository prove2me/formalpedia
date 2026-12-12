-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.prescribed_rate
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:56:10.62181+00:00
-- url     : https://prove2.me/submissions/52170e66-9100-4434-aafb-56c2f091950e

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06

namespace PrescribedRate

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

private theorem RealKernel.eval_fixed (k : RealKernel) {T : ℝ → X →L[ℂ] X} {x : X}
    (hx : ∀ s : ℝ, 0 ≤ s → T s x = x) :
    k.eval T x = (k.pos.real univ - k.neg.real univ) • x := by
  simp [RealKernel.eval, measureEval, hx, sub_smul]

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

private theorem hpEval_kernels (f : ℂ → ℂ) (hex : ∃ d, FiniteRep f d)
    {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) : ∃ kr ki : RealKernel,
    (∀ z > (0 : ℝ), kr.value z = (f (z : ℂ)).re ∧ ki.value z = (f (z : ℂ)).im) ∧
    ∀ x : X, hpEval T f x = kr.eval T x + Complex.I • ki.eval T x := by
  classical
  let d := Classical.choose hex
  have hd : FiniteRep f d := Classical.choose_spec hex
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
    rw [hpEval, dif_pos hex]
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

private theorem smul_mass (μ : Measure ℝ≥0) (c : ℝ) (hc : 0 ≤ c) :
    (ENNReal.ofReal c • μ).real univ = c * μ.real univ := by
  simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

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

private theorem window_mass {a b : ℝ} (hab : a ≤ b) : (window a b).real univ = b - a := by
  rw [window, nonnegativeMap_mass, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private def averageMeasure (t : ℝ) : Measure ℝ≥0 := ENNReal.ofReal t⁻¹ • window 0 t

private instance (t : ℝ) : IsFiniteMeasure (averageMeasure t) :=
  ⟨by
    simp only [averageMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem average_mass {t : ℝ} (ht : 0 < t) : (averageMeasure t).real univ = 1 := by
  rw [averageMeasure, smul_mass _ _ (inv_nonneg.mpr ht.le), window_mass ht.le, sub_zero,
    inv_mul_cancel₀ ht.ne']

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

private theorem levy_pos (g : BernsteinData) : ∀ᵐ s ∂g.mu, 0 < s := by
  rw [ae_iff]
  simpa only [not_lt, Iic] using g.support_positive

private theorem levy_min (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => min s t) g.mu := by
  refine (g.levy_integrable.const_mul (2 * (1 + t))).mono'
    ((by fun_prop : Continuous fun s => min s t).aestronglyMeasurable) ?_
  filter_upwards [levy_pos g] with s hs
  rw [Real.norm_of_nonneg (le_min hs.le ht.le), mul_div_assoc', le_div_iff₀ (by linarith)]
  rcases le_or_gt s t with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

private theorem rate_formula (g : BernsteinData) {t : ℝ} (ht : 0 < t) :
    t * bernsteinRate g t = g.a / 2 * t + g.b + ∫ s, min s t ∂g.mu := by
  rw [bernsteinRate, mul_add, mul_add, ← integral_const_mul]
  have h : ∀ s : ℝ, t * min (s / t) 1 = min s t := by
    intro s; rw [mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne']
  simp_rw [h, mul_div_cancel₀ _ ht.ne']
  ring

private theorem levy_sfinite (g : BernsteinData) : SFinite g.mu := by
  have : IsFiniteMeasure (g.mu.withDensity fun s => ENNReal.ofReal (min s 1)) :=
    isFiniteMeasure_withDensity_ofReal (levy_min g 1 one_pos).2
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (min s 1) := by fun_prop
  have hac : g.mu ≪ g.mu.withDensity (fun s => ENNReal.ofReal (min s 1)) := by
    refine withDensity_absolutelyContinuous' hm.aemeasurable ?_
    filter_upwards [levy_pos g] with s hs
    exact (ENNReal.ofReal_pos.mpr (lt_min hs one_pos)).ne'
  exact sFinite_of_absolutelyContinuous hac

private theorem norm_complexExp {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg hs hz

/-- A mixture, over jump sizes `s`, of Lebesgue measures on intervals `(a s,b s]`. -/
private def windowMix (μ : Measure ℝ) (a b : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.prod μ).restrict {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}).map
    (fun p => Real.toNNReal p.1)

private theorem windowMix_set_measurable {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)} :=
  (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (hb.comp measurable_snd))

private theorem windowMix_univ (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    windowMix μ a b univ = ∫⁻ s, ENNReal.ofReal (b s - a s) ∂μ := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.toNNReal p.1) := measurable_real_toNNReal.comp measurable_fst
  rw [windowMix, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply_symm (windowMix_set_measurable ha hb)]
  apply lintegral_congr
  intro s
  change volume (Ioc (a s) (b s)) = _
  exact Real.volume_Ioc

private theorem windowMix_finite (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ) :
    IsFiniteMeasure (windowMix μ a b) := by
  constructor
  rw [windowMix_univ μ a b ha hb]
  have H := (isFiniteMeasure_withDensity_ofReal hi.2).measure_univ_lt_top
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at H
  exact H

private theorem windowMix_mass (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ)
    (h : ∀ᵐ s ∂μ, a s ≤ b s) : (windowMix μ a b).real univ = ∫ s, (b s - a s) ∂μ := by
  rw [measureReal_def, windowMix_univ μ a b ha hb,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.mono fun s hs => sub_nonneg.mpr hs),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (h.mono fun s hs => sub_nonneg.mpr hs))]

private theorem windowMix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) μ)
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : ∀ s ≥ (0 : ℝ), ‖f s‖ ≤ C) :
    (∫ s : ℝ≥0, f (s : ℝ) ∂windowMix μ a b) = ∫ s, (∫ u in a s..b s, f u) ∂μ := by
  let J := {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}
  let φ : ℝ × ℝ → ℝ≥0 := fun p => Real.toNNReal p.1
  have hJ : MeasurableSet J := windowMix_set_measurable ha hb
  have hc : Continuous (fun s : ℝ≥0 => f (s : ℝ)) :=
    hf.comp_continuous NNReal.continuous_coe fun s => s.2
  have hφ : Continuous φ := continuous_real_toNNReal.comp continuous_fst
  have hfin : IsFiniteMeasure ((volume.prod μ).restrict J) := by
    have := windowMix_finite μ a b ha hb hi
    constructor
    have hw : windowMix μ a b univ = ((volume.prod μ).restrict J) univ := by
      rw [windowMix, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ]
    rw [← hw]
    exact measure_lt_top _ _
  have hI : Integrable (fun p => f (φ p : ℝ)) ((volume.prod μ).restrict J) :=
    Integrable.of_bound (hc.comp hφ).aestronglyMeasurable C (.of_forall fun p => hC _ (φ p).2)
  rw [windowMix, integral_map hφ.measurable.aemeasurable hc.aestronglyMeasurable, ← integral_indicator hJ,
    integral_prod_symm _ ((integrable_indicator_iff hJ).mpr hI)]
  refine integral_congr_ae (h.mono fun s hs => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc (a s) (b s)
  · have hmem : (u,s) ∈ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_mem hmem, indicator_of_mem hu]
    simp only [φ, Real.coe_toNNReal _ (hs.1.trans hu.1.le)]
  · have hmem : (u,s) ∉ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_notMem hmem, indicator_of_notMem hu]

private theorem windowMix_laplace (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s)
    (hi : Integrable (fun s => b s - a s) μ) {z : ℂ} (hz : 0 ≤ z.re) :
    complexLaplace (windowMix μ a b) z = ∫ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) ∂μ :=
  windowMix_integral μ a b ha hb h hi (exp_on_positive z) 1 (fun _ hs => norm_complexExp hz hs)

private theorem neg_window_length (g : BernsteinData) (t : ℝ) (_ht : 0 < t) :
    (fun s => s + t - max s t) =ᵐ[g.mu] (fun s => min s t) :=
  (levy_pos g).mono fun s _ => by linarith [min_add_max s t]

private def avgBernstein (g : BernsteinData) (t : ℝ) (ht : 0 < t) : RealKernel := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  let c := ENNReal.ofReal t⁻¹
  refine ⟨c • (atom g.b 0 + (ENNReal.ofReal g.a • window 0 t) + P),
    c • (atom g.b t.toNNReal + N), ⟨?_⟩, ⟨?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, measure_lt_top P _⟩)
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem avgBernstein_mass (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    (avgBernstein g t ht).pos.real univ + (avgBernstein g t ht).neg.real univ = 2 * bernsteinRate g t := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ min s t) := (levy_pos g).mono fun s hs => le_min hs.le ht.le
  have hn : (∀ᵐ s ∂g.mu, max s t ≤ s + t) := (levy_pos g).mono fun s hs => max_le (by linarith) (by linarith)
  have hP := windowMix_mass g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) (by simpa using levy_min g t ht) hp
  have hN := windowMix_mass g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) ((levy_min g t ht).congr (neg_window_length g t ht).symm) hn
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  simp only [avgBernstein, smul_mass _ _ (inv_nonneg.mpr ht.le)]
  change t⁻¹ * (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P).real univ +
    t⁻¹ * (atom g.b t.toNNReal + N).real univ = _
  rw [add_mass, add_mass, add_mass, atom_mass g.b_nonneg, atom_mass g.b_nonneg,
    smul_mass _ _ g.a_nonneg, window_mass ht.le, hP, hN, integral_congr_ae (neg_window_length g t ht)]
  simp only [sub_zero]
  apply (mul_left_cancel₀ ht.ne')
  rw [show t * (2 * bernsteinRate g t) = 2 * (t * bernsteinRate g t) by ring, rate_formula g ht]
  field_simp
  ring

private theorem windowMix_inner_integrable (g : BernsteinData) {z : ℂ} (hz : 0 ≤ z.re)
    (a b : ℝ → ℝ) (hm : Measurable a) (hn : Measurable b)
    (h : ∀ᵐ s ∂g.mu, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) g.mu) :
    Integrable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) g.mu := by
  have hcont : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) := by fun_prop
  have hmeas : Measurable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) := by
    have H : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, Complex.exp (-(u : ℂ) * z)) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun x y => hcont.intervalIntegrable x y) 0
    have he : ∀ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) =
        (∫ u in (0 : ℝ)..b s, Complex.exp (-(u : ℂ) * z)) -
        (∫ u in (0 : ℝ)..a s, Complex.exp (-(u : ℂ) * z)) := fun s =>
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _))
    simp_rw [he]
    exact (H.measurable.comp hn).sub (H.measurable.comp hm)
  refine hi.mono' hmeas.aestronglyMeasurable (h.mono fun s hs => ?_)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (a := a s) (b := b s) (C := 1)
    (fun u hu => norm_complexExp hz (by rw [uIoc_of_le hs.2] at hu; exact hs.1.trans hu.1.le))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2), one_mul] using hb

-- Compute the transform of the two window mixtures and the drift atoms.
private theorem avgBernstein_symbol (g : BernsteinData) (t : ℝ) (ht : 0 < t)
    (z : ℂ) (hz : 0 < z.re) : (avgBernstein g t ht).symbol z = cesaroSymbol t z * bernsteinValue g z := by
  have : SFinite g.mu := levy_sfinite g
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ min s t) := (levy_pos g).mono fun s hs =>
    ⟨le_rfl, le_min hs.le ht.le⟩
  have hn : (∀ᵐ s ∂g.mu, 0 ≤ max s t ∧ max s t ≤ s + t) := (levy_pos g).mono fun s hs =>
    ⟨le_max_of_le_right ht.le, max_le (by linarith) (by linarith)⟩
  have hiP : Integrable (fun s => min s t - 0) g.mu := by simpa using levy_min g t ht
  have hiN := (levy_min g t ht).congr (neg_window_length g t ht).symm
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop) hiP
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop) hiN
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hsA : (∫ s, complexExponential z s ∂(ENNReal.ofReal g.a • window 0 t)) =
      (g.a : ℂ) * (∫ u in (0 : ℝ)..t, Complex.exp (-(u : ℂ) * z)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal g.a_nonneg, Complex.real_smul]
    congr 1
    exact window_integral (exp_on_positive z) le_rfl ht.le
  have hP := windowMix_laplace g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) hp hiP hz.le
  have hN := windowMix_laplace g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) hn hiN hz.le
  have hDiff : (∫ s, ∫ u in (0 : ℝ)..min s t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) -
      (∫ s, ∫ u in max s t..s + t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) =
      ((1 - Complex.exp (-(t : ℂ) * z)) / z) * ∫ s, (1 - Complex.exp (-(s : ℂ) * z)) ∂g.mu := by
    rw [← integral_sub (windowMix_inner_integrable g hz.le _ _ measurable_const (by fun_prop) hp hiP)
      (windowMix_inner_integrable g hz.le _ _ (by fun_prop) (by fun_prop) hn hiN), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [exp_interval z hz0, exp_interval z hz0, Complex.ofReal_add]
    have hh : Complex.exp (-(↑s + ↑t) * z) = Complex.exp (-(s : ℂ) * z) * Complex.exp (-(t : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hh]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  change (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P))) -
    (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b t.toNNReal + N))) = _
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le), hsA]
  change t⁻¹ • (complexLaplace (atom g.b 0) z + _ + complexLaplace P z) -
    t⁻¹ • (complexLaplace (atom g.b t.toNNReal) z + complexLaplace N z) = _
  rw [atom_laplace g.b_nonneg, atom_laplace g.b_nonneg, hP, hN,
    exp_interval z hz0, cesaroSymbol, if_neg hz0, bernsteinValue]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, Real.coe_toNNReal _ ht.le, Complex.real_smul, Complex.ofReal_inv]
  have E (a b p n c : ℂ) : c * (a + p) - c * (b + n) = c * (a - b + (p - n)) := by ring
  rw [E, hDiff]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

private def resolventKernel : RealKernel := RealKernel.ofMeasure resolventMeasure

private theorem resolventKernel_symbol (z : ℂ) (hz : 0 < z.re) :
    resolventKernel.symbol z = (1 + z)⁻¹ := (ofMeasure_symbol _ _).trans (resolvent_laplace hz)

private theorem resolventKernel_eval {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X) :
    resolventKernel.eval T x = semigroupResolventOne T x := (ofMeasure_eval _ _ _).trans (resolvent_eval hT x)

private theorem generator_cesaro {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    {x y : X} (hxy : (x,y) ∈ negativeGenerator T) {t : ℝ} (ht : 0 < t) :
    continuousCesaro T t y = t⁻¹ • (x - T t x) := by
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
  have h := (S.mul R).eval_eq_of_value_eq C hT hSC (x + y)
  rw [RealKernel.eval_mul _ _ hT, resolventKernel_eval hT, show semigroupResolventOne T (x + y) = x from hxy,
    hSe, hFe, RealKernel.eval_add C hT] at h
  have hxy' := (add_left_cancel h).symm
  change (RealKernel.ofMeasure (averageMeasure t)).eval T y = _ at hxy'
  rwa [ofMeasure_eval, average_eval hT ht] at hxy'

private theorem laplaceImage_finiteRep {f : ℂ → ℂ}
    (hf : QAlgorithms.Papers.Independent.Renew46.P11.LaplaceImage f) : ∃ d, FiniteRep f d := by
  rcases hf with ⟨μ, c, hμ, hc, h⟩
  exact ⟨(μ,c), hμ, hc, h⟩

-- Multiply the graph equation by the bounded factor and cancel the chosen regularizer.
private theorem hpGraph_eval_eq {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (f : ℂ → ℂ) (B C : RealKernel) {x y : X} (hxy : (x,y) ∈ hpGraph T f)
    (hBC : ∀ z > (0 : ℝ), (B.value z : ℂ) = f (z : ℂ) * (C.value z : ℂ)) :
    B.eval T x = C.eval T y := by
  classical
  by_cases h : HPRegularizable T f
  · let e := Classical.choose h.2
    have he : HPRegularizer T f e := Classical.choose_spec h.2
    have hxy' : hpEval T (e * f) x = hpEval T e y := by
      rw [hpGraph, dif_pos h] at hxy
      exact hxy
    obtain ⟨er, ei, hev, hee⟩ := hpEval_kernels e (laplaceImage_finiteRep he.1) hT
    obtain ⟨fr, fi, hfv, hfe⟩ := hpEval_kernels (e*f) (laplaceImage_finiteRep he.2.1) hT
    apply he.2.2
    rw [hee, hee]
    have hr (z : ℝ) (hz : 0 < z) : (er.mul B).value z = (fr.mul C).value z := by
      rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).1, (hfv z hz).1]
      have H := congrArg Complex.re (congrArg (fun w => e (z:ℂ) * w) (hBC z hz))
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Pi.mul_apply] using
        (show (e (z:ℂ) * (B.value z : ℂ)).re = (((e*f) (z:ℂ)) * (C.value z : ℂ)).re by
          dsimp only [Pi.mul_apply] at H ⊢
          rwa [mul_assoc])
    have hi (z : ℝ) (hz : 0 < z) : (ei.mul B).value z = (fi.mul C).value z := by
      rw [RealKernel.value_mul _ _ hz.le, RealKernel.value_mul _ _ hz.le, (hev z hz).2, (hfv z hz).2]
      have H : (e (z:ℂ) * (B.value z : ℂ)).im = (((e*f) (z:ℂ)) * (C.value z : ℂ)).im := by
        rw [Pi.mul_apply, mul_assoc, ← hBC z hz]
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, add_zero] using H
    have h1 := (er.mul B).eval_eq_of_value_eq (fr.mul C) hT hr x
    have h2 := (ei.mul B).eval_eq_of_value_eq (fi.mul C) hT hi x
    simp_rw [RealKernel.eval_mul _ _ hT] at h1 h2
    rw [h1, h2, ← C.eval_comm fr hT, ← C.eval_comm fi hT, ← C.eval_smul, ← C.eval_add hT,
      ← hfe, hxy', hee, C.eval_add hT, C.eval_smul, C.eval_comm er hT, C.eval_comm ei hT]
  · rw [hpGraph, dif_neg h] at hxy
    exact (notMem_empty _ hxy).elim

private theorem avg_graph {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {x y : X} (hxy : (x,y) ∈ hpGraph T (bernsteinValue g)) {t : ℝ} (ht : 0 < t) :
    continuousCesaro T t y = (avgBernstein g t ht).eval T x := by
  have h := hpGraph_eval_eq hT (bernsteinValue g) (avgBernstein g t ht)
    (RealKernel.ofMeasure (averageMeasure t)) hxy (fun z hz => by
      have hz' : 0 < (z : ℂ).re := by simpa using hz
      rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal, avgBernstein_symbol _ _ _ _ hz',
        ofMeasure_symbol, average_laplace ht (by exact_mod_cast hz.ne'), mul_comm])
  rwa [ofMeasure_eval, average_eval hT ht, eq_comm] at h

private theorem avg_kernel_bound {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ‖(avgBernstein g t ht).eval T x‖ ≤ 2 * semigroupBound T * bernsteinRate g t * ‖x‖ := by
  have h := (avgBernstein g t ht).eval_bound hT x
  rw [avgBernstein_mass] at h
  convert h using 1
  ring

private theorem integral_window_sub_shift {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (x : X) {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) :
    ‖(∫ u in a..b, T u x) - ∫ u in a..b, T u (T q x)‖ ≤
      2 * (semigroupBound T * ‖x‖) * min q (b-a) := by
  let f := fun u : ℝ => T u x
  have hi (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) : IntervalIntegrable f volume l r :=
    ((hT.2 x).mono fun _ hs => hl.trans hs.1).intervalIntegrable_of_Icc hlr
  have hb (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) :
      ‖∫ u in l..r, f u‖ ≤ (semigroupBound T * ‖x‖) * (r-l) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hlr)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hlr] at hu
    exact orbit_norm hT (hl.trans hu.1.le) x
  have he : (∫ u in a..b, T u (T q x)) = ∫ u in a+q..b+q, f u := by
    rw [← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact (time_add hT (ha.trans hu.1) hq x).symm
  rw [he]
  rcases le_total q (b-a) with h | h
  · rw [min_eq_left h]
    have hw : (∫ u in a..b, f u) - ∫ u in a+q..b+q, f u =
        (∫ u in a..a+q, f u) - ∫ u in b..b+q, f u := by
      have h1 : a+q ≤ b := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (a+q) ha (by linarith))
          (hi (a+q) b (by linarith) h1),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (a+q) b (by linarith) h1)
          (hi b (b+q) (ha.trans hab) (by linarith))]
      abel
    rw [hw]
    calc _ ≤ ‖∫ u in a..a+q, f u‖ + ‖∫ u in b..b+q, f u‖ := norm_sub_le _ _
         _ ≤ _ := (add_le_add (hb a (a+q) ha (by linarith)) (hb b (b+q) (ha.trans hab) (by linarith))).trans_eq (by ring)
  · rw [min_eq_right h]
    calc _ ≤ ‖∫ u in a..b, f u‖ + ‖∫ u in a+q..b+q, f u‖ := norm_sub_le _ _
         _ ≤ _ := (add_le_add (hb a b ha hab) (hb (a+q) (b+q) (by linarith) (by linarith))).trans_eq (by ring)

private theorem cesaro_shift_bound {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (x : X)
    {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) :
    ‖continuousCesaro T t x - T q (continuousCesaro T t x)‖ ≤
      t⁻¹ * (2 * (semigroupBound T * ‖x‖) * q) := by
  have hi := (orbit_int (averageMeasure t) hT x)
  rw [← average_eval hT ht, measureEval, ← (T q).integral_comp_comm hi]
  have h : (fun s : ℝ≥0 => T q (T (s : ℝ) x)) = fun s : ℝ≥0 => T (s : ℝ) (T q x) := by
    funext s
    exact ((time_add hT s.2 hq x).symm.trans ((congrArg (fun v : ℝ => T v x) (add_comm _ _)).trans (time_add hT hq s.2 x))).symm
  rw [h]
  change ‖measureEval (averageMeasure t) T x - measureEval (averageMeasure t) T (T q x)‖ ≤ _
  rw [average_eval hT ht, average_eval hT ht]
  simp only [continuousCesaro, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
    ← Complex.ofReal_inv, Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  apply (integral_window_sub_shift hT x le_rfl ht.le hq).trans
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by have := semigroup_nonneg hT; positivity)

private theorem limit_fixed {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {x y : X}
    (hy : Tendsto (fun t => continuousCesaro T t x) atTop (𝓝 y)) (q : ℝ) (hq : 0 ≤ q) : T q y = y := by
  have hL := (hy.sub ((T q).continuous.continuousAt.tendsto.comp hy)).norm
  have hb : Tendsto (fun t : ℝ => t⁻¹ * (2 * (semigroupBound T * ‖x‖) * q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul (2 * (semigroupBound T * ‖x‖) * q) |>.congr
      (fun t => mul_comm _ _))
  have hh := le_of_tendsto_of_tendsto hL hb ((eventually_gt_atTop (0 : ℝ)).mono
    fun t ht => cesaro_shift_bound hT x ht hq)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm

private theorem avg_mass_zero (g : BernsteinData) (t : ℝ) (ht : 0 < t) (ha : g.a = 0) :
    (avgBernstein g t ht).pos.real univ - (avgBernstein g t ht).neg.real univ = 0 := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ min s t) := (levy_pos g).mono fun s hs => le_min hs.le ht.le
  have hn : (∀ᵐ s ∂g.mu, max s t ≤ s + t) := (levy_pos g).mono fun s hs => max_le (by linarith) (by linarith)
  have hP := windowMix_mass g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) (by simpa using levy_min g t ht) hp
  have hN := windowMix_mass g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) ((levy_min g t ht).congr (neg_window_length g t ht).symm) hn
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  simp only [avgBernstein, smul_mass _ _ (inv_nonneg.mpr ht.le)]
  change t⁻¹ * (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P).real univ -
    t⁻¹ * (atom g.b t.toNNReal + N).real univ = _
  simp only [ha, ENNReal.ofReal_zero, zero_smul, add_zero]
  rw [add_mass, add_mass, atom_mass g.b_nonneg, atom_mass g.b_nonneg,
    hP, hN, integral_congr_ae (neg_window_length g t ht)]
  simp

private theorem avg_difference_uniform {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (x : X) {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) :
    ‖(avgBernstein g t ht).eval T (x - T q x)‖ ≤
      t⁻¹ * (2 * g.a * (semigroupBound T * ‖x‖) * q +
        4 * (semigroupBound T * ‖x‖) * (g.b + ∫ s, min s q ∂g.mu)) := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ min s t) := (levy_pos g).mono fun s hs =>
    ⟨le_rfl, le_min hs.le ht.le⟩
  have hn : (∀ᵐ s ∂g.mu, 0 ≤ max s t ∧ max s t ≤ s + t) := (levy_pos g).mono fun s hs =>
    ⟨le_max_of_le_right ht.le, max_le (by linarith) (by linarith)⟩
  have hiP : Integrable (fun s => min s t - 0) g.mu := by simpa using levy_min g t ht
  have hiN := (levy_min g t ht).congr (neg_window_length g t ht).symm
  have hiq : Integrable (fun s => min s q) g.mu := by
    rcases hq.eq_or_lt with rfl | hq
    · exact (integrable_zero _ _ _).congr ((levy_pos g).mono fun s hs => (min_eq_right hs.le).symm)
    · exact levy_min g q hq
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop) hiP
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop) hiN
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let M := semigroupBound T * ‖x‖
  have hM : 0 ≤ M := mul_nonneg (semigroup_nonneg hT) (norm_nonneg _)
  let w := x - T q x
  have hw : ‖w‖ ≤ 2 * M := by
    calc _ ≤ ‖x‖ + ‖T q x‖ := norm_sub_le _ _
         _ ≤ M + M := add_le_add (time_zero hT x ▸ orbit_norm hT le_rfl x) (orbit_norm hT hq x)
         _ = _ := by ring
  have hP : ‖measureEval P T w‖ ≤ 2*M*(∫ s, min s q ∂g.mu) := by
    change ‖∫ s : ℝ≥0, T (s : ℝ) w ∂P‖ ≤ _
    rw [windowMix_integral _ _ _ measurable_const (by fun_prop) hp hiP (hT.2 w) _ (fun _ hs => orbit_norm hT hs w), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hiq.const_mul _) ((levy_pos g).mono fun s hs => ?_)
    have hint (v : X) : IntervalIntegrable (fun u => T u v) volume 0 (min s t) :=
      ((hT.2 v).mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc (le_min hs.le ht.le)
    change ‖∫ u in (0:ℝ)..min s t, T u w‖ ≤ _
    simp only [w, map_sub, intervalIntegral.integral_sub (hint x) (hint (T q x))]
    exact (integral_window_sub_shift hT x le_rfl (le_min hs.le ht.le) hq).trans
      (mul_le_mul_of_nonneg_left (by simp only [sub_zero]; exact le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)) (by positivity))
  have hN : ‖measureEval N T w‖ ≤ 2*M*(∫ s, min s q ∂g.mu) := by
    change ‖∫ s : ℝ≥0, T (s : ℝ) w ∂N‖ ≤ _
    rw [windowMix_integral _ _ _ (by fun_prop) (by fun_prop) hn hiN (hT.2 w) _ (fun _ hs => orbit_norm hT hs w), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hiq.const_mul _) ((levy_pos g).mono fun s hs => ?_)
    have hl : 0 ≤ max s t := le_max_of_le_right ht.le
    have hr : max s t ≤ s + t := max_le (by linarith) (by linarith)
    have hint (v : X) : IntervalIntegrable (fun u => T u v) volume (max s t) (s+t) :=
      ((hT.2 v).mono fun _ hu => hl.trans hu.1).intervalIntegrable_of_Icc hr
    change ‖∫ u in max s t..s+t, T u w‖ ≤ _
    simp only [w, map_sub, intervalIntegral.integral_sub (hint x) (hint (T q x))]
    exact (integral_window_sub_shift hT x hl hr hq).trans
      (mul_le_mul_of_nonneg_left (le_min ((min_le_right _ _).trans
        (by linarith [min_add_max s t, min_le_left s t])) (min_le_left _ _)) (by positivity))
  have hA : ‖measureEval (ENNReal.ofReal g.a • window 0 t) T w‖ ≤ g.a * (2*M*q) := by
    rw [measureEval, integral_smul_measure, ENNReal.toReal_ofReal g.a_nonneg, norm_smul,
      Real.norm_of_nonneg g.a_nonneg, window_integral (hT.2 w) le_rfl ht.le]
    have hint (v : X) : IntervalIntegrable (fun u => T u v) volume 0 t :=
      ((hT.2 v).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
    simp only [w, map_sub, intervalIntegral.integral_sub (hint x) (hint (T q x))]
    refine mul_le_mul_of_nonneg_left ((integral_window_sub_shift hT x le_rfl ht.le hq).trans ?_) g.a_nonneg
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hAtom : ‖measureEval (atom g.b 0) T w - measureEval (atom g.b t.toNNReal) T w‖ ≤ 4 * M * g.b := by
    rw [atom_eval g.b_nonneg, atom_eval g.b_nonneg, ← smul_sub, norm_smul, Real.norm_of_nonneg g.b_nonneg,
      NNReal.coe_zero, Real.coe_toNNReal _ ht.le, time_zero hT]
    have htw : ‖w - T t w‖ ≤ 4 * M := by
      simp only [w, map_sub]
      calc _ ≤ ‖x - T q x‖ + ‖T t x - T t (T q x)‖ := norm_sub_le _ _
           _ ≤ 2*M + (M + M) := add_le_add hw ((norm_sub_le _ _).trans
             (add_le_add (orbit_norm hT ht.le x) ((time_add hT ht.le hq x) ▸ orbit_norm hT (by linarith : 0 ≤ t+q) x)))
           _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left htw g.b_nonneg]
  change ‖measureEval (ENNReal.ofReal t⁻¹ • (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P)) T w -
    measureEval (ENNReal.ofReal t⁻¹ • (atom g.b t.toNNReal + N)) T w‖ ≤ _
  have hscale (ν : Measure ℝ≥0) : measureEval (ENNReal.ofReal t⁻¹ • ν) T w = t⁻¹ • measureEval ν T w := by
    rw [measureEval, measureEval, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  rw [hscale, hscale, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  simp only [measureEval_add_measure _ _ hT]
  have hadd (a b c d e : X) : a+b+c-(d+e) = (a-d) + b + (c-e) := by abel
  rw [hadd]
  calc _ ≤ (‖measureEval (atom g.b 0) T w - measureEval (atom g.b t.toNNReal) T w‖ +
          ‖measureEval (ENNReal.ofReal g.a • window 0 t) T w‖) + (‖measureEval P T w‖ + ‖measureEval N T w‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))
       _ ≤ _ := (add_le_add (add_le_add hAtom hA) (add_le_add hP hN)).trans_eq (by change _ = 2*g.a*M*q + _; ring)

private theorem avg_littleO {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) (g : BernsteinData)
    (hpos : ∀ t > (0 : ℝ), 0 < bernsteinRate g t)
    (hdiv : Tendsto (fun t => t * bernsteinRate g t) atTop atTop) (ha : g.a = 0) (hmean : MeanErgodic T)
    {x y : X} (hxy : (x,y) ∈ hpGraph T (bernsteinValue g)) :
    Asymptotics.IsLittleO atTop (fun t => ‖continuousCesaro T t y‖) (bernsteinRate g) := by
  obtain ⟨p, hp⟩ := hmean x
  have hfix (s : ℝ) (hs : 0 ≤ s) : T s p = p := limit_fixed hT hp s hs
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let M := semigroupBound T
  have hM : 0 ≤ M := semigroup_nonneg hT
  obtain ⟨q, hq, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((Metric.tendsto_nhds.mp hp) (ε / (4 * (M + 1))) (by positivity))).exists
  let C := 4 * (M * ‖x‖) * (g.b + ∫ s, min s q ∂g.mu)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdiv.eventually_ge_atTop (C / (ε/2))] with t ht hbig
  let k := avgBernstein g t ht
  have h0 : k.eval T p = 0 := by rw [k.eval_fixed hfix, avg_mass_zero g t ht ha, zero_smul]
  have hav : ‖k.eval T (continuousCesaro T q x)‖ ≤ ε / 2 * bernsteinRate g t := by
    have heq : k.eval T (continuousCesaro T q x) = k.eval T (continuousCesaro T q x - p) := by
      rw [k.eval_sub hT, h0, sub_zero]
    rw [heq]
    have hh := avg_kernel_bound hT g ht (continuousCesaro T q x - p)
    change ‖k.eval T (continuousCesaro T q x - p)‖ ≤ _ at hh
    have hQ : ‖continuousCesaro T q x - p‖ ≤ ε / (4 * (M + 1)) := by
      exact (by simpa only [dist_eq_norm] using he : ‖continuousCesaro T q x - p‖ < ε / (4 * (M + 1))).le
    have hsmall : 2 * M * ‖continuousCesaro T q x - p‖ ≤ ε / 2 := by
      have hden : 0 < 4 * (M+1) := by positivity
      have hh := (le_div_iff₀ hden).mp hQ
      nlinarith [norm_nonneg (continuousCesaro T q x - p)]
    exact hh.trans (by
      calc _ = (2*M*‖continuousCesaro T q x - p‖) * bernsteinRate g t := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (hpos t ht).le)
  have hq' : ‖k.eval T x - k.eval T (continuousCesaro T q x)‖ ≤ t⁻¹ * C := by
    have hE : ‖k.eval T x - k.eval T (continuousCesaro T q x)‖ ≤ t⁻¹ * C := by
      rw [← k.eval_sub hT, ← average_eval hT hq]
      let K : X →L[ℂ] X := LinearMap.mkContinuous
        { toFun := k.eval T, map_add' := k.eval_add hT, map_smul' := fun c w => k.eval_smul T c w }
        (2 * M * bernsteinRate g t) (avg_kernel_bound hT g ht)
      have hL : k.eval T (x - measureEval (averageMeasure q) T x) =
          ∫ s : ℝ≥0, k.eval T (x - T (s : ℝ) x) ∂averageMeasure q := by
        have he : (∫ s : ℝ≥0, (x - T (s : ℝ) x) ∂averageMeasure q) = x - measureEval (averageMeasure q) T x := by
          rw [integral_sub (integrable_const x) (orbit_int (averageMeasure q) hT x), integral_const,
            average_mass hq, one_smul]; rfl
        exact congrArg K he.symm |>.trans (K.integral_comp_comm ((integrable_const x).sub (orbit_int (averageMeasure q) hT x))).symm
      rw [hL]
      have hs : ∀ᵐ s : ℝ≥0 ∂averageMeasure q, (s : ℝ) ≤ q := by
        rw [averageMeasure, Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal q⁻¹ ≠ 0), window, nonnegativeMap]
        exact (ae_map_iff measurable_real_toNNReal.aemeasurable (measurableSet_le measurable_coe_nnreal_real measurable_const)).mpr
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2)
      calc _ ≤ ∫ _ : ℝ≥0, t⁻¹ * C ∂averageMeasure q := by
            apply norm_integral_le_of_norm_le (integrable_const _)
            filter_upwards [hs] with s hs
            have hh := avg_difference_uniform hT g x ht s.2
            simp only [ha, mul_zero, zero_mul, zero_add] at hh
            refine hh.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le))
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add_right
            refine integral_mono_ae ?_ (levy_min g q hq) (.of_forall fun v => min_le_min_left _ hs)
            rcases s.2.eq_or_lt with hs0 | hs0
            · exact (integrable_zero _ _ _).congr ((levy_pos g).mono fun v hv => by
                exact ((congrArg (min v) hs0.symm).trans (min_eq_right hv.le)).symm)
            · exact levy_min g (s:ℝ) hs0
           _ = _ := by rw [integral_const, average_mass hq, one_smul]
    exact hE
  have hb : t⁻¹ * C ≤ ε / 2 * bernsteinRate g t := by
    rw [inv_mul_eq_div, div_le_iff₀ ht]
    have hh := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hbig
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hh
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hpos t ht).le, avg_graph hT g hxy ht]
  change ‖k.eval T x‖ ≤ _
  calc _ ≤ ‖k.eval T x - k.eval T (continuousCesaro T q x)‖ + ‖k.eval T (continuousCesaro T q x)‖ := by
          simpa only [sub_add_cancel] using norm_add_le (k.eval T x - k.eval T (continuousCesaro T q x))
            (k.eval T (continuousCesaro T q x))
       _ ≤ _ := (add_le_add (hq'.trans hb) hav).trans_eq (by ring)

-- An eventual bound on t r(t) forces zero constant term and a finite first moment.
private theorem bounded_rate_moment (g : BernsteinData)
    (h : Asymptotics.IsBigO atTop (fun t => t * bernsteinRate g t) (fun _ => (1:ℝ))) :
    g.a = 0 ∧ Integrable (fun s : ℝ => s) g.mu := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have hbound (t : ℝ) (ht : 0 < t) (ht' : N ≤ t) :
      g.a / 2 * t + g.b + ∫ s, min s t ∂g.mu ≤ C := by
    rw [← rate_formula g ht]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hN t ht')
  have hnon (t : ℝ) (ht : 0 < t) : 0 ≤ ∫ s, min s t ∂g.mu :=
    integral_nonneg_of_ae ((levy_pos g).mono fun s hs => le_min hs.le ht.le)
  have hzero : g.a = 0 := by
    by_contra ha
    have hap : 0 < g.a := lt_of_le_of_ne g.a_nonneg (Ne.symm ha)
    let t := max 1 (max N (C / (g.a / 2) + 1))
    have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have ht' : N ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hc : C / (g.a / 2) < t := (by linarith : C / (g.a / 2) < C / (g.a / 2) + 1).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
    have H := (div_lt_iff₀ (by positivity : 0 < g.a / 2)).mp hc
    linarith [hbound t ht ht', hnon t ht, g.b_nonneg]
  refine ⟨hzero, measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((levy_pos g).mono fun _ hs => hs.le)]
  let A : ℕ → ℝ := fun n => max 1 (max N n)
  have hm : Monotone A := fun n m h => max_le_max_left _ (max_le_max_left _ (by exact_mod_cast h))
  have hA (n : ℕ) : 0 < A n := zero_lt_one.trans_le (le_max_left _ _)
  have hAN (n : ℕ) : N ≤ A n := (le_max_left _ _).trans (le_max_right _ _)
  let F : ℕ → ℝ → ℝ≥0∞ := fun n s => ENNReal.ofReal (min s (A n))
  have hs (s : ℝ) : ENNReal.ofReal s = ⨆ n, F n s := by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt s
      exact (show ENNReal.ofReal s = F n s by change _ = ENNReal.ofReal (min s (A n)); rw [min_eq_left (hn.le.trans ((le_max_right _ _).trans (le_max_right _ _)))]).le.trans (le_iSup (fun n : ℕ => F n s) n)
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [hs]
  rw [lintegral_iSup (f := F) (fun n => show Measurable (fun s => ENNReal.ofReal (min s (A n))) by fun_prop) (fun n m h s => ENNReal.ofReal_le_ofReal (min_le_min_left _ (hm h)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  change (∫⁻ s, ENNReal.ofReal (min s (A n)) ∂g.mu) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (levy_min g _ (hA n))
    ((levy_pos g).mono fun s hs => le_min hs.le (hA n).le)]
  apply ENNReal.ofReal_le_ofReal
  have hb := hbound _ (hA n) (hAN n)
  rw [hzero] at hb
  linarith [g.b_nonneg]

private def momentMeasure (g : BernsteinData) := windowMix g.mu (fun _ => 0) id

private theorem moment_symbol (g : BernsteinData) (ha : g.a = 0) (hm : Integrable (fun s : ℝ => s) g.mu)
    (z : ℂ) (hz : 0 < z.re) :
    let H := atom g.b 0 + momentMeasure g
    bernsteinValue g z = z * complexLaplace H z := by
  have : SFinite g.mu := levy_sfinite g
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hNN : ∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ s := (levy_pos g).mono fun s hs => ⟨le_rfl, hs.le⟩
  have hi : Integrable (fun s : ℝ => id s - 0) g.mu := by simpa using hm
  have : IsFiniteMeasure (momentMeasure g) := windowMix_finite _ _ _ measurable_const measurable_id hi
  simp only [bernsteinValue, ha, Complex.ofReal_zero, zero_add, complexLaplace]
  rw [integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le)]
  change (g.b : ℂ) * z + _ = z * (complexLaplace (atom g.b 0) z + complexLaplace (momentMeasure g) z)
  rw [atom_laplace g.b_nonneg, momentMeasure, windowMix_laplace _ _ _ measurable_const measurable_id hNN hi hz.le]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_add, ← integral_const_mul, mul_comm z (g.b:ℂ)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  dsimp only [id]
  rw [exp_interval z hz0, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_div_cancel₀ _ hz0]

private theorem graph_range_subset_generator {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T)
    (g : BernsteinData) (ha : g.a = 0) (hm : Integrable (fun s : ℝ => s) g.mu) :
    graphRange (hpGraph T (bernsteinValue g)) ⊆ graphRange (negativeGenerator T) := by
  have : SFinite g.mu := levy_sfinite g
  have : IsFiniteMeasure (momentMeasure g) :=
    windowMix_finite _ _ _ measurable_const measurable_id (by simpa using hm)
  let H := RealKernel.ofMeasure (atom g.b 0 + momentMeasure g)
  let D : RealKernel := ⟨Measure.dirac 0, resolventMeasure, inferInstance, inferInstance⟩
  have hD (z : ℂ) : D.symbol z = 1 - complexLaplace resolventMeasure z := by
    simp [D, RealKernel.symbol, complexExponential, complexLaplace]
  rintro y ⟨x, hxy⟩
  refine ⟨H.eval T x, ?_⟩
  have he := hpGraph_eval_eq hT (bernsteinValue g) (D.mul H) resolventKernel hxy (fun z hz => by
    have hz' : 0 < (z : ℂ).re := by simpa using hz
    rw [← RealKernel.symbol_ofReal, ← RealKernel.symbol_ofReal, RealKernel.symbol_mul _ _ hz'.le,
      hD, resolvent_laplace hz', resolventKernel_symbol _ hz', moment_symbol g ha hm _ hz', ofMeasure_symbol]
    have hn : (1 + (z:ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + z ≠ 0)
    field_simp
    ring)
  rw [RealKernel.eval_mul _ _ hT, RealKernel.eval, measureEval, integral_dirac, NNReal.coe_zero,
    time_zero hT, resolventKernel_eval hT] at he
  change H.eval T x - measureEval resolventMeasure T (H.eval T x) = _ at he
  change semigroupResolventOne T (H.eval T x + y) = H.eval T x
  rw [← resolvent_eval hT, measureEval_add _ hT, resolvent_eval hT y, ← he, add_sub_cancel]

private theorem generator_range_bigO {T : ℝ → X →L[ℂ] X} (hT : BoundedC0 T) {y : X}
    (hy : y ∈ graphRange (negativeGenerator T)) :
    Asymptotics.IsBigO atTop (fun t => ‖continuousCesaro T t y‖) (fun t : ℝ => t⁻¹) := by
  obtain ⟨x, hx⟩ := hy
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨‖x‖ + semigroupBound T * ‖x‖, (eventually_gt_atTop (0:ℝ)).mono fun t ht => ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), generator_cesaro hT hx ht, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le x (T t x)).trans
    (add_le_add le_rfl (orbit_norm hT ht.le x))) (norm_nonneg (t⁻¹ : ℝ))

private theorem generalized_rate (g : BernsteinData) (hpos : ∀ t > (0:ℝ), 0 < bernsteinRate g t)
    (T : ℝ → X →L[ℂ] X) (hT : BoundedC0 T) : GeneralRateConclusion g T := by
  refine ⟨fun x y hxy t ht => ?_, ?_, ?_⟩
  · rw [avg_graph hT g hxy ht]
    exact avg_kernel_bound hT g ht x
  · rintro ⟨hdiv, ha, hmean⟩ y ⟨x, hxy⟩
    exact avg_littleO hT g hpos hdiv ha hmean hxy
  · intro h
    obtain ⟨ha, hm⟩ := bounded_rate_moment g h
    have hsub := graph_range_subset_generator hT g ha hm
    exact ⟨hsub, fun _ hy => generator_range_bigO hT (hsub hy)⟩


-- Construct the representing measure from the right derivative of t r(t).
private theorem rate_derivative (f : ℝ → ℝ) (hc : ConcaveOn ℝ (Ioi 0) f) :
    ∃ d : ℝ → ℝ, (∀ x > 0, HasDerivWithinAt f (d x) (Ioi x) x) ∧
      AntitoneOn d (Ioi 0) ∧ (∀ x > 0, ContinuousWithinAt d (Ici x) x) := by
  let d : ℝ → ℝ := fun x => -(derivWithin (-f) (Ioi x) x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivWithinAt f (d x) (Ioi x) x := by
    have hxi : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
    simpa only [neg_neg, d] using (hc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hxi).neg
  have hanti : AntitoneOn d (Ioi 0) := by
    intro x hx y hy hxy
    apply neg_le_neg
    apply hc.neg.monotoneOn_rightDeriv _ _ hxy <;> simpa only [interior_Ioi] using ‹_›
  refine ⟨d, hd, hanti, fun x hx => continuousWithinAt_Ioi_iff_Ici.mp ?_⟩
  have hb : BddAbove (d '' Ioi x) := ⟨d x, by
    rintro _ ⟨y, hy, rfl⟩
    exact hanti hx (hx.trans hy) hy.le⟩
  have hlim := (hanti.mono (Ioi_subset_Ioi hx.le)).tendsto_nhdsGT hb
  change Tendsto d (𝓝[>] x) (𝓝 (d x))
  suffices h : sSup (d '' Ioi x) = d x by simpa only [h] using hlim
  apply le_antisymm
  · exact csSup_le ((nonempty_Ioi (a := x)).image d) (fun _ ⟨y, hy, he⟩ =>
      he ▸ hanti hx (hx.trans hy) hy.le)
  · apply le_of_tendsto (show Tendsto (slope f x) (𝓝[>] x) (𝓝 (d x)) from
      (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp (hd x hx))
    filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with z (hz : x < z)
    have hsl : Tendsto (fun y => slope f y z) (𝓝[>] x) (𝓝 (slope f x z)) := by
      simp only [slope_def_field]
      have hfc := (hc.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds hx)
      exact ((tendsto_const_nhds.sub hfc.tendsto).div
        (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr hz.ne')).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hsl
    filter_upwards [Ioo_mem_nhdsGT hz] with y hy
    exact (hc.slope_le_of_hasDerivWithinAt_Ioi (hx.trans hy.1) (hx.trans hz) hy.2
      (hd y (hx.trans hy.1))).trans (le_csSup hb (mem_image_of_mem d hy.1))

private theorem rate_layerCake (μ : Measure ℝ) (d : ℝ → ℝ) (A : ℝ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (hd : ∀ x > 0, A ≤ d x)
    (htail : ∀ x > 0, μ (Ioi x) = ENNReal.ofReal (d x - A))
    (t : ℝ) (ht : 0 < t) (hi : IntegrableOn (fun x => d x - A) (Ioc 0 t)) :
    Integrable (fun s => min s t) μ ∧
      (∫ s, min s t ∂μ) = ∫ x in (0 : ℝ)..t, (d x - A) := by
  have hnn : 0 ≤ᵐ[μ] (fun s => min s t) := hp.mono fun s hs => le_min hs.le ht.le
  have hmeas : Measurable (fun s => min s t) := (measurable_id.min measurable_const)
  have hL : (∫⁻ s, ENNReal.ofReal (min s t) ∂μ) = ∫⁻ x in Ioc 0 t, ENNReal.ofReal (d x - A) := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo 0 t =ᵐ[volume] Ioc 0 t),
      lintegral_eq_lintegral_meas_lt μ hnn hmeas.aemeasurable,
      ← (Measure.restrict_restrict (μ := volume) (s := Ioo 0 t) (t := Ioi 0) measurableSet_Ioo).trans
        (congrArg (volume.restrict) (inter_eq_self_of_subset_left Ioo_subset_Ioi_self)),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    change 0 < x at hx
    by_cases hxt : x < t
    · simp only [lt_min_iff, hxt, and_true, indicator_of_mem (show x ∈ Ioo 0 t from ⟨hx,hxt⟩)]
      exact htail x hx
    · have hnot : x ∉ Ioo 0 t := fun hx' => hxt hx'.2
      simp [hxt, hnot]
  have hdn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] fun x => d x - A :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => sub_nonneg.mpr (hd x hx.1)
  have hf : Integrable (fun s => min s t) μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (hL ▸ (hasFiniteIntegral_iff_ofReal hdn).mp hi.2)⟩
  refine ⟨hf, ?_⟩
  rw [intervalIntegral.integral_of_le ht.le,
    integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hdn hi.aestronglyMeasurable, hL]

private theorem realize_prescribed_rate (r : ℝ → ℝ) (hr : ∀ t, 0 < t → 0 < r t)
    (hm : MonotoneOn (fun t => t * r t) (Ioi 0))
    (hc : ConcaveOn ℝ (Ioi 0) (fun t => t * r t)) :
    ∃ g : BernsteinData, ∀ t, 0 < t → r t = bernsteinRate g t := by
  let f : ℝ → ℝ := fun t => t * r t
  obtain ⟨d, hd, hdanti, hdcont⟩ := rate_derivative f hc
  have hdn (x : ℝ) (hx : 0 < x) : 0 ≤ d x := by
    have hx' : x < x + 1 := by linarith
    exact (by rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr
      (hm hx (hx.trans hx') hx'.le)) (sub_nonneg.mpr hx'.le) : 0 ≤ slope f x (x + 1)) |>.trans
      (hc.slope_le_of_hasDerivWithinAt_Ioi hx (hx.trans hx') hx' (hd x hx))
  let B := sInf (f '' Ioi 0)
  have hB : 0 ≤ B := le_csInf ((nonempty_Ioi (a := (0:ℝ))).image f) (by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_nonneg hx.le (hr x hx).le)
  have hfB : Tendsto f (𝓝[>] 0) (𝓝 B) := hm.tendsto_nhdsGT ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_nonneg hx.le (hr x hx).le⟩
  let h : StieltjesFunction ℝ :=
    ⟨fun x => -d (Real.exp x), fun x y hxy => neg_le_neg
      (hdanti (Real.exp_pos x) (Real.exp_pos y) (Real.exp_le_exp.mpr hxy)), by
        intro x
        have hcont := (hdcont _ (Real.exp_pos x)).neg
        exact hcont.comp (Real.continuous_exp.continuousWithinAt :
          ContinuousWithinAt Real.exp (Ici x) x) (fun y hy => Real.exp_le_exp.mpr hy)⟩
  let A := ⨅ x : ℝ, d (Real.exp x)
  have hbdd : BddBelow (range (fun x => d (Real.exp x))) := ⟨0, by
    rintro _ ⟨x, rfl⟩; exact hdn _ (Real.exp_pos x)⟩
  have hA : 0 ≤ A := le_ciInf (fun x => hdn _ (Real.exp_pos x))
  have hAd (x : ℝ) (hx : 0 < x) : A ≤ d x := by
    simpa only [Real.exp_log hx] using ciInf_le hbdd (Real.log x)
  have hhA : Tendsto h atTop (𝓝 (-A)) :=
    (tendsto_atTop_ciInf (fun _ _ hxy => hdanti (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr hxy)) hbdd).neg
  let μ := h.measure.map Real.exp
  have hsupp : μ (Iic 0) = 0 := by
    rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Iic]
    have : Real.exp ⁻¹' Iic 0 = ∅ := by ext; simp [Real.exp_pos]
    rw [this, measure_empty]
  have hμpos : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; simpa only [not_lt, Iic] using hsupp
  have htail (x : ℝ) (hx : 0 < x) : μ (Ioi x) = ENNReal.ofReal (d x - A) := by
    rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioi]
    have : Real.exp ⁻¹' Ioi x = Ioi (Real.log x) := by
      ext y; exact (Real.log_lt_iff_lt_exp hx).symm
    rw [this, h.measure_Ioi hhA]
    change ENNReal.ofReal (-A - -d (Real.exp (Real.log x))) = _
    rw [Real.exp_log hx, neg_sub_neg]
  have hfin (l b : ℝ) (hl : 0 < l) : μ (Icc l b) < ⊤ := by
    have hsub : Icc l b ⊆ Ioi (l / 2) := fun x hx => (half_lt_self hl).trans_le hx.1
    exact (measure_mono hsub).trans_lt (htail _ (half_pos hl) ▸ ENNReal.ofReal_lt_top)
  let f₀ := Function.update f 0 B
  have hf₀ (t : ℝ) (ht : 0 < t) : ContinuousOn f₀ (Icc 0 t) := by
    intro x hx
    obtain h | h := eq_or_lt_of_le hx.1
    · subst x
      apply ContinuousWithinAt.mono _ (Icc_subset_Ici_self)
      rw [continuousWithinAt_update_same, Ici_sdiff_left]
      exact hfB
    · have he : f₀ =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
        exact Function.update_of_ne (ne_of_gt hy) B f
      exact (((hc.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds h)).congr he.symm).continuousWithinAt
  have heq (t : ℝ) (ht : 0 < t) : IntegrableOn (fun x => d x - A) (Ioc 0 t) ∧
      (∫ x in (0 : ℝ)..t, d x - A) = f t - B - A * t := by
    let F : ℝ → ℝ := fun x => f₀ x - A * x
    have hFc : ContinuousOn F (Icc 0 t) := (hf₀ t ht).sub (by fun_prop)
    have hFd (x : ℝ) (hx : x ∈ Ioo 0 t) : HasDerivWithinAt F (d x - A) (Ioi x) x := by
      have h0 : HasDerivWithinAt f₀ (d x) (Ioi x) x := by
        refine (hd x hx.1).congr_of_eventuallyEq ?_ (Function.update_of_ne (ne_of_gt hx.1) B f)
        filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with y hy
        exact Function.update_of_ne (ne_of_gt (hx.1.trans hy)) B f
      have hlin : HasDerivAt (fun y : ℝ => A * y) A x := by
        simpa only [mul_one, id] using (hasDerivAt_id x).const_mul A
      exact h0.fun_sub hlin.hasDerivWithinAt
    have hi := intervalIntegral.integrableOn_deriv_right_of_nonneg hFc hFd
      (fun x hx => sub_nonneg.mpr (hAd x hx.1))
    refine ⟨hi, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le hFc hFd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)]
    simp [F, f₀, ne_of_gt ht]
    ring
  have minIntegral (t : ℝ) (ht : 0 < t) := rate_layerCake μ d A hμpos hAd htail t ht (heq t ht).1
  have hlevy : Integrable (fun s => s / (1 + s)) μ := by
    refine (minIntegral 1 one_pos).1.mono' ((by fun_prop : Measurable (fun s : ℝ => s / (1 + s))).aestronglyMeasurable) ?_
    filter_upwards [hμpos] with s hs
    rw [Real.norm_of_nonneg (div_nonneg hs.le (by linarith))]
    rw [le_min_iff]
    constructor <;> rw [div_le_iff₀ (by linarith : 0 < 1 + s)] <;> nlinarith
  let g : BernsteinData := ⟨2 * A, B, μ, by positivity, hB, hsupp, hfin, hlevy⟩
  refine ⟨g, fun t ht => ?_⟩
  have hscale : (fun s : ℝ => t * min (s / t) 1) = fun s => min s t := by
    funext s
    rw [mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne']
  have H : t * r t = t * bernsteinRate g t := by
    rw [bernsteinRate, mul_add, mul_add, ← integral_const_mul, hscale]
    change t * r t = t * (2 * A / 2) + t * (B / t) + ∫ s, min s t ∂μ
    rw [(minIntegral t ht).2, (heq t ht).2, mul_div_cancel₀ _ ht.ne']
    simp only [f]
    ring
  exact mul_left_cancel₀ ht.ne' H

end PrescribedRate

universe u

/-- Corollary 3.5. The representing data depend only on the prescribed rate. -/
theorem solution (r : ℝ → ℝ) (hr : ∀ t, 0 < t → 0 < r t)
    (hm : MonotoneOn (fun t => t * r t) (Ioi 0))
    (hc : ConcaveOn ℝ (Ioi 0) (fun t => t * r t)) :
    ∃ g : BernsteinData, (∀ t, 0 < t → r t = bernsteinRate g t) ∧
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (T : ℝ → Y →L[ℂ] Y), BoundedC0 T → GeneralRateConclusion g T := by
  obtain ⟨g, hg⟩ := PrescribedRate.realize_prescribed_rate r hr hm hc
  refine ⟨g, hg, ?_⟩
  intro Y _ _ _ T hT
  exact PrescribedRate.generalized_rate g (fun t ht => hg t ht ▸ hr t ht) T hT
