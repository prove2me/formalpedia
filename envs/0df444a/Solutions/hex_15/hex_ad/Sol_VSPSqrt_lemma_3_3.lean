-- Prove2me | solution 1 for VSPSqrt.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:36:40.536448+00:00
-- url     : https://prove2.me/submissions/06fc0a06-8059-4251-8a6c-854fb7d99251

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian
import Theorems.hex_15.hex_01.Thm_VSPSqrt_lemma_3_2

open MeasureTheory ProbabilityTheory

namespace VSPSqrt.TruncAux

variable {n : ℕ}
instance (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by unfold gaussVec; infer_instance

lemma measurable_starProj :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma measurable_starProj_perp :
    Measurable (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) := by
  have : (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) =
      fun H => 1 - H.starProjection := by
    funext H; exact Submodule.starProjection_orthogonal' H
  rw [this]
  exact measurable_const.sub measurable_starProj

/-- normalized projection -/
noncomputable def phi (L : Vec n →L[ℝ] Vec n) (g : Vec n) : Vec n := ‖L g‖⁻¹ • L g

lemma measurable_phi : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => phi p.1 p.2) := by
  have h : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    (isBoundedBilinearMap_apply.continuous).measurable
  unfold phi
  exact (h.norm.inv).smul h

lemma measurableSet_sphere : MeasurableSet (Sphere n : Set (Vec n)) :=
  Metric.isClosed_sphere.measurableSet

/-- A measurable retraction onto the sphere. -/
noncomputable def retr (x0 : Sphere n) (y : Vec n) : Sphere n :=
  haveI := Classical.dec; if h : y ∈ Sphere n then ⟨y, h⟩ else x0

lemma measurable_retr (x0 : Sphere n) : Measurable (retr x0) := by
  unfold retr
  classical
  exact Measurable.dite (s := (Sphere n : Set (Vec n))) (f := id) measurable_id
    (g := fun _ => x0) measurable_const measurableSet_sphere

lemma retr_coe (x0 : Sphere n) (x : Sphere n) : retr x0 (x : Vec n) = x := by
  simp [retr]

lemma integral_sphereLaw (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (t : Sphere n → ℝ)
    (ht : Measurable t) :
    ∫ x, t x ∂(sphereLaw n V) =
      ∫ g, (Sphere n : Set (Vec n)).indicator (fun y => t (retr x0 y))
        (phi V.starProjection g) ∂(gaussVec n) := by
  unfold sphereLaw
  have h2 := integral_subtype_comap (μ := (gaussVec n).map
      (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g)) measurableSet_sphere
      (fun y => t (retr x0 y))
  simp only [retr_coe] at h2
  rw [h2, ← integral_indicator measurableSet_sphere]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [integral_map hφ.aemeasurable]
  · rfl
  · exact ((ht.comp (measurable_retr x0)).indicator measurableSet_sphere).aestronglyMeasurable

/-- Gaussian measure of a proper subspace vanishes. -/
lemma gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L = gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0


lemma measurableSet_notLI (k : ℕ) :
    MeasurableSet {G : Fin k → Vec n | ¬ LinearIndependent ℝ G} :=
  (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vec n) (ι := Fin k)).measurableSet.compl

lemma finrank_vec : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

lemma span_ne_top_of_lt {k : ℕ} (hk : k < n) (g : Fin k → Vec n) (hg : LinearIndependent ℝ g) :
    Submodule.span ℝ (Set.range g) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_eq_card hg
  rw [h, finrank_top, finrank_vec, Fintype.card_fin] at h1
  omega

lemma ae_linearIndependent : ∀ k : ℕ, k ≤ n →
    ∀ᵐ G ∂(Measure.pi fun _ : Fin k => gaussVec n), LinearIndependent ℝ G := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Filter.Eventually.of_forall fun G => linearIndependent_empty_type
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [ae_iff] at ih' ⊢
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec n) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussVec n) 0
    set B := {G : Fin (k + 1) → Vec n | ¬ LinearIndependent ℝ G}
    set C := e.symm ⁻¹' B
    have hC : MeasurableSet C := e.symm.measurable (measurableSet_notLI (k + 1))
    have hB : B = e ⁻¹' C := by
      simp [C, Set.preimage_preimage]
    rw [hB, hmp.measure_preimage_equiv, Measure.prod_apply_symm hC]
    rw [lintegral_eq_zero_iff']
    · rw [Filter.EventuallyEq, ae_iff] at *
      refine measure_mono_null ?_ ih'
      intro g hg
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hg ⊢
      intro hgi
      apply hg
      have hslice : (fun x => (x, g)) ⁻¹' C ⊆ (Submodule.span ℝ (Set.range g) : Set (Vec n)) := by
        intro a ha
        simp only [Set.mem_preimage, C, B, Set.mem_ofPred_eq] at ha
        have he : e.symm (a, g) = Fin.cons a g := by
          ext1 j
          refine Fin.cases ?_ ?_ j
          · simp [e]
          · intro j; simp [e]
        rw [he, linearIndependent_finCons] at ha
        by_contra hna
        exact ha ⟨hgi, hna⟩
      exact measure_mono_null hslice
        (gaussVec_submodule_eq_zero _ (span_ne_top_of_lt (by omega) g hgi))
    · exact (measurable_measure_prodMk_right hC).aemeasurable


/-- The Gram formula for the projection onto the span of `G`. -/
noncomputable def projFormula {k : ℕ} (G : Fin k → Vec n) : Vec n →L[ℝ] Vec n :=
  ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j) • (innerSL ℝ (G j)).smulRight (G i)

lemma projFormula_apply {k : ℕ} (G : Fin k → Vec n) (x : Vec n) :
    projFormula G x = ∑ i, ∑ j, ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) • G i := by
  simp [projFormula, mul_smul]

lemma projFormula_eq {k : ℕ} (G : Fin k → Vec n) (hG : LinearIndependent ℝ G) :
    (Submodule.span ℝ (Set.range G)).starProjection = projFormula G := by
  have hdet : (Matrix.gram ℝ G).det ≠ 0 := (Matrix.det_gram_ne_zero_iff_linearIndependent).mpr hG
  have hmul : Matrix.gram ℝ G * (Matrix.gram ℝ G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  ext1 x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [projFormula_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      rw [inner_sub_left, projFormula_apply, sum_inner]
      simp_rw [sum_inner, inner_smul_left]
      have key : ∀ j, ∑ i, (Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G i) (G l) =
          if l = j then 1 else 0 := by
        intro j
        have := congrFun (congrFun hmul l) j
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.gram_apply, real_inner_comm (G l) (G i)]
        ring
      have : ∑ i, ∑ j, (starRingEnd ℝ) ((Matrix.gram ℝ G)⁻¹ i j * inner ℝ (G j) x) *
          inner ℝ (G i) (G l) = ∑ j, inner ℝ (G j) x * (if l = j then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← key j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [conj_trivial]
        ring
      rw [this]
      simp [real_inner_comm]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

lemma measurable_projFormula (k : ℕ) :
    Measurable (fun G : Fin k → Vec n => projFormula G) := by
  have hgram : Continuous (fun G : Fin k → Vec n => Matrix.gram ℝ G) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.gram_apply]
    exact (continuous_apply i).inner (continuous_apply j)
  have hinv : ∀ i j, Measurable (fun G : Fin k → Vec n => (Matrix.gram ℝ G)⁻¹ i j) := by
    intro i j
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hgram.matrix_det.measurable.inv).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hgram.matrix_adjugate)).measurable
  unfold projFormula
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine (hinv i j).smul ?_
  apply Continuous.measurable
  have h1 : Continuous fun G : Fin k → Vec n => innerSL ℝ (G j) :=
    (innerSL ℝ).continuous.comp (continuous_apply j)
  exact (ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)).continuous₂.comp₂ h1 (continuous_apply i)
    |>.congr fun G => rfl

/-- The span map. -/
noncomputable def spanMap {k : ℕ} (G : Fin k → Vec n) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ (Set.range G)

lemma aemeasurable_spanMap (k : ℕ) (hk : k ≤ n) :
    AEMeasurable (fun G : Fin k → Vec n => spanMap G)
      (Measure.pi fun _ : Fin k => gaussVec n) := by
  classical
  let f' : (Fin k → Vec n) → Submodule ℝ (Vec n) :=
    fun G => if LinearIndependent ℝ G then spanMap G else ⊥
  have hsp : Measurable (fun G => (f' G).starProjection) := by
    have : (fun G => (f' G).starProjection) = fun G =>
        if LinearIndependent ℝ G then projFormula G else 0 := by
      funext G
      by_cases h : LinearIndependent ℝ G
      · simp only [f', if_pos h, spanMap]; exact projFormula_eq G h
      · simp only [f', if_neg h]; exact Submodule.starProjection_bot
    rw [this]
    exact Measurable.ite (measurableSet_notLI k).of_compl (measurable_projFormula k)
      measurable_const
  have hf' : Measurable f' := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap f' (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
      H.starProjection) (borel _)) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hsp
  refine ⟨f', hf', ?_⟩
  filter_upwards [ae_linearIndependent k hk] with G hG
  simp [f', hG]

instance grassLaw_prob (n : ℕ) : IsProbabilityMeasure (grassLaw n) := by
  unfold grassLaw
  exact Measure.isProbabilityMeasure_map (aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _))


lemma phi_mem_sphere (V : Submodule ℝ (Vec n)) (g : Vec n) (hg : g ∉ Vᗮ) :
    phi V.starProjection g ∈ (Sphere n : Set (Vec n)) := by
  have h0 : V.starProjection g ≠ 0 := fun h => hg ((Submodule.starProjection_apply_eq_zero_iff V).mp h)
  rw [mem_sphere_zero_iff_norm, phi, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

lemma phi_mem (V : Submodule ℝ (Vec n)) (g : Vec n) : phi V.starProjection g ∈ V :=
  V.smul_mem _ (V.starProjection_apply_mem g)

lemma measurable_sphereInt {α : Type} [MeasurableSpace α] (x0 : Sphere n)
    (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hV : Measurable (fun H => (V H).starProjection))
    (F : α × Sphere n × Submodule ℝ (Vec n) → ℝ) (hF : Measurable F) :
    Measurable (fun p : α × Submodule ℝ (Vec n) => ∫ x, F (p.1, x, p.2) ∂(sphereLaw n (V p.2))) := by
  have hrw : (fun p : α × Submodule ℝ (Vec n) => ∫ x, F (p.1, x, p.2) ∂(sphereLaw n (V p.2))) =
      fun p => ∫ g, (Sphere n : Set (Vec n)).indicator (fun y => F (p.1, retr x0 y, p.2))
        (phi (V p.2).starProjection g) ∂(gaussVec n) := by
    funext p
    exact integral_sphereLaw x0 (V p.2) (fun x => F (p.1, x, p.2))
      (hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  rw [hrw]
  have hΦ : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
      phi (V q.1.2).starProjection q.2) := by
    have h1 : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n => q.1.2) :=
      measurable_snd.comp measurable_fst
    have h2 : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
        ((V q.1.2).starProjection, q.2)) := (hV.comp h1).prodMk measurable_snd
    have h3 := (measurable_phi (n := n)).comp h2
    exact h3
  have hG : Measurable (fun r : (α × Submodule ℝ (Vec n)) × Vec n =>
      (Set.univ ×ˢ (Sphere n : Set (Vec n))).indicator
        (fun r : (α × Submodule ℝ (Vec n)) × Vec n => F (r.1.1, retr x0 r.2, r.1.2)) r) := by
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod measurableSet_sphere)
    exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_retr x0).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hK : Measurable (fun q : (α × Submodule ℝ (Vec n)) × Vec n =>
      (Sphere n : Set (Vec n)).indicator (fun y => F (q.1.1, retr x0 y, q.1.2))
        (phi (V q.1.2).starProjection q.2)) := by
    have hc := hG.comp (measurable_fst.prodMk hΦ)
    convert hc using 1
    funext q
    simp only [Function.comp_apply]
    by_cases h : phi (V q.1.2).starProjection q.2 ∈ (Sphere n : Set (Vec n))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by simpa using h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa using h)]
  exact (hK.stronglyMeasurable.integral_prod_right' (ν := gaussVec n)).measurable

lemma abs_sphereInt_le (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (t : Sphere n → ℝ)
    (ht : Measurable t) (hb : ∀ x, |t x| ≤ 1) : |∫ x, t x ∂(sphereLaw n V)| ≤ 1 := by
  rw [integral_sphereLaw x0 V t ht]
  have := norm_integral_le_of_norm_le_const (μ := gaussVec n) (C := 1)
    (f := fun g => (Sphere n : Set (Vec n)).indicator (fun y => t (retr x0 y))
        (phi V.starProjection g)) (Filter.Eventually.of_forall fun g => by
      simp only [Real.norm_eq_abs]
      by_cases h : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
      · rw [Set.indicator_of_mem h]; exact hb _
      · rw [Set.indicator_of_notMem h]; simp)
  simpa using this

lemma sphereInt_ge (x0 : Sphere n) (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) (t : Sphere n → ℝ)
    (ht : Measurable t) (hb : ∀ x, |t x| ≤ 1) (c : ℝ)
    (hc : ∀ x : Sphere n, (x : Vec n) ∈ V → c ≤ t x) : c ≤ ∫ x, t x ∂(sphereLaw n V) := by
  rw [integral_sphereLaw x0 V t ht]
  have hnull : gaussVec n (Vᗮ : Set (Vec n)) = 0 :=
    gaussVec_submodule_eq_zero _ (by rwa [Ne, Submodule.orthogonal_eq_top_iff])
  have hae : ∀ᵐ g ∂(gaussVec n), c ≤ (Sphere n : Set (Vec n)).indicator
      (fun y => t (retr x0 y)) (phi V.starProjection g) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro g hg
    by_contra hgV
    apply hg
    have hS := phi_mem_sphere V g hgV
    rw [Set.indicator_of_mem hS]
    have : retr x0 (phi V.starProjection g) = ⟨_, hS⟩ := by unfold retr; rw [dif_pos hS]
    rw [this]
    exact hc _ (phi_mem V g)
  have hint : Integrable (fun g => (Sphere n : Set (Vec n)).indicator
      (fun y => t (retr x0 y)) (phi V.starProjection g)) (gaussVec n) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun g => ?_)
    · exact (((ht.comp (measurable_retr x0)).indicator measurableSet_sphere).comp
        (measurable_phi.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      by_cases h : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
      · rw [Set.indicator_of_mem h]; exact hb _
      · rw [Set.indicator_of_notMem h]; simp
  have := integral_mono_ae (integrable_const c) hint hae
  simpa using this


lemma sphereLaw_finite (V : Submodule ℝ (Vec n)) : IsFiniteMeasure (sphereLaw n V) := by
  unfold sphereLaw
  constructor
  rw [(MeasurableEmbedding.subtype_coe measurableSet_sphere).comap_apply]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)

lemma measurable_sphereInt' (x0 : Sphere n) (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hV : Measurable (fun H => (V H).starProjection))
    (F : Sphere n × Submodule ℝ (Vec n) → ℝ) (hF : Measurable F) :
    Measurable (fun H => ∫ x, F (x, H) ∂(sphereLaw n (V H))) := by
  have h := measurable_sphereInt (α := Unit) x0 V hV (fun p => F (p.2.1, p.2.2))
    (hF.comp measurable_snd)
  have h2 : Measurable (fun H : Submodule ℝ (Vec n) => ((), H)) :=
    measurable_const.prodMk measurable_id
  have h3 := h.comp h2
  exact h3

lemma measurable_Vsel (yes : Bool) :
    Measurable (fun H : Submodule ℝ (Vec n) => (if yes then H else Hᗮ).starProjection) := by
  cases yes
  · simpa using (measurable_starProj_perp (n := n))
  · simpa using (measurable_starProj (n := n))

lemma integral_sphereLaw' (V : Submodule ℝ (Vec n)) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F x ∂(sphereLaw n V) =
      ∫ g, (Sphere n : Set (Vec n)).indicator F (phi V.starProjection g) ∂(gaussVec n) := by
  unfold sphereLaw
  have h2 := integral_subtype_comap (μ := (gaussVec n).map
      (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g)) measurableSet_sphere F
  rw [h2, ← integral_indicator measurableSet_sphere]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [integral_map hφ.aemeasurable]
  · rfl
  · exact (hF.indicator measurableSet_sphere).aestronglyMeasurable

lemma sphereLaw_univ (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) :
    sphereLaw n V Set.univ = 1 := by
  unfold sphereLaw
  rw [(MeasurableEmbedding.subtype_coe measurableSet_sphere).comap_apply, Set.image_univ,
    Subtype.range_coe]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [Measure.map_apply hφ measurableSet_sphere]
  have hnull : gaussVec n (Vᗮ : Set (Vec n)) = 0 :=
    gaussVec_submodule_eq_zero _ (by rwa [Ne, Submodule.orthogonal_eq_top_iff])
  apply le_antisymm (prob_le_one)
  have : ((Vᗮ : Set (Vec n)))ᶜ ⊆ (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) ⁻¹'
      (Sphere n : Set (Vec n)) := fun g hg => phi_mem_sphere V g hg
  calc (1 : ENNReal) = gaussVec n ((Vᗮ : Set (Vec n)))ᶜ := by
        rw [prob_compl_eq_one_sub (Submodule.closed_of_finiteDimensional _).measurableSet,
          hnull, tsub_zero]
    _ ≤ _ := measure_mono this

lemma sphereLaw_prob (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) :
    IsProbabilityMeasure (sphereLaw n V) := ⟨sphereLaw_univ V hV⟩

lemma sigmaU_prob (hn : 1 ≤ n) : IsProbabilityMeasure (sigmaU n) := by
  apply sphereLaw_prob
  intro h
  have : (Set.univ : Set (Vec n)) = (⊥ : Submodule ℝ (Vec n)) := by
    rw [← Submodule.top_coe (R := ℝ), h]
  have h1 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ∈ ((⊥ : Submodule ℝ (Vec n)) : Set (Vec n)) := by
    rw [← this]; trivial
  simp at h1

lemma integral_sigmaU (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F x ∂(sigmaU n) =
      ∫ g, (Sphere n : Set (Vec n)).indicator F (‖g‖⁻¹ • g) ∂(gaussVec n) := by
  unfold sigmaU
  rw [integral_sphereLaw' ⊤ F hF]
  simp [phi, Submodule.starProjection_top]

lemma sigmaU_invariant (U : Vec n ≃ₗᵢ[ℝ] Vec n) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F (U x) ∂(sigmaU n) = ∫ x : Sphere n, F x ∂(sigmaU n) := by
  rw [integral_sigmaU (fun x => F (U x)) (hF.comp U.continuous.measurable), integral_sigmaU F hF]
  have hmap : (gaussVec n).map U = gaussVec n := by
    unfold gaussVec; exact stdGaussian_map U
  have hG : Measurable (fun g : Vec n => (Sphere n : Set (Vec n)).indicator F (‖g‖⁻¹ • g)) :=
    (hF.indicator measurableSet_sphere).comp (measurable_id.norm.inv.smul measurable_id)
  conv_rhs => rw [← hmap]
  rw [integral_map U.continuous.measurable.aemeasurable hG.aestronglyMeasurable]
  congr 1; funext g
  have h1 : ‖U g‖⁻¹ • U g = U (‖g‖⁻¹ • g) := by simp
  rw [h1]
  by_cases hs : ‖g‖⁻¹ • g ∈ (Sphere n : Set (Vec n))
  · have hs' : U (‖g‖⁻¹ • g) ∈ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : U (‖g‖⁻¹ • g) ∉ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

section Alg
open MvPolynomial

/-- Angular-momentum operator `L_ab = x_a ∂_b - x_b ∂_a`. -/
noncomputable def Lop {m : ℕ} (a b : Fin m) (F : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  X a * pderiv b F - X b * pderiv a F

theorem Lop_mul {m : ℕ} (a b : Fin m) (F G : MvPolynomial (Fin m) ℝ) :
    Lop a b (F * G) = Lop a b F * G + F * Lop a b G := by
  simp only [Lop, pderiv_mul]; ring

lemma alg_pderiv_X {m : ℕ} (a b : Fin m) :
    pderiv b (X a : MvPolynomial (Fin m) ℝ) = if a = b then 1 else 0 := by
  classical
  rw [pderiv_X, Pi.single_apply]

lemma alg_LL {m : ℕ} (a b : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    Lop a b (Lop a b p) =
      (if a = b then X a * pderiv b p else 0) + X a * X a * pderiv b (pderiv b p)
        - X a * pderiv a p - X a * X b * pderiv b (pderiv a p)
        - X b * pderiv b p - X b * X a * pderiv a (pderiv b p)
        + (if b = a then X b * pderiv a p else 0) + X b * X b * pderiv a (pderiv a p) := by
  simp only [Lop, map_sub, pderiv_mul, alg_pderiv_X]
  split_ifs with h1 h2 h2
  · subst h1; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The general Casimir identity. -/
lemma alg_casimir_general {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ∑ a, ∑ b, Lop a b (Lop a b p) =
      2 * ((∑ a, X a * X a) * laplacianPoly p)
        - 2 * (∑ b, X b * pderiv b (∑ a, X a * pderiv a p))
        - 2 * ((m : MvPolynomial (Fin m) ℝ) - 2) * (∑ a, X a * pderiv a p) := by
  simp_rw [alg_LL]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin m, ∑ b : Fin m, (if a = b then X a * pderiv b p else 0) =
      ∑ a, X a * pderiv a p := by
    simp
  have h2 : ∑ a : Fin m, ∑ b : Fin m, (if b = a then X b * pderiv a p else 0) =
      ∑ a, X a * pderiv a p := by
    simp
  have h3 : ∑ a : Fin m, ∑ b : Fin m, X a * X a * pderiv b (pderiv b p) =
      (∑ a, X a * X a) * laplacianPoly p := by
    rw [laplacianPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ a : Fin m, ∑ b : Fin m, X b * X b * pderiv a (pderiv a p) =
      (∑ a, X a * X a) * laplacianPoly p := by
    rw [Finset.sum_comm]; exact h3
  have h5 : ∑ a : Fin m, ∑ _b : Fin m, X a * pderiv a p =
      (m : MvPolynomial (Fin m) ℝ) * ∑ a, X a * pderiv a p := by
    simp [Finset.mul_sum]
  have h6 : ∑ _a : Fin m, ∑ b : Fin m, X b * pderiv b p =
      (m : MvPolynomial (Fin m) ℝ) * ∑ a, X a * pderiv a p := by
    simp
  have h7 : ∑ a : Fin m, ∑ b : Fin m, X b * X a * pderiv a (pderiv b p) =
      ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
    rw [Finset.sum_comm]
  have hd : ∀ b : Fin m, pderiv b (∑ a, X a * pderiv a p) =
      pderiv b p + ∑ a, X a * pderiv b (pderiv a p) := by
    intro b
    rw [map_sum]
    simp only [pderiv_mul, alg_pderiv_X, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h8 : ∑ b, X b * pderiv b (∑ a, X a * pderiv a p) =
      ∑ a, X a * pderiv a p + ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
    have e : ∑ b : Fin m, ∑ a : Fin m, X b * (X a * pderiv b (pderiv a p)) =
        ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [hd, mul_add, Finset.sum_add_distrib, Finset.mul_sum, e]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  generalize (∑ a : Fin m, X a * pderiv a p) = E
  generalize (∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p)) = S
  generalize ((∑ a : Fin m, X a * X a) * laplacianPoly p) = Q
  ring

theorem casimir_harmonic {m j : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous j)
    (hΔ : laplacianPoly p = 0) :
    ∑ a, ∑ b, Lop a b (Lop a b p) =
      MvPolynomial.C (-2 * ((j : ℝ) * ((j : ℝ) + (m : ℝ) - 2))) * p := by
  rw [alg_casimir_general, hΔ]
  have hE0 : ∑ a, X a * pderiv a p = (j : MvPolynomial (Fin m) ℝ) * p := by
    rw [hp.sum_X_mul_pderiv, nsmul_eq_mul]
  have hE := hE0
  have hE2 : ∑ b, X b * pderiv b (∑ a, X a * pderiv a p) =
      (j : MvPolynomial (Fin m) ℝ) * ((j : MvPolynomial (Fin m) ℝ) * p) := by
    rw [hE]
    have : ∀ b, pderiv b ((j : MvPolynomial (Fin m) ℝ) * p) =
        (j : MvPolynomial (Fin m) ℝ) * pderiv b p := by
      intro b
      rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin m) ℝ), pderiv_C_mul]
    simp_rw [this]
    rw [← hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hE2, hE0]
  simp only [map_mul, map_neg, map_sub, map_add, map_natCast, map_ofNat]
  ring

/-! ### Harmonic decomposition -/

/-- `r = ∑ X_i²`. -/
noncomputable def alg_r (m : ℕ) : MvPolynomial (Fin m) ℝ := ∑ i, X i * X i

lemma alg_r_hom (m : ℕ) : (alg_r m).IsHomogeneous 2 := by
  unfold alg_r
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

lemma alg_lap_add {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (p + q) = laplacianPoly p + laplacianPoly q := by
  simp [laplacianPoly, Finset.sum_add_distrib]

lemma alg_lap_sub {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (p - q) = laplacianPoly p - laplacianPoly q := by
  simp [laplacianPoly, Finset.sum_sub_distrib]

lemma alg_lap_smul {m : ℕ} (c : ℝ) (p : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (c • p) = c • laplacianPoly p := by
  simp [laplacianPoly, Finset.smul_sum]

lemma alg_lap_sum {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ) :
    laplacianPoly (∑ i ∈ s, f i) = ∑ i ∈ s, laplacianPoly (f i) := by
  simp only [laplacianPoly, map_sum]
  rw [Finset.sum_comm]

lemma alg_lap_zero {m : ℕ} : laplacianPoly (0 : MvPolynomial (Fin m) ℝ) = 0 := by
  simp [laplacianPoly]

lemma alg_lap_mul {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (f * g) = laplacianPoly f * g + 2 * ∑ i, pderiv i f * pderiv i g +
      f * laplacianPoly g := by
  unfold laplacianPoly
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pderiv_mul, map_add]
  ring

lemma alg_pderiv_two {m : ℕ} (i : Fin m) : pderiv i (2 : MvPolynomial (Fin m) ℝ) = 0 := by
  rw [show (2 : MvPolynomial (Fin m) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

lemma alg_pderiv_r {m : ℕ} (i : Fin m) : pderiv i (alg_r m) = 2 * X i := by
  simp only [alg_r, map_sum, pderiv_mul, alg_pderiv_X, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

lemma alg_lap_r {m : ℕ} : laplacianPoly (alg_r m) = ((2 * m : ℕ) : MvPolynomial (Fin m) ℝ) := by
  unfold laplacianPoly
  simp only [alg_pderiv_r, pderiv_mul, alg_pderiv_two, pderiv_X_self, zero_mul, zero_add,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `Δ(r g) = (2m + 4e) g + r Δ g` for `g` homogeneous of degree `e`. -/
lemma alg_lap_r_mul {m e : ℕ} (g : MvPolynomial (Fin m) ℝ) (hg : g.IsHomogeneous e) :
    laplacianPoly (alg_r m * g) =
      ((2 * m + 4 * e : ℕ) : MvPolynomial (Fin m) ℝ) * g + alg_r m * laplacianPoly g := by
  have hE : ∑ i, X i * pderiv i g = (e : MvPolynomial (Fin m) ℝ) * g := by
    rw [hg.sum_X_mul_pderiv, nsmul_eq_mul]
  rw [alg_lap_mul, alg_lap_r]
  simp only [alg_pderiv_r]
  have : ∑ i, 2 * X i * pderiv i g = 2 * ∑ i, X i * pderiv i g := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, hE]
  push_cast; ring

lemma alg_r_pow_hom (m k : ℕ) : (alg_r m ^ k).IsHomogeneous (2 * k) := by
  have := (alg_r_hom m).pow k
  simpa [mul_comm] using this

/-- `Δ(r^{k+1} h) = 2(k+1)(2k+m+2d) r^k h` for `h` harmonic homogeneous of degree `d`. -/
lemma alg_lap_r_pow {m d : ℕ} (h : MvPolynomial (Fin m) ℝ) (hh : h.IsHomogeneous d)
    (hΔ : laplacianPoly h = 0) (k : ℕ) :
    laplacianPoly (alg_r m ^ (k + 1) * h) =
      ((2 * (k + 1) * (2 * k + m + 2 * d) : ℕ) : MvPolynomial (Fin m) ℝ) * (alg_r m ^ k * h) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [alg_lap_r_mul h hh, hΔ, mul_zero, add_zero]
    congr 2; ring
  | succ k ih =>
    have hg : (alg_r m ^ (k + 1) * h).IsHomogeneous (2 * (k + 1) + d) :=
      (alg_r_pow_hom m (k + 1)).mul hh
    rw [show alg_r m ^ (k + 1 + 1) * h = alg_r m * (alg_r m ^ (k + 1) * h) by ring,
      alg_lap_r_mul _ hg, ih]
    push_cast
    ring

lemma alg_pderiv_deg0 {m : ℕ} (φ : MvPolynomial (Fin m) ℝ) (h : φ.IsHomogeneous 0) (i : Fin m) :
    pderiv i φ = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

lemma alg_lap_hom {m d : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous d) :
    (laplacianPoly p).IsHomogeneous (d - 2) := by
  unfold laplacianPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hp.pderiv (i := i)).pderiv (i := i)
  simpa [Nat.sub_sub] using this

lemma alg_lap_lt_two {m d : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous d)
    (hd : d < 2) : laplacianPoly p = 0 := by
  unfold laplacianPoly
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := hp.pderiv (i := i)
  have : d - 1 = 0 := by omega
  rw [this] at h1
  exact alg_pderiv_deg0 _ h1 i

/-- Gauss decomposition of a homogeneous polynomial. -/
lemma alg_decomp_hom {m : ℕ} (hm : 1 ≤ m) : ∀ (d : ℕ) (p : MvPolynomial (Fin m) ℝ),
    p.IsHomogeneous d →
    ∃ h : ℕ → MvPolynomial (Fin m) ℝ,
      (∀ i, (h i).IsHomogeneous (d - 2 * i) ∧ laplacianPoly (h i) = 0) ∧
      p = ∑ i ∈ Finset.range (d / 2 + 1), alg_r m ^ i * h i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp
  by_cases hd : d < 2
  · refine ⟨fun i => if i = 0 then p else 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte, Nat.mul_zero, Nat.sub_zero]
        exact ⟨hp, alg_lap_lt_two p hp hd⟩
      · simp only [if_neg hi]; exact ⟨isHomogeneous_zero _ _ _, alg_lap_zero⟩
    · have : d / 2 = 0 := by omega
      rw [this]; simp
  · push Not at hd
    obtain ⟨h', hh', hsum⟩ := ih (d - 2) (by omega) (laplacianPoly p) (alg_lap_hom p hp)
    set c : ℕ → ℝ := fun i => ((2 * (i + 1) * (2 * i + m + 2 * (d - 2 - 2 * i)) : ℕ) : ℝ)
    have hc : ∀ i, c i ≠ 0 := by
      intro i; simp only [c]; positivity
    set q := ∑ i ∈ Finset.range ((d - 2) / 2 + 1), (c i)⁻¹ • (alg_r m ^ (i + 1) * h' i)
    have hq : laplacianPoly q = laplacianPoly p := by
      rw [hsum]
      simp only [q, alg_lap_sum, alg_lap_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [alg_lap_r_pow (h' i) (hh' i).1 (hh' i).2 i]
      rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin m) ℝ), smul_eq_C_mul, ← mul_assoc, ← map_mul]
      simp only [c] at hc ⊢
      rw [inv_mul_cancel₀ (hc i), map_one, one_mul]
    have hqhom : q.IsHomogeneous d := by
      refine IsHomogeneous.sum _ _ _ fun i hi => ?_
      have hi' : i ≤ (d - 2) / 2 := by simpa [Nat.lt_succ_iff] using hi
      have := ((alg_r_pow_hom m (i + 1)).mul (hh' i).1)
      have hdeg : 2 * (i + 1) + (d - 2 - 2 * i) = d := by omega
      rw [hdeg] at this
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin m) (c i)⁻¹).mul this
    refine ⟨fun i => if i = 0 then p - q else (c (i - 1))⁻¹ • h' (i - 1), fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Nat.mul_zero, Nat.sub_zero]
        refine ⟨hp.sub hqhom, ?_⟩
        rw [alg_lap_sub, hq, sub_self]
      · simp only [if_neg hi]
        refine ⟨?_, ?_⟩
        · have h1 := (hh' (i - 1)).1
          have hdeg : d - 2 - 2 * (i - 1) = d - 2 * i := by omega
          rw [hdeg] at h1
          rw [smul_eq_C_mul]
          simpa using (isHomogeneous_C (Fin m) (c (i - 1))⁻¹).mul h1
        · rw [alg_lap_smul, (hh' (i - 1)).2, smul_zero]
    · have hd2 : d / 2 = (d - 2) / 2 + 1 := by omega
      rw [hd2, Finset.sum_range_succ']
      simp only [↓reduceIte, pow_zero, one_mul]
      have : ∀ i ∈ Finset.range ((d - 2) / 2 + 1),
          alg_r m ^ (i + 1) * (if i + 1 = 0 then p - q else (c (i + 1 - 1))⁻¹ • h' (i + 1 - 1)) =
            (c i)⁻¹ • (alg_r m ^ (i + 1) * h' i) := by
        intro i _
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, mul_smul_comm]
      rw [Finset.sum_congr rfl this]
      simp only [q]
      ring

lemma alg_eval_r {m : ℕ} (x : Vec m) (hx : ‖x‖ = 1) :
    MvPolynomial.eval (fun i => x i) (alg_r m) = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow] at h
  simp only [alg_r, map_sum, map_mul, eval_X]
  rw [h]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem harmonic_decomp {m : ℕ} (hm : 1 ≤ m) (p : MvPolynomial (Fin m) ℝ) :
    ∃ (D : ℕ) (h : ℕ → MvPolynomial (Fin m) ℝ),
      (∀ j, (h j).IsHomogeneous j ∧ laplacianPoly (h j) = 0) ∧
      ∀ x : Vec m, ‖x‖ = 1 →
        MvPolynomial.eval (fun i => x i) p =
          ∑ j ∈ Finset.range (D + 1), MvPolynomial.eval (fun i => x i) (h j) := by
  classical
  choose hh hprop hsum using fun d =>
    alg_decomp_hom hm d (homogeneousComponent d p) (homogeneousComponent_isHomogeneous d p)
  set D := p.totalDegree
  refine ⟨D, fun j => ∑ d ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (d / 2 + 1),
    if d - 2 * i = j then hh d i else 0, fun j => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d _ => IsHomogeneous.sum _ _ _ fun i _ => ?_
    split_ifs with h
    · rw [← h]; exact (hprop d i).1
    · exact isHomogeneous_zero _ _ _
  · rw [alg_lap_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [alg_lap_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · exact (hprop d i).2
    · exact alg_lap_zero
  · conv_lhs => rw [← sum_homogeneousComponent p]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hsum d]
    simp only [map_sum, map_mul, map_pow, alg_eval_r x hx, one_pow, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [apply_ite (MvPolynomial.eval (fun i => x i)), map_zero]
    rw [Finset.sum_ite_eq]
    have : d - 2 * i ∈ Finset.range (D + 1) := by
      simp only [Finset.mem_range] at hd ⊢; omega
    rw [if_pos this]

end Alg


section OrthSec
open MvPolynomial

theorem orth_hasDerivAt_eval {m : ℕ} (v : ℝ → Fin m → ℝ) (v' : Fin m → ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (v' i) t) (F : MvPolynomial (Fin m) ℝ) :
    HasDerivAt (fun s => eval (v s) F) (∑ i, eval (v t) (pderiv i F) * v' i) t := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have := hp.mul (hv j)
    have hf : (fun s => eval (v s) (p * X j)) = fun s => eval (v s) p * v s j := by
      funext s; simp
    rw [hf]
    refine this.congr_deriv ?_
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [mul_comm, mul_left_comm]
    rw [Finset.mul_sum]
    ring

/-- The rotation by `θ` in the `(a,b)`-coordinate plane, on coordinate vectors. -/
noncomputable def orth_rotv {m : ℕ} (a b : Fin m) (θ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i = a then Real.cos θ * x a - Real.sin θ * x b
    else if i = b then Real.sin θ * x a + Real.cos θ * x b else x i

/-- The rotation as a linear map of `Vec m`. -/
noncomputable def orth_rotL {m : ℕ} (a b : Fin m) (θ : ℝ) : Vec m →ₗ[ℝ] Vec m where
  toFun x := WithLp.toLp 2 (orth_rotv a b θ (WithLp.ofLp x))
  map_add' x y := by
    ext i; simp only [orth_rotv, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [orth_rotv, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

lemma orth_rotL_apply {m : ℕ} (a b : Fin m) (θ : ℝ) (x : Vec m) (i : Fin m) :
    orth_rotL a b θ x i = orth_rotv a b θ (fun j => x j) i := rfl

lemma orth_rotL_norm {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) (x : Vec m) :
    ‖orth_rotL a b θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have key : ∑ i, (‖(orth_rotL a b θ x).ofLp i‖ ^ 2 - ‖x.ofLp i‖ ^ 2) = 0 := by
    rw [Fintype.sum_eq_add a b hab]
    · have h1 := Real.sin_sq_add_cos_sq θ
      simp only [Real.norm_eq_abs, sq_abs]
      change (orth_rotv a b θ (fun j => x j) a) ^ 2 - (x a) ^ 2 +
        ((orth_rotv a b θ (fun j => x j) b) ^ 2 - (x b) ^ 2) = 0
      simp only [orth_rotv, if_neg (Ne.symm hab), if_pos]
      linear_combination (x a ^ 2 + x b ^ 2) * h1
    · intro i hi
      simp only [Real.norm_eq_abs, sq_abs]
      change (orth_rotv a b θ (fun j => x j) i) ^ 2 - (x i) ^ 2 = 0
      simp [orth_rotv, hi.1, hi.2]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at key
  exact key

/-- The rotation as a linear isometry equivalence. -/
noncomputable def orth_rot {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) : Vec m ≃ₗᵢ[ℝ] Vec m :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := orth_rotL a b θ, norm_map' := orth_rotL_norm a b hab θ } rfl

lemma orth_rot_apply {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) (x : Vec m) (i : Fin m) :
    orth_rot a b hab θ x i = orth_rotv a b θ (fun j => x j) i := rfl

lemma orth_continuous_evalVec {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun y : Vec m => eval (fun i => y i) P) :=
  (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)

lemma orth_bound {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    ∃ M : ℝ, ∀ y : Vec m, ‖y‖ = 1 → |eval (fun i => y i) P| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Vec m) 1).exists_bound_of_continuousOn
    (orth_continuous_evalVec P).continuousOn
  exact ⟨M, fun y hy => by
    have := hM y (by simpa [mem_sphere_zero_iff_norm] using hy)
    simpa [Real.norm_eq_abs] using this⟩

lemma orth_coord_le {m : ℕ} (y : Vec m) (hy : ‖y‖ = 1) (i : Fin m) : |y i| ≤ 1 := by
  have := PiLp.norm_apply_le (p := 2) y i
  rw [hy] at this
  simpa [Real.norm_eq_abs] using this

end OrthSec

theorem integral_Lop_eq_zero (a b : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    ∫ x : Sphere n, MvPolynomial.eval (fun i => (x : Vec n) i) (Lop a b F) ∂(sigmaU n) = 0 := by
  classical
  by_cases hab : a = b
  · subst hab; simp [Lop]
  have : IsProbabilityMeasure (sigmaU n) := sigmaU_prob (by have := a.2; omega)
  -- derivative of the rotated coordinates
  set v' : Sphere n → Fin n → ℝ := fun x i =>
    if i = a then -(x : Vec n) b else if i = b then (x : Vec n) a else 0 with hv'
  set dv : ℝ → Sphere n → Fin n → ℝ := fun θ x i =>
    if i = a then -Real.sin θ * (x : Vec n) a - Real.cos θ * (x : Vec n) b
    else if i = b then Real.cos θ * (x : Vec n) a - Real.sin θ * (x : Vec n) b else 0 with hdv
  set G : ℝ → Sphere n → ℝ := fun θ x =>
    MvPolynomial.eval (fun i => orth_rotv a b θ (fun j => (x : Vec n) j) i) F with hG
  set G' : ℝ → Sphere n → ℝ := fun θ x =>
    ∑ i, MvPolynomial.eval (fun i => orth_rotv a b θ (fun j => (x : Vec n) j) i)
      (MvPolynomial.pderiv i F) * dv θ x i with hG'
  have hGeq : ∀ θ (x : Sphere n), G θ x =
      MvPolynomial.eval (fun i => (orth_rot a b hab θ (x : Vec n)) i) F := fun _ _ => rfl
  have hderiv : ∀ x : Sphere n, ∀ θ : ℝ, HasDerivAt (fun θ => G θ x) (G' θ x) θ := by
    intro x θ
    apply orth_hasDerivAt_eval
    intro i
    simp only [orth_rotv, hdv]
    split_ifs
    · have h1 := ((Real.hasDerivAt_cos θ).mul_const ((x : Vec n) a)).sub
        ((Real.hasDerivAt_sin θ).mul_const ((x : Vec n) b))
      exact h1.congr_deriv (by ring)
    · have h1 := ((Real.hasDerivAt_sin θ).mul_const ((x : Vec n) a)).add
        ((Real.hasDerivAt_cos θ).mul_const ((x : Vec n) b))
      exact h1.congr_deriv (by ring)
    · exact hasDerivAt_const θ _
  -- measurability
  have hGc : ∀ θ, Continuous (G θ) := by
    intro θ
    have : G θ = fun x : Sphere n =>
        MvPolynomial.eval (fun i => (orth_rot a b hab θ (x : Vec n)) i) F := by
      funext x; rfl
    rw [this]
    exact (orth_continuous_evalVec F).comp ((orth_rot a b hab θ).continuous.comp
      continuous_subtype_val)
  have hdvc : ∀ θ i, Continuous (fun x : Sphere n => dv θ x i) := by
    intro θ i
    simp only [hdv]
    split_ifs <;> fun_prop
  have hG'c : ∀ θ, Continuous (G' θ) := by
    intro θ
    simp only [hG']
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ (hdvc θ i)
    have : (fun x : Sphere n => MvPolynomial.eval
        (fun i => orth_rotv a b θ (fun j => (x : Vec n) j) i) (MvPolynomial.pderiv i F)) =
        fun x : Sphere n => MvPolynomial.eval (fun i => (orth_rot a b hab θ (x : Vec n)) i)
          (MvPolynomial.pderiv i F) := by funext x; rfl
    rw [this]
    exact (orth_continuous_evalVec _).comp ((orth_rot a b hab θ).continuous.comp
      continuous_subtype_val)
  -- bounds
  choose M hM using fun i : Fin n => orth_bound (MvPolynomial.pderiv i F)
  obtain ⟨M0, hM0⟩ := orth_bound F
  have hbound : ∀ θ (x : Sphere n), ‖G' θ x‖ ≤ ∑ i, M i * 2 := by
    intro θ x
    have hx : ‖(x : Vec n)‖ = 1 := by simpa using x.2
    have hrx : ‖orth_rot a b hab θ (x : Vec n)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hx
    simp only [hG', Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 := hM i _ hrx
    have h2 : |dv θ x i| ≤ 2 := by
      have ha := orth_coord_le _ hx a
      have hb := orth_coord_le _ hx b
      have hs := Real.abs_sin_le_one θ
      have hc := Real.abs_cos_le_one θ
      simp only [hdv]
      split_ifs
      · calc |-Real.sin θ * (x : Vec n) a - Real.cos θ * (x : Vec n) b|
            ≤ |Real.sin θ| * |(x : Vec n) a| + |Real.cos θ| * |(x : Vec n) b| := by
              rw [abs_le]; constructor <;>
              nlinarith [abs_mul_abs_self (Real.sin θ), le_abs_self (Real.sin θ * (x : Vec n) a),
                neg_abs_le (Real.sin θ * (x : Vec n) a), le_abs_self (Real.cos θ * (x : Vec n) b),
                neg_abs_le (Real.cos θ * (x : Vec n) b), abs_mul (Real.sin θ) ((x : Vec n) a),
                abs_mul (Real.cos θ) ((x : Vec n) b)]
          _ ≤ 1 * 1 + 1 * 1 := by gcongr
          _ = 2 := by norm_num
      · calc |Real.cos θ * (x : Vec n) a - Real.sin θ * (x : Vec n) b|
            ≤ |Real.cos θ| * |(x : Vec n) a| + |Real.sin θ| * |(x : Vec n) b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ 1 * 1 + 1 * 1 := by gcongr
          _ = 2 := by norm_num
      · simp
    have hMi : 0 ≤ M i := (abs_nonneg _).trans h1
    calc _ ≤ M i * 2 := by
          refine mul_le_mul h1 h2 (abs_nonneg _) hMi
      _ = _ := rfl
  have hint0 : Integrable (G 0) (sigmaU n) := by
    refine Integrable.of_bound (hGc 0).aestronglyMeasurable M0
      (Filter.Eventually.of_forall fun x => ?_)
    have hx : ‖(x : Vec n)‖ = 1 := by simpa using x.2
    have hrx : ‖orth_rot a b hab 0 (x : Vec n)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hx
    rw [Real.norm_eq_abs, hGeq]; exact hM0 _ hrx
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sigmaU n)
    (F := G) (F' := G') (x₀ := (0 : ℝ)) (bound := fun _ => ∑ i, M i * 2)
    Filter.univ_mem (Filter.Eventually.of_forall fun θ => (hGc θ).aestronglyMeasurable)
    hint0 (hG'c 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x θ _ => hbound θ x) (integrable_const _)
    (Filter.Eventually.of_forall fun x θ _ => hderiv x θ)
  -- the integral is constant in θ
  have hconst : (fun θ => ∫ x, G θ x ∂(sigmaU n)) = fun _ =>
      ∫ x : Sphere n, MvPolynomial.eval (fun i => (x : Vec n) i) F ∂(sigmaU n) := by
    funext θ
    have := sigmaU_invariant (orth_rot a b hab θ) (fun y => MvPolynomial.eval (fun i => y i) F)
      (orth_continuous_evalVec F).measurable
    exact this
  rw [hconst] at hmain
  have h0 := hmain.2.unique (hasDerivAt_const (0 : ℝ) _)
  rw [← h0]
  congr 1
  funext x
  have hr0 : (fun i => orth_rotv a b 0 (fun j => (x : Vec n) j) i) = fun i => (x : Vec n) i := by
    funext i
    simp only [orth_rotv, Real.cos_zero, Real.sin_zero]
    split_ifs with h1 h2
    · rw [h1]; ring
    · rw [h2]; ring
    · rfl
  simp only [hG', hr0]
  rw [Fintype.sum_eq_add a b hab]
  · simp only [hdv, Lop, map_sub, map_mul, MvPolynomial.eval_X, if_neg (Ne.symm hab),
      Real.sin_zero, Real.cos_zero, if_pos]
    ring
  · intro i hi
    simp [hdv, hi.1, hi.2]

/-! ## Mixture identity -/

section Mix
open Complex

lemma mix_charFun_map_symm (μ : Measure (Vec n)) (U : Vec n ≃ₗᵢ[ℝ] Vec n) (s : Vec n) :
    charFun (μ.map U.symm) s = charFun μ (U s) := by
  rw [charFun_apply, charFun_apply, integral_map U.symm.continuous.measurable.aemeasurable
    (by fun_prop)]
  congr 1; funext x
  rw [← U.inner_map_map, U.apply_symm_apply]

lemma mix_charFun_inv (μ : Measure (Vec n)) (hμ : ∀ U : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map U = μ)
    (s t : Vec n) (h : ‖s‖ = ‖t‖) : charFun μ s = charFun μ t := by
  set U : Vec n ≃ₗᵢ[ℝ] Vec n := Submodule.reflection (ℝ ∙ (s - t))ᗮ
  have hU : U s = t := Submodule.reflection_sub h
  rw [← hU, ← mix_charFun_map_symm, hμ]

lemma mix_charFun_eq_double (μ μ' : Measure (Vec n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hμ : ∀ U : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map U = μ)
    (hs' : ∀ᵐ x ∂μ', ‖x‖ = 1) (t : Vec n) :
    charFun μ t = ∫ y, ∫ x, cexp (((inner ℝ x (‖t‖ • y) : ℝ) : ℂ) * I) ∂μ ∂μ' := by
  have h1 : charFun μ t = ∫ _y, charFun μ t ∂μ' := by simp
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hs'] with y hy
  rw [← charFun_apply]
  exact mix_charFun_inv μ hμ t _ (by rw [norm_smul, hy, norm_norm, mul_one])

lemma mix_unique (μ μ' : Measure (Vec n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : ∀ U : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map U = μ) (hμ' : ∀ U : Vec n ≃ₗᵢ[ℝ] Vec n, μ'.map U = μ')
    (hs : ∀ᵐ x ∂μ, ‖x‖ = 1) (hs' : ∀ᵐ x ∂μ', ‖x‖ = 1) : μ = μ' := by
  apply Measure.ext_of_charFun
  funext t
  rw [mix_charFun_eq_double μ μ' hμ hs' t, mix_charFun_eq_double μ' μ hμ' hs t]
  have hint : Integrable (Function.uncurry fun (y : Vec n) (x : Vec n) =>
      cexp (((inner ℝ x (‖t‖ • y) : ℝ) : ℂ) * I)) (μ'.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Function.uncurry_apply_pair, Complex.norm_exp_ofReal_mul_I]
  rw [integral_integral_swap hint]
  congr 1; funext x; congr 1; funext y
  rw [inner_smul_right, inner_smul_right, real_inner_comm]

/-- Image of a subspace under an isometry. -/
noncomputable def mixMapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) (H : Submodule ℝ (Vec n)) :
    Submodule ℝ (Vec n) :=
  H.map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n)

lemma mix_starProj_mapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) (H : Submodule ℝ (Vec n)) :
    (mixMapU U H).starProjection =
      (U.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n).comp
        (H.starProjection.comp (U.symm.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n)) := by
  ext1 x
  rw [mixMapU, Submodule.starProjection_map_apply]
  rfl

lemma mix_measurable_mapU (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable (mixMapU U) := by
  have hsp : Measurable (fun H => (mixMapU U H).starProjection) := by
    simp_rw [mix_starProj_mapU]
    have hc : Continuous (fun P : Vec n →L[ℝ] Vec n =>
        (U.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n).comp
          (P.comp (U.symm.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n))) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    exact hc.measurable.comp measurable_starProj
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (mixMapU U) (MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) =>
    H.starProjection) (borel _)) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hsp

lemma mix_gauss_map (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (gaussVec n).map U = gaussVec n := by
  unfold gaussVec; exact stdGaussian_map U

lemma mix_grass_inv (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (grassLaw n).map (mixMapU U) = grassLaw n := by
  set π := Measure.pi fun _ : Fin (n / 2) => gaussVec n
  have hπ : π.map (fun G i => U (G i)) = π := by
    have := Measure.pi_map_pi (μ := fun _ : Fin (n / 2) => gaussVec n) (f := fun _ => (U : Vec n → Vec n))
      (hμ := fun _ => by rw [mix_gauss_map]; infer_instance)
      (fun _ => U.continuous.measurable.aemeasurable)
    rw [this]; simp_rw [mix_gauss_map]; rfl
  have hUG : Measurable (fun (G : Fin (n / 2) → Vec n) i => U (G i)) :=
    measurable_pi_lambda _ fun i => U.continuous.measurable.comp (measurable_pi_apply i)
  have hsp := aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)
  unfold grassLaw
  change (π.map spanMap).map (mixMapU U) = π.map spanMap
  rw [AEMeasurable.map_map_of_aemeasurable (mix_measurable_mapU U).aemeasurable hsp]
  have hcomp : mixMapU U ∘ spanMap = spanMap ∘ (fun (G : Fin (n / 2) → Vec n) i => U (G i)) := by
    funext G
    simp only [Function.comp_apply, mixMapU, spanMap, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by rw [hπ]; exact hsp) hUG.aemeasurable, hπ]

section Law
variable (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))

/-- `(H, g) ↦ P_{V H} g / |P_{V H} g|`. -/
noncomputable def mixPsi (p : Submodule ℝ (Vec n) × Vec n) : Vec n :=
  phi (V p.1).starProjection p.2

/-- The mixture law. -/
noncomputable def mixLaw : Measure (Vec n) :=
  ((grassLaw n).prod (gaussVec n)).map (mixPsi V)

variable {V}

lemma mix_measurable_Psi (hVm : Measurable (fun H => (V H).starProjection)) :
    Measurable (mixPsi V) := by
  have h2 : Measurable (fun p : Submodule ℝ (Vec n) × Vec n => ((V p.1).starProjection, p.2)) :=
    (hVm.comp measurable_fst).prodMk measurable_snd
  have h3 := (measurable_phi (n := n)).comp h2
  exact h3

lemma mix_Psi_equiv (hVeq : ∀ U H, V (mixMapU U H) = mixMapU U (V H))
    (U : Vec n ≃ₗᵢ[ℝ] Vec n) (p : Submodule ℝ (Vec n) × Vec n) :
    mixPsi V (Prod.map (mixMapU U) U p) = U (mixPsi V p) := by
  obtain ⟨H, g⟩ := p
  show phi (V (mixMapU U H)).starProjection (U g) = U (phi (V H).starProjection g)
  rw [hVeq]
  simp only [phi, mixMapU]
  rw [Submodule.starProjection_map_apply, U.symm_apply_apply,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_smul]

lemma mix_law_inv (hVm : Measurable (fun H => (V H).starProjection))
    (hVeq : ∀ U H, V (mixMapU U H) = mixMapU U (V H)) (U : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (mixLaw V).map U = mixLaw V := by
  unfold mixLaw
  have hΨ := mix_measurable_Psi hVm
  rw [Measure.map_map U.continuous.measurable hΨ]
  have : (U ∘ mixPsi V) = mixPsi V ∘ Prod.map (mixMapU U) U := by
    funext p; exact (mix_Psi_equiv hVeq U p).symm
  rw [this, ← Measure.map_map hΨ ((mix_measurable_mapU U).prodMap U.continuous.measurable),
    ← Measure.map_prod_map _ _ (mix_measurable_mapU U) U.continuous.measurable,
    mix_grass_inv, mix_gauss_map]

lemma mix_law_prob (hVm : Measurable (fun H => (V H).starProjection)) :
    IsProbabilityMeasure (mixLaw V) := by
  unfold mixLaw
  exact Measure.isProbabilityMeasure_map (mix_measurable_Psi hVm).aemeasurable

lemma mix_sp_ne_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊥) : W.starProjection ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
  intro h
  have := (Submodule.starProjection_eq_self_iff (K := W)).mpr hw
  rw [h] at this
  exact hw0 (by simpa using this.symm)

lemma mix_ae_ne_bot (hVm : Measurable (fun H => (V H).starProjection))
    (hVne : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → V H ≠ ⊥) :
    ∀ᵐ H ∂(grassLaw n), V H ≠ ⊥ := by
  have hS : MeasurableSet {H : Submodule ℝ (Vec n) | (V H).starProjection ≠ 0} :=
    hVm (measurableSet_singleton 0).compl
  have h1 : ∀ᵐ H ∂(grassLaw n), (V H).starProjection ≠ 0 := by
    unfold grassLaw
    change ∀ᵐ H ∂((Measure.pi fun _ : Fin (n / 2) => gaussVec n).map spanMap), _
    rw [ae_map_iff (aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)) hS]
    filter_upwards [ae_linearIndependent (n := n) (n / 2) (Nat.div_le_self _ _)] with G hG
    apply mix_sp_ne_zero
    apply hVne
    unfold spanMap
    rw [finrank_span_eq_card hG, Fintype.card_fin]
  filter_upwards [h1] with H hH
  intro h; rw [h, Submodule.starProjection_bot] at hH; exact hH rfl

lemma mix_law_sphere (hVm : Measurable (fun H => (V H).starProjection))
    (hVne : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → V H ≠ ⊥) :
    ∀ᵐ y ∂(mixLaw V), ‖y‖ = 1 := by
  have hΨ := mix_measurable_Psi hVm
  unfold mixLaw
  have hmS : MeasurableSet {y : Vec n | ‖y‖ = 1} :=
    measurableSet_eq_fun measurable_norm measurable_const
  rw [ae_map_iff hΨ.aemeasurable hmS]
  rw [Measure.ae_prod_iff_ae_ae (p := fun x => ‖mixPsi V x‖ = 1) (hΨ hmS)]
  filter_upwards [mix_ae_ne_bot hVm hVne] with H hH
  have hnull : gaussVec n ((V H)ᗮ : Set (Vec n)) = 0 :=
    gaussVec_submodule_eq_zero _ (by rwa [Ne, Submodule.orthogonal_eq_top_iff])
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro g hg
  by_contra hgV
  apply hg
  have := phi_mem_sphere (V H) g hgV
  simpa [mixPsi, mem_sphere_zero_iff_norm] using this

lemma mix_integral (hVm : Measurable (fun H => (V H).starProjection)) (x0 : Sphere n)
    (F : Sphere n → ℝ) (hF : Measurable F) (C : ℝ) (hb : ∀ x, |F x| ≤ C) :
    ∫ H, ∫ x, F x ∂(sphereLaw n (V H)) ∂(grassLaw n) =
      ∫ y, (Sphere n : Set (Vec n)).indicator (fun y => F (retr x0 y)) y ∂(mixLaw V) := by
  have hΨ := mix_measurable_Psi hVm
  set Ft := (Sphere n : Set (Vec n)).indicator (fun y => F (retr x0 y)) with hFt
  have hFtm : Measurable Ft := (hF.comp (measurable_retr x0)).indicator measurableSet_sphere
  have hFtb : ∀ y, ‖Ft y‖ ≤ C := by
    intro y
    rw [Real.norm_eq_abs, hFt]
    by_cases h : y ∈ (Sphere n : Set (Vec n))
    · rw [Set.indicator_of_mem h]; exact hb _
    · rw [Set.indicator_of_notMem h, abs_zero]; exact le_trans (abs_nonneg _) (hb x0)
  unfold mixLaw
  rw [integral_map hΨ.aemeasurable hFtm.aestronglyMeasurable]
  have hint : Integrable (fun p => Ft (mixPsi V p)) ((grassLaw n).prod (gaussVec n)) :=
    Integrable.of_bound (hFtm.comp hΨ).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hFtb _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  exact integral_sphereLaw x0 (V H) F hF

end Law

lemma mix_top_ne_bot (hn : 1 ≤ n) : (⊤ : Submodule ℝ (Vec n)) ≠ ⊥ := by
  intro h
  have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (Vec n)) = 0 := by rw [h, finrank_bot]
  rw [finrank_top, finrank_vec] at h1
  omega

lemma mix_hVeq_top (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (⊤ : Submodule ℝ (Vec n)) = mixMapU U ⊤ := by
  rw [mixMapU, Submodule.map_top, LinearEquiv.range]

lemma mix_hVne_id (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    H ≠ ⊥ := by
  intro h; rw [h, finrank_bot] at hH; omega

lemma mix_hVne_perp (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    Hᗮ ≠ ⊥ := by
  rw [Ne, Submodule.orthogonal_eq_bot_iff]
  intro h; rw [h, finrank_top, finrank_vec] at hH; omega

lemma mix_law_eq_top (hn4 : 4 ≤ n) (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hVm : Measurable (fun H => (V H).starProjection))
    (hVeq : ∀ U H, V (mixMapU U H) = mixMapU U (V H))
    (hVne : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → V H ≠ ⊥) :
    mixLaw V = mixLaw (fun _ => (⊤ : Submodule ℝ (Vec n))) := by
  have hm0 : Measurable (fun _ : Submodule ℝ (Vec n) => (⊤ : Submodule ℝ (Vec n)).starProjection) :=
    measurable_const
  haveI := mix_law_prob hVm
  haveI := mix_law_prob hm0
  exact mix_unique _ _ (mix_law_inv hVm hVeq) (mix_law_inv hm0 (fun U _ => mix_hVeq_top U))
    (mix_law_sphere hVm hVne) (mix_law_sphere hm0 (fun _ _ => mix_top_ne_bot (by omega)))

lemma mix_main (hn4 : 4 ≤ n) (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n))
    (hVm : Measurable (fun H => (V H).starProjection))
    (hVeq : ∀ U H, V (mixMapU U H) = mixMapU U (V H))
    (hVne : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → V H ≠ ⊥)
    (F : Sphere n → ℝ) (hF : Measurable F) (C : ℝ) (hb : ∀ x, |F x| ≤ C) :
    ∫ H, ∫ x, F x ∂(sphereLaw n (V H)) ∂(grassLaw n) = ∫ x, F x ∂(sigmaU n) := by
  have hpos : 0 < n := by omega
  let x0 : Sphere n := ⟨EuclideanSpace.single (⟨0, hpos⟩ : Fin n) (1 : ℝ), by
    simp⟩
  have hm0 : Measurable (fun _ : Submodule ℝ (Vec n) => (⊤ : Submodule ℝ (Vec n)).starProjection) :=
    measurable_const
  rw [mix_integral hVm x0 F hF C hb, mix_law_eq_top hn4 V hVm hVeq hVne,
    ← mix_integral (V := fun _ => (⊤ : Submodule ℝ (Vec n))) hm0 x0 F hF C hb]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

theorem mixture (hn : Even n) (hn4 : 4 ≤ n) (F : Sphere n → ℝ) (hF : Measurable F) (C : ℝ)
    (hb : ∀ x, |F x| ≤ C) :
    ∫ H, ∫ x, F x ∂(sphereLaw n H) ∂(grassLaw n) = ∫ x, F x ∂(sigmaU n) :=
  mix_main hn4 (fun H => H) measurable_starProj (fun _ _ => rfl) (mix_hVne_id hn4) F hF C hb

theorem mixture_perp (hn : Even n) (hn4 : 4 ≤ n) (F : Sphere n → ℝ) (hF : Measurable F) (C : ℝ)
    (hb : ∀ x, |F x| ≤ C) :
    ∫ H, ∫ x, F x ∂(sphereLaw n Hᗮ) ∂(grassLaw n) = ∫ x, F x ∂(sigmaU n) :=
  mix_main hn4 (fun H => Hᗮ) measurable_starProj_perp
    (fun U H => (Submodule.map_orthogonal_equiv H U).symm) (mix_hVne_perp hn4) F hF C hb

end Mix

/-! ## Density of polynomials -/

lemma dens_clamp (C u v : ℝ) (hu : |u| ≤ C) : |u - max (-C) (min C v)| ≤ |u - v| := by
  rw [abs_le] at hu
  rcases le_total v C with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-C) v with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

lemma dens_continuous_eval (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Sphere n => MvPolynomial.eval (fun i => (x : Vec n) i) p) := by
  have h1 : Continuous (fun x : Sphere n => fun i : Fin n => (x : Vec n) i) := by
    refine continuous_pi fun i => ?_
    exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact (MvPolynomial.continuous_eval p).comp h1

/-- coordinate functions on the sphere -/
noncomputable def dens_coord (i : Fin n) : C(Sphere n, ℝ) :=
  ⟨fun x => (x : Vec n) i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩

lemma dens_aeval_apply (p : MvPolynomial (Fin n) ℝ) (x : Sphere n) :
    (MvPolynomial.aeval dens_coord p) x = MvPolynomial.eval (fun i => (x : Vec n) i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X]
    simp only [map_mul, MvPolynomial.eval_X]
    rfl

lemma dens_sep : (MvPolynomial.aeval (R := ℝ) (dens_coord (n := n))).range.SeparatesPoints := by
  intro x y hxy
  have : (x : Vec n) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, (x : Vec n) i ≠ (y : Vec n) i := by
    by_contra h
    push Not at h
    exact this (by ext i; exact h i)
  refine ⟨_, ⟨MvPolynomial.aeval dens_coord (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
  simp only [MvPolynomial.aeval_X]
  exact hi

lemma dens_uniform (f : Sphere n → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : Sphere n,
      |MvPolynomial.eval (fun i => (x : Vec n) i) p - f x| < δ := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    _ dens_sep f hf δ hδ
  obtain ⟨p, hp⟩ := g.2
  refine ⟨p, fun x => ?_⟩
  have := hg x
  rw [← hp] at this
  simpa [dens_aeval_apply, Real.norm_eq_abs] using this

theorem poly_approx (hn : 1 ≤ n) (F : Sphere n → ℝ) (hF : Measurable F) (C : ℝ)
    (hb : ∀ x, |F x| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      ∫ x : Sphere n, |F x - MvPolynomial.eval (fun i => (x : Vec n) i) p| ∂(sigmaU n) ≤ ε ∧
      ∫ x : Sphere n, (MvPolynomial.eval (fun i => (x : Vec n) i) p) ^ 2 ∂(sigmaU n) ≤
        ∫ x : Sphere n, F x ^ 2 ∂(sigmaU n) + ε := by
  have := sigmaU_prob (n := n) hn
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  set δ : ℝ := min 1 (ε / (2 * (2 * C' + 1))) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (2 * C' + 1)) := min_le_right _ _
  have hFint : Integrable F (sigmaU n) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  obtain ⟨b, hbint, -⟩ := hFint.exists_boundedContinuous_integral_sub_le hδpos
  set b' : Sphere n → ℝ := fun x => max (-C) (min C (b x)) with hb'
  have hb'c : Continuous b' := continuous_const.max (continuous_const.min b.continuous)
  obtain ⟨p, hp⟩ := dens_uniform b' hb'c δ hδpos
  set P : Sphere n → ℝ := fun x => MvPolynomial.eval (fun i => (x : Vec n) i) p with hPdef
  have hPc : Continuous P := dens_continuous_eval p
  have hC0 : 0 ≤ C := by
    have hx0 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ∈ (Sphere n : Set (Vec n)) := by
      simp
    exact le_trans (abs_nonneg _) (hb ⟨_, hx0⟩)
  have hb'le : ∀ x, |b' x| ≤ C := fun x => by
    simp only [hb', abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hPle : ∀ x, |P x| ≤ C + δ := fun x => by
    have h1 := hp x
    have h2 := hb'le x
    have : |P x| ≤ |P x - b' x| + |b' x| := by
      calc |P x| = |(P x - b' x) + b' x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have hpt : ∀ x, |F x - P x| ≤ ‖F x - b x‖ + δ := fun x => by
    have h1 := dens_clamp C (F x) (b x) (hb x)
    have h2 := hp x
    rw [Real.norm_eq_abs]
    calc |F x - P x| = |(F x - b' x) + (b' x - P x)| := by ring_nf
      _ ≤ |F x - b' x| + |b' x - P x| := abs_add_le _ _
      _ ≤ |F x - b x| + δ := by
        rw [abs_sub_comm (b' x)] ; exact add_le_add h1 h2.le
  have hFb : Integrable (fun x => ‖F x - b x‖) (sigmaU n) :=
    (hFint.sub (b.integrable (sigmaU n))).norm
  have hdom : Integrable (fun x => ‖F x - b x‖ + δ) (sigmaU n) := hFb.add (integrable_const δ)
  have hFPm : Measurable (fun x => |F x - P x|) := (hF.sub hPc.measurable).abs
  have hFPint : Integrable (fun x => |F x - P x|) (sigmaU n) :=
    hdom.mono' hFPm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt x)
  have hL1 : ∫ x, |F x - P x| ∂(sigmaU n) ≤ 2 * δ := by
    calc ∫ x, |F x - P x| ∂(sigmaU n) ≤ ∫ x, (‖F x - b x‖ + δ) ∂(sigmaU n) :=
          integral_mono hFPint hdom hpt
      _ = ∫ x, ‖F x - b x‖ ∂(sigmaU n) + δ := by
          rw [integral_add hFb (integrable_const δ)]; simp
      _ ≤ 2 * δ := by linarith
  have hkey : 2 * δ * (2 * C' + 1) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hδ2 (by positivity : (0 : ℝ) ≤ 2 * (2 * C' + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at h
    linarith
  have h2δ : 2 * δ ≤ ε := by
    have : 2 * δ * 1 ≤ 2 * δ * (2 * C' + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine ⟨p, le_trans hL1 h2δ, ?_⟩
  have hF2 : Integrable (fun x => F x ^ 2) (sigmaU n) :=
    Integrable.of_bound (hF.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have hpw : ∀ x, P x ^ 2 ≤ F x ^ 2 + (2 * C' + 1) * |F x - P x| := fun x => by
    have h1 : P x ^ 2 - F x ^ 2 = (P x - F x) * (P x + F x) := by ring
    have h2 : |P x + F x| ≤ 2 * C' + 1 := by
      have := abs_add_le (P x) (F x)
      have := hPle x
      have := hb x
      have : C ≤ C' := by rw [hC']; linarith [le_abs_self C]
      linarith
    have h3 : (P x - F x) * (P x + F x) ≤ |F x - P x| * (2 * C' + 1) := by
      calc (P x - F x) * (P x + F x) ≤ |(P x - F x) * (P x + F x)| := le_abs_self _
        _ = |F x - P x| * |P x + F x| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |F x - P x| * (2 * C' + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith
  calc ∫ x, P x ^ 2 ∂(sigmaU n) ≤ ∫ x, (F x ^ 2 + (2 * C' + 1) * |F x - P x|) ∂(sigmaU n) := by
        refine integral_mono ?_ (hF2.add (hFPint.const_mul _)) hpw
        exact Integrable.of_bound (hPc.measurable.pow_const 2).aestronglyMeasurable ((C + δ) ^ 2)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hPle x) 2)
    _ = ∫ x, F x ^ 2 ∂(sigmaU n) + (2 * C' + 1) * ∫ x, |F x - P x| ∂(sigmaU n) := by
        rw [integral_add hF2 (hFPint.const_mul _), integral_const_mul]
    _ ≤ ∫ x, F x ^ 2 ∂(sigmaU n) + ε := by
        have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 2 * C' + 1)
        linarith

/-! ## Assembly -/

instance sigmaU_finite : IsFiniteMeasure (sigmaU n) := sphereLaw_finite ⊤

/-- evaluation of a polynomial on the sphere -/
noncomputable def ev (F : MvPolynomial (Fin n) ℝ) (x : Sphere n) : ℝ :=
  MvPolynomial.eval (fun i => (x : Vec n) i) F

lemma continuous_ev (F : MvPolynomial (Fin n) ℝ) : Continuous (ev F) := by
  unfold ev
  exact (MvPolynomial.continuous_eval F).comp (continuous_pi fun i =>
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))

lemma integrable_ev (F : MvPolynomial (Fin n) ℝ) : Integrable (ev F) (sigmaU n) := by
  exact (continuous_ev F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_ev_mul (F G : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x => ev F x * ev G x) (sigmaU n) := by
  exact ((continuous_ev F).mul (continuous_ev G)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma ev_mul (F G : MvPolynomial (Fin n) ℝ) (x : Sphere n) : ev (F * G) x = ev F x * ev G x := by
  simp [ev]

lemma ev_sub (F G : MvPolynomial (Fin n) ℝ) (x : Sphere n) : ev (F - G) x = ev F x - ev G x := by
  simp [ev]

lemma Lop_swap (a b : Fin n) (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, ev (Lop a b F) x * ev G x ∂(sigmaU n) = - ∫ x, ev F x * ev (Lop a b G) x ∂(sigmaU n) := by
  have h0 := integral_Lop_eq_zero a b (F * G)
  have : (fun x : Sphere n => MvPolynomial.eval (fun i => (x : Vec n) i) (Lop a b (F * G))) =
      fun x => ev (Lop a b F) x * ev G x + ev F x * ev (Lop a b G) x := by
    funext x; rw [Lop_mul]; simp [ev]
  rw [this, integral_add (integrable_ev_mul _ _) (integrable_ev_mul _ _)] at h0
  linarith

lemma Lop_swap2 (a b : Fin n) (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, ev (Lop a b (Lop a b F)) x * ev G x ∂(sigmaU n) =
      ∫ x, ev F x * ev (Lop a b (Lop a b G)) x ∂(sigmaU n) := by
  rw [Lop_swap, Lop_swap]; ring

lemma cas_swap (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, ev (∑ a, ∑ b, Lop a b (Lop a b F)) x * ev G x ∂(sigmaU n) =
      ∫ x, ev F x * ev (∑ a, ∑ b, Lop a b (Lop a b G)) x ∂(sigmaU n) := by
  have e1 : ∀ (P : MvPolynomial (Fin n) ℝ) x, ev (∑ a, ∑ b, Lop a b (Lop a b P)) x =
      ∑ a, ∑ b, ev (Lop a b (Lop a b P)) x := by
    intro P x; simp [ev, map_sum]
  simp_rw [e1, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => integrable_ev_mul _ _))]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => integrable_ev_mul _ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => integrable_ev_mul _ _)]
  rw [integral_finsetSum _ (fun b _ => integrable_ev_mul _ _)]
  exact Finset.sum_congr rfl fun b _ => Lop_swap2 a b F G

lemma orth_poly (hn : 2 ≤ n) {j j' : ℕ} (p q : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous j)
    (hp' : laplacianPoly p = 0) (hq : q.IsHomogeneous j') (hq' : laplacianPoly q = 0)
    (hjj : j ≠ j') : ∫ x, ev p x * ev q x ∂(sigmaU n) = 0 := by
  have h := cas_swap p q
  rw [casimir_harmonic p hp hp', casimir_harmonic q hq hq'] at h
  simp only [ev_mul] at h
  have hc : ∀ (c : ℝ) (x : Sphere n), ev (MvPolynomial.C c) x = c := by intro c x; simp [ev]
  simp only [hc] at h
  rw [show (fun x => -2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2)) * ev p x * ev q x) =
      fun x => (-2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2))) * (ev p x * ev q x) by funext x; ring,
    show (fun x => ev p x * (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2)) * ev q x)) =
      fun x => (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2))) * (ev p x * ev q x) by funext x; ring,
    integral_const_mul, integral_const_mul] at h
  have hne : (-2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2))) ≠ (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2))) := by
    intro he
    have : ((j:ℝ) - j') * ((j:ℝ) + j' + n - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hjj (by exact_mod_cast (sub_eq_zero.mp h1))
    · have : (1:ℝ) ≤ j + j' := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; have : 1 ≤ j' := Nat.pos_of_ne_zero (Ne.symm hjj); simp; exact_mod_cast this
        · have : (1:ℝ) ≤ j := by exact_mod_cast h0
          have : (0:ℝ) ≤ j' := by positivity
          linarith
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have := sub_eq_zero.mpr h
  rw [← sub_mul] at this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

lemma orth_harm (hn : 2 ≤ n) {j j' : ℕ} (h h' : Vec n → ℝ) (hh : IsSphericalHarmonic n j h)
    (hh' : IsSphericalHarmonic n j' h') (hjj : j ≠ j') :
    ∫ x : Sphere n, h x * h' x ∂(sigmaU n) = 0 := by
  obtain ⟨p, hp, hp', hpe⟩ := hh
  obtain ⟨q, hq, hq', hqe⟩ := hh'
  rw [← orth_poly hn p q hp hp' hq hq' hjj]
  congr 1; funext x
  have hx : ‖(x : Vec n)‖ = 1 := by simp
  rw [hpe _ hx, hqe _ hx]; rfl

lemma ae_grass (Q : Submodule ℝ (Vec n) → Prop) (hQ : MeasurableSet {H | Q H})
    (h : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 → Q H) :
    ∀ᵐ H ∂(grassLaw n), Q H := by
  unfold grassLaw
  rw [ae_map_iff (f := fun g : Fin (n / 2) → Vec n => Submodule.span ℝ (Set.range g))
    (aemeasurable_spanMap (n := n) (n / 2) (Nat.div_le_self _ _)) hQ]
  filter_upwards [ae_linearIndependent (n := n) (n / 2) (Nat.div_le_self _ _)] with G hG
  apply h
  rw [finrank_span_eq_card hG]; simp

lemma integrable_of_bdd {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (c : ℝ) (hc : ∀ x, |f x| ≤ c) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hc x)

lemma measurable_reflForm :
    Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) := by
  have h : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have h2 : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => (2:ℝ) • p.1 p.2 - p.2) :=
    (h.const_smul (2:ℝ)).sub continuous_snd
  have hc : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n =>
      inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) :=
    continuous_inner.comp (continuous_snd.prodMk h2)
  have hm : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) =>
      (q.2.starProjection, (q.1 : Vec n))) :=
    (measurable_starProj.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
  have heq : (fun q : Sphere n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun q : Sphere n × Submodule ℝ (Vec n) => (q.2.starProjection, (q.1 : Vec n))) := by
    funext q; rfl
  rw [heq]
  exact hc.measurable.comp hm

lemma continuous_gegenbauer (k : ℕ) (lam : ℝ) : Continuous (gegenbauer k lam) := by
  unfold gegenbauer; fun_prop

lemma measurable_Kk (k : ℕ) :
    Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => Kk n k q.1 q.2) := by
  unfold Kk
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact measurable_const
  · simp only [hk, if_false]
    exact measurable_const.mul ((continuous_gegenbauer k _).measurable.comp measurable_reflForm)

lemma abs_reflForm_le (x : Sphere n) (H : Submodule ℝ (Vec n)) : |reflForm n H x| ≤ 3 := by
  unfold reflForm
  have hx : ‖(x : Vec n)‖ = 1 := by simp
  have h1 := abs_real_inner_le_norm (x : Vec n) ((2:ℝ) • H.starProjection x - x)
  have h2 : ‖(2:ℝ) • H.starProjection (x : Vec n) - x‖ ≤ 3 := by
    calc _ ≤ ‖(2:ℝ) • H.starProjection (x : Vec n)‖ + ‖(x : Vec n)‖ := norm_sub_le _ _
      _ = 2 * ‖H.starProjection (x : Vec n)‖ + 1 := by rw [norm_smul, hx]; norm_num
      _ ≤ 2 * 1 + 1 := by
          have := H.norm_starProjection_apply_le (x : Vec n); rw [hx] at this; linarith
      _ = 3 := by norm_num
  rw [hx, one_mul] at h1
  linarith

lemma Kk_bound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x : Sphere n) (H : Submodule ℝ (Vec n)), |Kk n k x H| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    ((continuous_const.mul (continuous_gegenbauer k (lamN n))).continuousOn
      (f := fun t => (lamN n + k) / lamN n * gegenbauer k (lamN n) t))
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun x H => ?_⟩
  unfold Kk
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, if_false]
    have ht : reflForm n H x ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp (abs_reflForm_le x H)
    have := hC _ ht
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)

/-- the sphere-type subspace transform -/
noncomputable def Rs (F : Sphere n → ℝ) (H : Submodule ℝ (Vec n)) : ℝ :=
  ∫ x, F x ∂(sphereLaw n H)

/-- the kernel integral -/
noncomputable def Kint (k : ℕ) (F : Sphere n → ℝ) (H : Submodule ℝ (Vec n)) : ℝ :=
  ∫ x, F x * Kk n k x H ∂(sigmaU n)

/-- the truncation error functional on the rectangle side `C` -/
noncomputable def Phi (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (F : Sphere n → ℝ) : ℝ :=
  ∫ H, C.indicator (fun H => Rs F H - Rs F Hᗮ -
    2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Kint k F H) H ∂(grassLaw n)

/-- bounded measurable -/
def Bdd (F : Sphere n → ℝ) : Prop := Measurable F ∧ ∃ c, 0 ≤ c ∧ ∀ x, |F x| ≤ c

lemma Bdd.add {F G : Sphere n → ℝ} (hF : Bdd F) (hG : Bdd G) : Bdd (F + G) := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF
  obtain ⟨hGm, d, hd0, hd⟩ := hG
  exact ⟨hFm.add hGm, c + d, add_nonneg hc0 hd0,
    fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

lemma Bdd.neg {F : Sphere n → ℝ} (hF : Bdd F) : Bdd (-F) := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF
  exact ⟨hFm.neg, c, hc0, fun x => by simpa using hc x⟩

lemma Bdd.sub {F G : Sphere n → ℝ} (hF : Bdd F) (hG : Bdd G) : Bdd (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma Bdd.abs {F : Sphere n → ℝ} (hF : Bdd F) : Bdd (fun x => |F x|) := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF
  exact ⟨hFm.abs, c, hc0, fun x => by simpa using hc x⟩

lemma bdd_ev (F : MvPolynomial (Fin n) ℝ) : Bdd (ev F) := by
  refine ⟨(continuous_ev F).measurable, ?_⟩
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_ev F).continuousOn
  exact ⟨max c 0, le_max_right _ _, fun x => le_trans (by simpa using hc x (Set.mem_univ _))
    (le_max_left _ _)⟩

lemma bdd_ind (A : Set (Sphere n)) (hA : MeasurableSet A) :
    Bdd (A.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator hA, 1, zero_le_one, fun x => ?_⟩
  by_cases h : x ∈ A <;> simp [h]

instance sphereLaw_finite' (H : Submodule ℝ (Vec n)) : IsFiniteMeasure (sphereLaw n H) :=
  sphereLaw_finite H

lemma sphereLaw_univ_le (H : Submodule ℝ (Vec n)) : sphereLaw n H Set.univ ≤ 1 := by
  unfold sphereLaw
  rw [(MeasurableEmbedding.subtype_coe measurableSet_sphere).comap_apply]
  have hφ : Measurable (fun g => ‖H.starProjection g‖⁻¹ • H.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (H.starProjection, g))
    exact this
  haveI := Measure.isProbabilityMeasure_map (μ := gaussVec n) hφ.aemeasurable
  exact le_trans (measure_mono (Set.subset_univ _)) prob_le_one

lemma sphereLaw_real_le (H : Submodule ℝ (Vec n)) : (sphereLaw n H).real Set.univ ≤ 1 := by
  unfold Measure.real
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using sphereLaw_univ_le H)

lemma integral_abs_le_of_bound {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ ≤ 1) (f : α → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := c)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)
  rw [Real.norm_eq_abs] at this
  exact this.trans (by nlinarith [measureReal_nonneg (μ := μ) (s := Set.univ)])

/-- a point of the sphere -/
noncomputable def pt (hn : 1 ≤ n) : Sphere n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

lemma measurable_Rs (hn : 1 ≤ n) {F : Sphere n → ℝ} (hF : Measurable F) :
    Measurable (fun H => Rs F H) :=
  measurable_sphereInt' (pt hn) (fun H => H) measurable_starProj (fun q => F q.1)
    (hF.comp measurable_fst)

lemma measurable_Rs_perp (hn : 1 ≤ n) {F : Sphere n → ℝ} (hF : Measurable F) :
    Measurable (fun H : Submodule ℝ (Vec n) => Rs F Hᗮ) :=
  measurable_sphereInt' (pt hn) (fun H => Hᗮ) measurable_starProj_perp (fun q => F q.1)
    (hF.comp measurable_fst)

lemma measurable_Kint (k : ℕ) {F : Sphere n → ℝ} (hF : Measurable F) :
    Measurable (fun H => Kint k F H) := by
  have hm : Measurable (fun q : Sphere n × Submodule ℝ (Vec n) => F q.1 * Kk n k q.1 q.2) :=
    (hF.comp measurable_fst).mul (measurable_Kk k)
  exact (hm.stronglyMeasurable.integral_prod_left (μ := sigmaU n)).measurable

lemma abs_Rs_le {F : Sphere n → ℝ} (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ x, |F x| ≤ c)
    (H : Submodule ℝ (Vec n)) : |Rs F H| ≤ c :=
  integral_abs_le_of_bound _ (sphereLaw_real_le H) F c hc0 hc

/-- a bound for `K_k` -/
noncomputable def Bk (n k : ℕ) : ℝ := Classical.choose (Kk_bound (n := n) k)

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk n k := (Classical.choose_spec (Kk_bound (n := n) k)).1

lemma abs_Kk_le (k : ℕ) (x : Sphere n) (H : Submodule ℝ (Vec n)) : |Kk n k x H| ≤ Bk n k :=
  (Classical.choose_spec (Kk_bound (n := n) k)).2 x H

lemma measurable_Kk_left (k : ℕ) (H : Submodule ℝ (Vec n)) :
    Measurable (fun x : Sphere n => Kk n k x H) := by
  have h := measurable_Kk (n := n) k
  have := h.comp (measurable_prodMk_right (y := H))
  exact this

lemma integrable_mul_Kk (hn : 1 ≤ n) (k : ℕ) {F : Sphere n → ℝ} (hF : Bdd F)
    (H : Submodule ℝ (Vec n)) : Integrable (fun x => F x * Kk n k x H) (sigmaU n) := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF
  have hm : Measurable (fun x => F x * Kk n k x H) := hFm.mul (measurable_Kk_left k H)
  refine integrable_of_bdd _ _ hm (c * Bk n k) fun x => ?_
  rw [abs_mul]
  exact mul_le_mul (hc x) (abs_Kk_le k x H) (abs_nonneg _) hc0

lemma abs_Kint_le (hn : 1 ≤ n) (k : ℕ) {F : Sphere n → ℝ} (hF : Bdd F) (H : Submodule ℝ (Vec n)) :
    |Kint k F H| ≤ Bk n k * ∫ x, |F x| ∂(sigmaU n) := by
  unfold Kint
  have hFa : Integrable (fun x => |F x|) (sigmaU n) := by
    obtain ⟨hFm, c, hc0, hc⟩ := hF.abs
    exact integrable_of_bdd _ _ hFm c hc
  calc |∫ x, F x * Kk n k x H ∂(sigmaU n)| ≤ ∫ x, |F x * Kk n k x H| ∂(sigmaU n) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, Bk n k * |F x| ∂(sigmaU n) := by
        refine integral_mono (integrable_mul_Kk hn k hF H).abs (hFa.const_mul _) fun x => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_Kk_le k x H) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

lemma Rs_add {F G : Sphere n → ℝ} (hF : Bdd F) (hG : Bdd G) (H : Submodule ℝ (Vec n)) :
    Rs (F + G) H = Rs F H + Rs G H := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF
  obtain ⟨hGm, d, hd0, hd⟩ := hG
  unfold Rs
  exact integral_add (integrable_of_bdd _ _ hFm c hc) (integrable_of_bdd _ _ hGm d hd)

lemma Kint_add (hn : 1 ≤ n) (k : ℕ) {F G : Sphere n → ℝ} (hF : Bdd F) (hG : Bdd G)
    (H : Submodule ℝ (Vec n)) : Kint k (F + G) H = Kint k F H + Kint k G H := by
  unfold Kint
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_Kk hn k hF H) (integrable_mul_Kk hn k hG H)

/-- the integrand of `Phi` -/
noncomputable def phiInt (J : ℕ) (F : Sphere n → ℝ) (H : Submodule ℝ (Vec n)) : ℝ :=
  Rs F H - Rs F Hᗮ - 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Kint k F H

lemma Phi_eq (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (F : Sphere n → ℝ) :
    Phi J C F = ∫ H, C.indicator (phiInt J F) H ∂(grassLaw n) := rfl

lemma measurable_phiInt (hn : 1 ≤ n) (J : ℕ) {F : Sphere n → ℝ} (hF : Measurable F) :
    Measurable (phiInt J F) := by
  unfold phiInt
  exact ((measurable_Rs hn hF).sub (measurable_Rs_perp hn hF)).sub
    (measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_Kint k hF))

lemma abs_phiInt_le (hn : 1 ≤ n) (J : ℕ) {F : Sphere n → ℝ} (hF : Bdd F) (H : Submodule ℝ (Vec n)) :
    |phiInt J F H| ≤ Rs (fun x => |F x|) H + Rs (fun x => |F x|) Hᗮ +
      2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * ∫ x, |F x| ∂(sigmaU n) := by
  unfold phiInt
  have h1 : ∀ V : Submodule ℝ (Vec n), |Rs F V| ≤ Rs (fun x => |F x|) V := fun V =>
    abs_integral_le_integral_abs
  have h2 : |∑ k ∈ (Finset.Icc 1 J).filter Odd, Kint k F H| ≤
      ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * ∫ x, |F x| ∂(sigmaU n) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => abs_Kint_le hn k hF H)
  have := h1 H
  have := h1 Hᗮ
  calc _ ≤ |Rs F H - Rs F Hᗮ| + |2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Kint k F H| :=
        abs_sub _ _
    _ ≤ |Rs F H| + |Rs F Hᗮ| + 2 * |∑ k ∈ (Finset.Icc 1 J).filter Odd, Kint k F H| := by
        rw [abs_mul, abs_two]; linarith [abs_sub (Rs F H) (Rs F Hᗮ)]
    _ ≤ _ := by linarith

lemma bdd_phiInt (hn : 1 ≤ n) (J : ℕ) {F : Sphere n → ℝ} (hF : Bdd F) :
    ∃ c, ∀ H, |phiInt J F H| ≤ c := by
  obtain ⟨hFm, c, hc0, hc⟩ := hF.abs
  refine ⟨c + c + 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * ∫ x, |F x| ∂(sigmaU n),
    fun H => (abs_phiInt_le hn J hF H).trans ?_⟩
  have := abs_Rs_le c hc0 hc H
  have := abs_Rs_le c hc0 hc Hᗮ
  have := le_abs_self (Rs (fun x => |F x|) H)
  have := le_abs_self (Rs (fun x => |F x|) Hᗮ)
  linarith

lemma integrable_phiInt (hn : 1 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (hC : MeasurableSet C)
    {F : Sphere n → ℝ} (hF : Bdd F) : Integrable (C.indicator (phiInt J F)) (grassLaw n) := by
  obtain ⟨c, hc⟩ := bdd_phiInt hn J hF
  refine integrable_of_bdd _ _ ((measurable_phiInt hn J hF.1).indicator hC) c fun H => ?_
  by_cases h : H ∈ C
  · rw [Set.indicator_of_mem h]; exact hc H
  · rw [Set.indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans (hc H)

lemma Phi_add (hn : 1 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (hC : MeasurableSet C)
    {F G : Sphere n → ℝ} (hF : Bdd F) (hG : Bdd G) :
    Phi J C (F + G) = Phi J C F + Phi J C G := by
  rw [Phi_eq, Phi_eq, Phi_eq, ← integral_add (integrable_phiInt hn J C hC hF)
    (integrable_phiInt hn J C hC hG)]
  congr 1; funext H
  by_cases h : H ∈ C
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
    simp only [phiInt]
    rw [Rs_add hF hG, Rs_add hF hG]
    simp only [Kint_add hn _ hF hG, Finset.sum_add_distrib]
    ring
  · simp [Set.indicator_of_notMem h]

lemma Phi_le_L1 (hn : Even n) (hn4 : 4 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n)))
    (hC : MeasurableSet C) {G : Sphere n → ℝ} (hG : Bdd G) :
    |Phi J C G| ≤ (2 + 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k) *
      ∫ x, |G x| ∂(sigmaU n) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hGm, c, hc0, hc⟩ := hG.abs
  set I := ∫ x, |G x| ∂(sigmaU n)
  have hY : Integrable (fun H => Rs (fun x => |G x|) H + Rs (fun x => |G x|) Hᗮ +
      2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * I) (grassLaw n) := by
    refine ((integrable_of_bdd _ _ (measurable_Rs hn1 hGm) c (abs_Rs_le c hc0 hc)).add
      (integrable_of_bdd _ _ (measurable_Rs_perp hn1 hGm) c (fun H => abs_Rs_le c hc0 hc Hᗮ))).add
      (integrable_const _)
  rw [Phi_eq]
  calc |∫ H, C.indicator (phiInt J G) H ∂(grassLaw n)|
      ≤ ∫ H, |C.indicator (phiInt J G) H| ∂(grassLaw n) := abs_integral_le_integral_abs
    _ ≤ ∫ H, (Rs (fun x => |G x|) H + Rs (fun x => |G x|) Hᗮ +
          2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * I) ∂(grassLaw n) := by
        refine integral_mono (integrable_phiInt hn1 J C hC hG).abs hY fun H => ?_
        have h0 : 0 ≤ Rs (fun x => |G x|) H + Rs (fun x => |G x|) Hᗮ +
            2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * I :=
          (abs_nonneg _).trans (abs_phiInt_le hn1 J hG H)
        by_cases h : H ∈ C
        · rw [Set.indicator_of_mem h]; exact abs_phiInt_le hn1 J hG H
        · rw [Set.indicator_of_notMem h, abs_zero]; exact h0
    _ = I + I + 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k * I := by
        rw [integral_add (by exact (integrable_of_bdd _ _ (measurable_Rs hn1 hGm) c
          (abs_Rs_le c hc0 hc)).add (integrable_of_bdd _ _ (measurable_Rs_perp hn1 hGm) c
          (fun H => abs_Rs_le c hc0 hc Hᗮ))) (integrable_const _),
          integral_add (integrable_of_bdd _ _ (measurable_Rs hn1 hGm) c (abs_Rs_le c hc0 hc))
          (integrable_of_bdd _ _ (measurable_Rs_perp hn1 hGm) c (fun H => abs_Rs_le c hc0 hc Hᗮ)),
          integral_const]
        simp only [Rs]
        rw [mixture hn hn4 _ hGm c hc, mixture_perp hn hn4 _ hGm c hc]
        simp
        try rfl
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- bounded measurable, general -/
def BddM {α : Type} [MeasurableSpace α] (f : α → ℝ) : Prop := Measurable f ∧ ∃ c, ∀ x, |f x| ≤ c

lemma BddM.integrable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : BddM f) : Integrable f μ := by
  obtain ⟨hm, c, hc⟩ := hf; exact integrable_of_bdd μ f hm c hc

lemma BddM.mul {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : BddM f) (hg : BddM g) :
    BddM (fun x => f x * g x) := by
  obtain ⟨hfm, c, hc⟩ := hf
  obtain ⟨hgm, d, hd⟩ := hg
  refine ⟨hfm.mul hgm, c * d, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hd x) (abs_nonneg _) ((abs_nonneg _).trans (hc x))

lemma BddM.add {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : BddM f) (hg : BddM g) :
    BddM (fun x => f x + g x) := by
  obtain ⟨hfm, c, hc⟩ := hf
  obtain ⟨hgm, d, hd⟩ := hg
  exact ⟨hfm.add hgm, c + d, fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

lemma BddM.const_mul {α : Type} [MeasurableSpace α] {f : α → ℝ} (hf : BddM f) (a : ℝ) :
    BddM (fun x => a * f x) := BddM.mul ⟨measurable_const, |a|, fun _ => le_rfl⟩ hf

lemma BddM.sum {α : Type} [MeasurableSpace α] (s : Finset ℕ) (u : ℕ → α → ℝ)
    (hu : ∀ j, BddM (u j)) : BddM (fun x => ∑ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a).add ih

lemma cs_ineq {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f g : α → ℝ)
    (hf : BddM f) (hg : BddM g) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hff : Integrable (fun x => f x * f x) μ := (hf.mul hf).integrable
  have hgg : Integrable (fun x => g x * g x) μ := (hg.mul hg).integrable
  have hfg : Integrable (fun x => f x * g x) μ := (hf.mul hg).integrable
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (t * f x + g x) ^ 2) =
        fun x => ((t * t) * (f x * f x) + (2 * t) * (f x * g x)) + g x * g x := by
      funext x; ring
    have i1 : Integrable (fun x => (t * t) * (f x * f x) + (2 * t) * (f x * g x)) μ :=
      (hff.const_mul _).add (hfg.const_mul _)
    rw [e, integral_add i1 hgg,
      integral_add (hff.const_mul _) (hfg.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    simp only [sq]
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  apply Real.abs_le_sqrt
  nlinarith

lemma integral_sq_sum {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Finset ℕ) (u : ℕ → α → ℝ) (hu : ∀ j, BddM (u j))
    (horth : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → ∫ x, u j x * u j' x ∂μ = 0) :
    ∫ x, (∑ j ∈ s, u j x) ^ 2 ∂μ = ∑ j ∈ s, ∫ x, u j x ^ 2 ∂μ := by
  have e : (fun x => (∑ j ∈ s, u j x) ^ 2) = fun x => ∑ j ∈ s, ∑ j' ∈ s, u j x * u j' x := by
    funext x; rw [sq, Finset.sum_mul_sum]
  rw [e, integral_finsetSum _ fun j _ => (BddM.sum s _ fun j' => (hu j).mul (hu j')).integrable]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun j' _ => ((hu j).mul (hu j')).integrable]
  rw [Finset.sum_eq_single j (fun j' hj' hne => horth j hj j' hj' (Ne.symm hne))
    (fun h => absurd hj h)]
  simp only [sq]

lemma bddM_Rs (hn : 1 ≤ n) {F : Sphere n → ℝ} (hF : Bdd F) : BddM (fun H => Rs F H) := by
  obtain ⟨hm, c, hc0, hc⟩ := hF
  exact ⟨measurable_Rs hn hm, c, abs_Rs_le c hc0 hc⟩

lemma bddM_of_Bdd {F : Sphere n → ℝ} (hF : Bdd F) : BddM F := by
  obtain ⟨hm, c, hc0, hc⟩ := hF; exact ⟨hm, c, hc⟩

lemma aCoef_nonneg (hn4 : 4 ≤ n) (k : ℕ) : 0 ≤ aCoef n k := by
  unfold aCoef
  have h1 : (0:ℝ) < ((n:ℝ) - 1) / 2 := by
    have : (4:ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  exact div_nonneg (ascPochhammer_pos k _ (by norm_num)).le (ascPochhammer_pos k _ h1).le

lemma aCoef_anti (hn : Even n) (hn4 : 4 ≤ n) (J k : ℕ) (hJ : 1 ≤ J) (hk : J + 1 ≤ k) :
    aCoef n k ≤ aCoef n (J + 1) := by
  have hE := (lemma_3_2 n hn hn4).2.2.2.2.1
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · exact (hE k (by omega)).trans (ih (by omega))

lemma finrank_ne_bot (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    H ≠ ⊥ ∧ Hᗮ ≠ ⊥ := by
  constructor
  · intro h; rw [h, finrank_bot] at hH; omega
  · intro h
    have := Submodule.finrank_add_finrank_orthogonal H
    rw [h, finrank_bot, finrank_vec] at this
    omega

lemma Rs_const (H : Submodule ℝ (Vec n)) (hH : H ≠ ⊥) (c : ℝ) : Rs (fun _ => c) H = c := by
  unfold Rs
  rw [integral_const, Measure.real, sphereLaw_univ H hH]; simp

/-- weight of a harmonic degree in the truncation error -/
noncomputable def wt (J j : ℕ) : ℝ := if Even j ∧ Odd (j / 2) ∧ J < j / 2 then 2 else 0

lemma isSH_ev {j : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.IsHomogeneous j)
    (hΔ : laplacianPoly P = 0) :
    IsSphericalHarmonic n j (fun v : Vec n => MvPolynomial.eval (fun i => v i) P) :=
  ⟨P, hP, hΔ, fun _ _ => rfl⟩

lemma Kint_harm (hn : Even n) (hn4 : 4 ≤ n) {j : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.IsHomogeneous j) (hΔ : laplacianPoly P = 0) (k : ℕ) (hk : 1 ≤ k)
    (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    Kint k (ev P) H = if j = 2 * k then Rs (ev P) H else 0 := by
  split_ifs with hj
  · subst hj
    exact (((lemma_3_2 n hn hn4).2.2.1 k _ hk (isSH_ev P hP hΔ)).2.2 H hH).symm
  · exact orth_harm (by omega) _ _ (isSH_ev P hP hΔ) ((lemma_3_2 n hn hn4).1 k H hH) hj

lemma ev_hom0 (P : MvPolynomial (Fin n) ℝ) (hP : P.IsHomogeneous 0) :
    ∃ c : ℝ, ev P = fun _ => c := by
  by_cases hP0 : P = 0
  · exact ⟨0, by funext x; simp [ev, hP0]⟩
  · have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hP.totalDegree hP0)
    exact ⟨P.coeff 0, by funext x; rw [ev, h1]; simp⟩

lemma phiInt_harm (hn : Even n) (hn4 : 4 ≤ n) (J : ℕ) {j : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.IsHomogeneous j) (hΔ : laplacianPoly P = 0) :
    phiInt J (ev P) =ᵐ[grassLaw n] fun H => wt J j * Rs (ev P) H := by
  have hn1 : 1 ≤ n := by omega
  set S := (Finset.Icc 1 J).filter Odd with hS
  have hmeasQ : MeasurableSet {H : Submodule ℝ (Vec n) | phiInt J (ev P) H = wt J j * Rs (ev P) H} :=
    measurableSet_eq_fun (measurable_phiInt hn1 J (bdd_ev P).1)
      (measurable_const.mul (measurable_Rs hn1 (bdd_ev P).1))
  have hsum : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
      ∑ k ∈ S, Kint k (ev P) H = (∑ k ∈ S, if j = 2 * k then (1:ℝ) else 0) * Rs (ev P) H := by
    intro H hH
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Kint_harm hn hn4 P hP hΔ k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 H hH]
    split_ifs <;> simp
  rcases Nat.even_or_odd j with ⟨k', hk'⟩ | hodd
  · have hj : j = 2 * k' := by omega
    subst hj
    have hcount : (∑ k ∈ S, if 2 * k' = 2 * k then (1:ℝ) else 0) = if k' ∈ S then 1 else 0 := by
      have e : ∀ k, (2 * k' = 2 * k) ↔ (k' = k) := by intro k; omega
      simp_rw [e]
      rw [Finset.sum_ite_eq]
    have hdiv : 2 * k' / 2 = k' := by omega
    rcases Nat.eq_zero_or_pos k' with h0 | hpos
    · subst h0
      refine ae_grass _ hmeasQ fun H hH => ?_
      obtain ⟨c, hc⟩ := ev_hom0 P hP
      have h0S : (0 : ℕ) ∉ S := by simp [hS]
      have hw : wt J (2 * 0) = 0 := by simp [wt]
      simp only [Set.mem_ofPred_eq]
      unfold phiInt
      rw [hsum H hH, hcount, if_neg h0S, hw, hc, Rs_const H (finrank_ne_bot hn4 H hH).1,
        Rs_const Hᗮ (finrank_ne_bot hn4 H hH).2]
      ring
    · have hc2 := ((lemma_3_2 n hn hn4).2.2.1 k' _ hpos (isSH_ev P hP hΔ)).2.1
      have hmeas2 : MeasurableSet {H : Submodule ℝ (Vec n) | ∑ k ∈ S, Kint k (ev P) H =
          (if k' ∈ S then (1:ℝ) else 0) * Rs (ev P) H} :=
        measurableSet_eq_fun (Finset.measurable_sum _ fun k _ => measurable_Kint k (bdd_ev P).1)
          (measurable_const.mul (measurable_Rs hn1 (bdd_ev P).1))
      have hae := ae_grass _ hmeas2 fun H hH => by
        show _ = _
        rw [hsum H hH, hcount]
      filter_upwards [hc2, hae] with H h1 h2
      have h1' : Rs (ev P) Hᗮ = (-1) ^ k' * Rs (ev P) H := h1
      unfold phiInt
      rw [h2, h1']
      unfold wt
      rw [hdiv]
      rcases Nat.even_or_odd k' with he | ho
      · have hno : ¬ Odd k' := Nat.not_odd_iff_even.mpr he
        have hnS : k' ∉ S := by
          rw [hS, Finset.mem_filter]; rintro ⟨_, h⟩; exact hno h
        have hnw : ¬ (Even (2 * k') ∧ Odd k' ∧ J < k') := by
          rintro ⟨_, h, _⟩; exact hno h
        rw [if_neg hnS, he.neg_one_pow, if_neg hnw]
        ring
      · rw [ho.neg_one_pow]
        by_cases hJk : J < k'
        · have hnS : k' ∉ S := by
            simp only [hS, Finset.mem_filter, Finset.mem_Icc]; omega
          rw [if_neg hnS, if_pos ⟨even_two_mul k', ho, hJk⟩]; ring
        · have hS' : k' ∈ S := by
            simp only [hS, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hpos, by omega⟩, ho⟩
          rw [if_pos hS', if_neg (by rintro ⟨_, _, h⟩; exact hJk h)]; ring
  · refine ae_grass _ hmeasQ fun H hH => ?_
    have hB := (lemma_3_2 n hn hn4).2.1 j _ hodd (isSH_ev P hP hΔ) H hH
    have hr1 : Rs (ev P) H = 0 := hB.1
    have hr2 : Rs (ev P) Hᗮ = 0 := hB.2
    have hw : wt J j = 0 := by
      simp only [wt]; rw [if_neg (by rintro ⟨h, _⟩; exact (Nat.not_even_iff_odd.mpr hodd) h)]
    simp only [Set.mem_ofPred_eq]
    unfold phiInt
    rw [hsum H hH, hr1, hr2, hw]; ring

lemma Bdd.sum (s : Finset ℕ) (u : ℕ → Sphere n → ℝ) (hu : ∀ j, Bdd (u j)) :
    Bdd (fun x => ∑ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, le_rfl, fun x => by simp⟩
  | insert a s ha ih =>
    have e : (fun x => ∑ j ∈ insert a s, u j x) = u a + fun x => ∑ j ∈ s, u j x := by
      funext x; simp [Finset.sum_insert ha]
    rw [e]; exact (hu a).add ih

lemma Phi_zero (J : ℕ) (C : Set (Submodule ℝ (Vec n))) : Phi J C (fun _ => 0) = 0 := by
  simp [Phi, Rs, Kint]

lemma Phi_sum (hn1 : 1 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (hC : MeasurableSet C)
    (s : Finset ℕ) (u : ℕ → Sphere n → ℝ) (hu : ∀ j, Bdd (u j)) :
    Phi J C (fun x => ∑ j ∈ s, u j x) = ∑ j ∈ s, Phi J C (u j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Phi_zero J C
  | insert a s ha ih =>
    have e : (fun x => ∑ j ∈ insert a s, u j x) = u a + fun x => ∑ j ∈ s, u j x := by
      funext x; simp [Finset.sum_insert ha]
    rw [e, Phi_add hn1 J C hC (hu a) (Bdd.sum s u hu), ih, Finset.sum_insert ha]

/-- the indicator of `C` -/
noncomputable def chi (C : Set (Submodule ℝ (Vec n))) (H : Submodule ℝ (Vec n)) : ℝ :=
  C.indicator (fun _ => (1 : ℝ)) H

lemma indicator_eq_chi_mul (C : Set (Submodule ℝ (Vec n))) (g : Submodule ℝ (Vec n) → ℝ)
    (H : Submodule ℝ (Vec n)) : C.indicator g H = chi C H * g H := by
  by_cases h : H ∈ C <;> simp [chi, h]

lemma bddM_chi (C : Set (Submodule ℝ (Vec n))) (hC : MeasurableSet C) : BddM (chi C) :=
  ⟨measurable_const.indicator hC, 1, fun H => by by_cases h : H ∈ C <;> simp [chi, h]⟩

lemma Phi_ev_harm (hn : Even n) (hn4 : 4 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n))) {j : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (hP : P.IsHomogeneous j) (hΔ : laplacianPoly P = 0) :
    Phi J C (ev P) = ∫ H, chi C H * (wt J j * Rs (ev P) H) ∂(grassLaw n) := by
  rw [Phi_eq]
  apply integral_congr_ae
  filter_upwards [phiInt_harm hn hn4 J P hP hΔ] with H hH
  rw [indicator_eq_chi_mul, hH]

lemma Phi_poly (hn : Even n) (hn4 : 4 ≤ n) (J : ℕ) (hJ : 1 ≤ J) (C : Set (Submodule ℝ (Vec n)))
    (hC : MeasurableSet C) (P : MvPolynomial (Fin n) ℝ) :
    |Phi J C (ev P)| ≤ 2 * Real.sqrt (aCoef n (J + 1)) *
      Real.sqrt (∫ x, ev P x ^ 2 ∂(sigmaU n)) * Real.sqrt ((grassLaw n).real C) := by
  have hn1 : 1 ≤ n := by omega
  have L := lemma_3_2 n hn hn4
  obtain ⟨D, h, hh, hdec⟩ := harmonic_decomp hn1 P
  set s := Finset.range (D + 1)
  have hP : ev P = fun x => ∑ j ∈ s, ev (h j) x := by
    funext x; exact hdec x (by simp)
  set Y : Submodule ℝ (Vec n) → ℝ := fun H => ∑ j ∈ s, wt J j * Rs (ev (h j)) H with hY
  have hRb : ∀ j, BddM (fun H => Rs (ev (h j)) H) := fun j => bddM_Rs hn1 (bdd_ev _)
  have hYb : BddM Y := BddM.sum s _ fun j => (hRb j).const_mul _
  have hPhi : Phi J C (ev P) = ∫ H, chi C H * Y H ∂(grassLaw n) := by
    rw [hP, Phi_sum hn1 J C hC s _ (fun j => bdd_ev _)]
    rw [Finset.sum_congr rfl fun j _ => Phi_ev_harm hn hn4 J C (h j) (hh j).1 (hh j).2]
    rw [← integral_finsetSum _ fun j _ => ((bddM_chi C hC).mul ((hRb j).const_mul _)).integrable]
    congr 1; funext H; rw [hY, Finset.mul_sum]
  -- Cauchy–Schwarz
  have hcs := cs_ineq (grassLaw n) (chi C) Y (bddM_chi C hC) hYb
  have hchi : ∫ H, chi C H ^ 2 ∂(grassLaw n) = (grassLaw n).real C := by
    have e : (fun H => chi C H ^ 2) = C.indicator (fun _ => (1:ℝ)) := by
      funext H; by_cases hH : H ∈ C <;> simp [chi, hH]
    rw [e]; exact integral_indicator_one hC
  -- the spectral bound
  have horthR : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → ∫ H, (wt J j * Rs (ev (h j)) H) *
      (wt J j' * Rs (ev (h j')) H) ∂(grassLaw n) = 0 := by
    intro j _ j' _ hjj
    have := L.2.2.2.1 j j' _ _ hjj (isSH_ev (h j) (hh j).1 (hh j).2)
      (isSH_ev (h j') (hh j').1 (hh j').2)
    rw [show (fun H => (wt J j * Rs (ev (h j)) H) * (wt J j' * Rs (ev (h j')) H)) =
      fun H => (wt J j * wt J j') * (Rs (ev (h j)) H * Rs (ev (h j')) H) by funext H; ring,
      integral_const_mul]
    rw [show (∫ H, Rs (ev (h j)) H * Rs (ev (h j')) H ∂(grassLaw n)) = 0 from this, mul_zero]
  have hY2 : ∫ H, Y H ^ 2 ∂(grassLaw n) =
      ∑ j ∈ s, ∫ H, (wt J j * Rs (ev (h j)) H) ^ 2 ∂(grassLaw n) :=
    integral_sq_sum (grassLaw n) s _ (fun j => (hRb j).const_mul _) horthR
  have hterm : ∀ j ∈ s, ∫ H, (wt J j * Rs (ev (h j)) H) ^ 2 ∂(grassLaw n) ≤
      4 * aCoef n (J + 1) * ∫ x, ev (h j) x ^ 2 ∂(sigmaU n) := by
    intro j _
    have hI0 : 0 ≤ ∫ x, ev (h j) x ^ 2 ∂(sigmaU n) := integral_nonneg fun x => sq_nonneg _
    have ha0 := aCoef_nonneg hn4 (J + 1)
    unfold wt
    split_ifs with hw
    · obtain ⟨⟨k', hk'⟩, hodd, hJk⟩ := hw
      have hj : j = 2 * k' := by omega
      have hdiv : j / 2 = k' := by omega
      rw [hdiv] at hJk
      have hk1 : 1 ≤ k' := by omega
      have hspec := (L.2.2.1 k' _ hk1 (isSH_ev (h j) (hj ▸ (hh j).1) (hh j).2)).1
      have e : (fun H => (2 * Rs (ev (h j)) H) ^ 2) = fun H => 4 * Rs (ev (h j)) H ^ 2 := by
        funext H; ring
      rw [e, integral_const_mul]
      rw [show (∫ H, Rs (ev (h j)) H ^ 2 ∂(grassLaw n)) =
        aCoef n k' * ∫ x, ev (h j) x ^ 2 ∂(sigmaU n) from hspec]
      have := aCoef_anti hn hn4 J k' hJ hJk
      nlinarith
    · simp only [zero_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
  have hsumev : ∑ j ∈ s, ∫ x, ev (h j) x ^ 2 ∂(sigmaU n) = ∫ x, ev P x ^ 2 ∂(sigmaU n) := by
    rw [hP]
    refine (integral_sq_sum (sigmaU n) s (fun j => ev (h j)) (fun j => bddM_of_Bdd (bdd_ev _))
      fun j _ j' _ hjj => ?_).symm
    exact orth_harm (by omega) _ _ (isSH_ev (h j) (hh j).1 (hh j).2)
      (isSH_ev (h j') (hh j').1 (hh j').2) hjj
  have hYle : ∫ H, Y H ^ 2 ∂(grassLaw n) ≤ 4 * aCoef n (J + 1) * ∫ x, ev P x ^ 2 ∂(sigmaU n) := by
    rw [hY2, ← hsumev, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  rw [hPhi]
  refine hcs.trans ?_
  rw [hchi]
  have ha0 := aCoef_nonneg hn4 (J + 1)
  have hI0 : 0 ≤ ∫ x, ev P x ^ 2 ∂(sigmaU n) := integral_nonneg fun x => sq_nonneg _
  calc Real.sqrt ((grassLaw n).real C) * Real.sqrt (∫ H, Y H ^ 2 ∂(grassLaw n))
      ≤ Real.sqrt ((grassLaw n).real C) *
          Real.sqrt (4 * aCoef n (J + 1) * ∫ x, ev P x ^ 2 ∂(sigmaU n)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYle) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
        ring

lemma Phi_ind (hn : Even n) (hn4 : 4 ≤ n) (J : ℕ) (hJ : 1 ≤ J) (C : Set (Submodule ℝ (Vec n)))
    (hC : MeasurableSet C) (A : Set (Sphere n)) (hA : MeasurableSet A) :
    |Phi J C (A.indicator (fun _ => (1 : ℝ)))| ≤ 2 * Real.sqrt (aCoef n (J + 1)) *
      Real.sqrt ((sigmaU n).real A) * Real.sqrt ((grassLaw n).real C) := by
  have hn1 : 1 ≤ n := by omega
  set f : Sphere n → ℝ := A.indicator (fun _ => (1 : ℝ)) with hf
  have hfb : Bdd f := bdd_ind A hA
  set W := 2 + 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ ∑ k ∈ (Finset.Icc 1 J).filter Odd, Bk n k :=
      Finset.sum_nonneg fun k _ => Bk_nonneg k
    linarith
  set K := 2 * Real.sqrt (aCoef n (J + 1)) * Real.sqrt ((grassLaw n).real C) with hK
  have hK0 : 0 ≤ K := by positivity
  have hf2 : ∫ x, f x ^ 2 ∂(sigmaU n) = (sigmaU n).real A := by
    have e : (fun x => f x ^ 2) = A.indicator (fun _ => (1:ℝ)) := by
      funext x; by_cases hx : x ∈ A <;> simp [hf, hx]
    rw [e]; exact integral_indicator_one hA
  have hbound : ∀ ε : ℝ, 0 < ε →
      |Phi J C f| ≤ W * ε + K * Real.sqrt ((sigmaU n).real A + ε) := by
    intro ε hε
    obtain ⟨p, hp1, hp2⟩ := poly_approx hn1 f hfb.1 1
      (fun x => by by_cases hx : x ∈ A <;> simp [hf, hx]) ε hε
    have hsplit : f = (f - ev p) + ev p := by funext x; simp
    have hdiff : Bdd (f - ev p) := hfb.sub (bdd_ev p)
    rw [hsplit, Phi_add hn1 J C hC hdiff (bdd_ev p)]
    have e1 := Phi_le_L1 hn hn4 J C hC hdiff
    have e1' : |Phi J C (f - ev p)| ≤ W * ε := by
      refine e1.trans (mul_le_mul_of_nonneg_left ?_ hW0)
      simpa [ev] using hp1
    have e2 := Phi_poly hn hn4 J hJ C hC p
    have e2' : |Phi J C (ev p)| ≤ K * Real.sqrt ((sigmaU n).real A + ε) := by
      refine e2.trans ?_
      rw [hK, mul_right_comm (2 * Real.sqrt (aCoef n (J + 1)))]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      rw [← hf2]; simpa [ev] using hp2
    exact (abs_add_le _ _).trans (add_le_add e1' e2')
  have hcont : Continuous (fun ε : ℝ => W * ε + K * Real.sqrt ((sigmaU n).real A + ε)) := by
    fun_prop
  have ht : Filter.Tendsto (fun ε : ℝ => W * ε + K * Real.sqrt ((sigmaU n).real A + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (W * 0 + K * Real.sqrt ((sigmaU n).real A + 0))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  simp only [mul_zero, zero_add, add_zero] at this
  rw [hK] at this
  calc |Phi J C f| ≤ _ := this
    _ = _ := by ring

lemma bddM_Kint (hn1 : 1 ≤ n) (k : ℕ) {F : Sphere n → ℝ} (hF : Bdd F) :
    BddM (fun H => Kint k F H) :=
  ⟨measurable_Kint k hF.1, Bk n k * ∫ x, |F x| ∂(sigmaU n), abs_Kint_le hn1 k hF⟩

lemma bddM_Rs_perp (hn1 : 1 ≤ n) {F : Sphere n → ℝ} (hF : Bdd F) :
    BddM (fun H : Submodule ℝ (Vec n) => Rs F Hᗮ) := by
  obtain ⟨hm, c, hc0, hc⟩ := hF
  exact ⟨measurable_Rs_perp hn1 hm, c, fun H => abs_Rs_le c hc0 hc Hᗮ⟩

lemma Phi_expand (hn1 : 1 ≤ n) (J : ℕ) (C : Set (Submodule ℝ (Vec n))) (hC : MeasurableSet C)
    {F : Sphere n → ℝ} (hF : Bdd F) :
    Phi J C F = (∫ H, chi C H * Rs F H ∂(grassLaw n) - ∫ H, chi C H * Rs F Hᗮ ∂(grassLaw n)) -
      2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, ∫ H, chi C H * Kint k F H ∂(grassLaw n) := by
  rw [Phi_eq]
  simp_rw [indicator_eq_chi_mul]
  have e : (fun H => chi C H * phiInt J F H) = fun H =>
      (chi C H * Rs F H - chi C H * Rs F Hᗮ) -
        2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, chi C H * Kint k F H := by
    funext H; unfold phiInt; rw [mul_sub, mul_sub, mul_left_comm (chi C H) 2, Finset.mul_sum]
  have i1 := ((bddM_chi C hC).mul (bddM_Rs hn1 hF)).integrable (μ := grassLaw n)
  have i2 := ((bddM_chi C hC).mul (bddM_Rs_perp hn1 hF)).integrable (μ := grassLaw n)
  have i3 : Integrable (fun H => ∑ k ∈ (Finset.Icc 1 J).filter Odd, chi C H * Kint k F H)
      (grassLaw n) :=
    (BddM.sum _ (fun k H => chi C H * Kint k F H)
      (fun k => (bddM_chi C hC).mul (bddM_Kint hn1 k hF))).integrable
  have i12 : Integrable (fun H => chi C H * Rs F H - chi C H * Rs F Hᗮ) (grassLaw n) := i1.sub i2
  have i3' : Integrable (fun H => 2 * ∑ k ∈ (Finset.Icc 1 J).filter Odd, chi C H * Kint k F H)
      (grassLaw n) := i3.const_mul 2
  rw [e, integral_sub i12 i3', integral_sub i1 i2, integral_const_mul,
    integral_finsetSum _ fun k _ => ((bddM_chi C hC).mul (bddM_Kint hn1 k hF)).integrable]

theorem main_bound (n d J : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hJ : 1 ≤ J)
    (T : RectPartition (Sphere n) (Submodule ℝ (Vec n)) d)
    (ψ : Sphere n × Submodule ℝ (Vec n) → ℝ)
    (hψ : ∀ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ x ∈ T.A i, ∀ H ∈ T.B i, ψ (x, H) = c) :
    adv n ψ ≤
      (1 / 2) * ∑ k ∈ (Finset.Icc 1 J).filter Odd,
          |∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n)| +
        (1 / 2) * Real.sqrt (2 ^ d * aCoef n (J + 1)) := by
  have hn1 : 1 ≤ n := by omega
  haveI : IsProbabilityMeasure (sigmaU n) := sigmaU_prob hn1
  haveI : IsProbabilityMeasure (mu0 n) := by unfold mu0; infer_instance
  choose c hc1 hc2 using hψ
  set S := (Finset.Icc 1 J).filter Odd with hS
  set fA : Fin T.m → Sphere n → ℝ := fun i => (T.A i).indicator (fun _ => (1:ℝ)) with hfA
  set gB : Fin T.m → Submodule ℝ (Vec n) → ℝ := fun i => chi (T.B i) with hgB
  have hfAb : ∀ i, Bdd (fA i) := fun i => bdd_ind _ (T.measurableSet_A i)
  have hgBb : ∀ i, BddM (gB i) := fun i => bddM_chi _ (T.measurableSet_B i)
  have hgen : ∀ (c' : Fin T.m → ℝ) (x : Sphere n) (H : Submodule ℝ (Vec n)),
      ∃ i0, x ∈ T.A i0 ∧ H ∈ T.B i0 ∧ ∑ i, c' i * (fA i x * gB i H) = c' i0 := by
    intro c' x H
    obtain ⟨i0, ⟨hx, hH⟩, huniq⟩ := T.existsUnique x H
    refine ⟨i0, hx, hH, ?_⟩
    rw [Finset.sum_eq_single i0]
    · simp [hfA, hgB, chi, hx, hH]
    · intro i _ hi
      by_cases hxi : x ∈ T.A i
      · have hHi : H ∉ T.B i := fun h => hi (huniq i ⟨hxi, h⟩)
        simp [hfA, hgB, chi, hHi]
      · simp [hfA, hxi]
    · simp
  have hψeq : ψ = fun q => ∑ i, c i * (fA i q.1 * gB i q.2) := by
    funext q
    obtain ⟨i0, hx, hH, he⟩ := hgen c q.1 q.2
    rw [he, ← hc2 i0 q.1 hx q.2 hH]
  -- promise means
  have hpm : ∀ (V : Submodule ℝ (Vec n) → Submodule ℝ (Vec n)),
      (∀ i, Integrable (fun H => gB i H * Rs (fA i) (V H)) (grassLaw n)) →
      ∫ H, ∫ x, ψ (x, H) ∂(sphereLaw n (V H)) ∂(grassLaw n) =
        ∑ i, c i * ∫ H, gB i H * Rs (fA i) (V H) ∂(grassLaw n) := by
    intro V hV
    have hin : ∀ H, ∫ x, ψ (x, H) ∂(sphereLaw n (V H)) =
        ∑ i, c i * (gB i H * Rs (fA i) (V H)) := by
      intro H
      rw [hψeq]
      have e : (fun x : Sphere n => ∑ i, c i * (fA i x * gB i H)) =
          fun x => ∑ i, (c i * gB i H) * fA i x := by
        funext x; refine Finset.sum_congr rfl fun i _ => by ring
      simp only []
      rw [e, integral_finsetSum _ fun i _ =>
        ((bddM_of_Bdd (hfAb i)).integrable (μ := sphereLaw n (V H))).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]; unfold Rs; ring
    simp_rw [hin]
    rw [integral_finsetSum _ fun i _ => (hV i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hpm1 := hpm (fun H => H) fun i => ((hgBb i).mul (bddM_Rs hn1 (hfAb i))).integrable
  have hpm2 := hpm (fun H => Hᗮ) fun i => ((hgBb i).mul (bddM_Rs_perp hn1 (hfAb i))).integrable
  -- kernel integrals
  have hker : ∀ k, ∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n) =
      ∑ i, c i * ∫ H, gB i H * Kint k (fA i) H ∂(grassLaw n) := by
    intro k
    have hb : ∀ i, BddM (fun q : Sphere n × Submodule ℝ (Vec n) =>
        fA i q.1 * gB i q.2 * Kk n k q.1 q.2) := by
      intro i
      obtain ⟨hm1, c1, hc1'⟩ := bddM_of_Bdd (hfAb i)
      obtain ⟨hm2, c2, hc2'⟩ := hgBb i
      refine (BddM.mul (BddM.mul ⟨hm1.comp measurable_fst, c1, fun q => hc1' q.1⟩
        ⟨hm2.comp measurable_snd, c2, fun q => hc2' q.2⟩)
        ⟨measurable_Kk k, Bk n k, fun q => abs_Kk_le k q.1 q.2⟩)
    rw [hψeq]
    have e : (fun q : Sphere n × Submodule ℝ (Vec n) =>
        (∑ i, c i * (fA i q.1 * gB i q.2)) * Kk n k q.1 q.2) =
        fun q => ∑ i, c i * (fA i q.1 * gB i q.2 * Kk n k q.1 q.2) := by
      funext q; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only []
    rw [e, integral_finsetSum _ fun i _ => ((hb i).integrable (μ := mu0 n)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    congr 1
    unfold mu0
    rw [integral_prod_symm _ ((hb i).integrable (μ := (sigmaU n).prod (grassLaw n)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
    simp only []
    unfold Kint
    rw [← integral_const_mul]
    congr 1; funext x; ring
  -- partition of unity
  have hsum1 : ∑ i, (sigmaU n).real (T.A i) * (grassLaw n).real (T.B i) = 1 := by
    have h1 : ∫ q, ∑ i, (1:ℝ) * (fA i q.1 * gB i q.2) ∂(mu0 n) = 1 := by
      have : (fun q : Sphere n × Submodule ℝ (Vec n) => ∑ i, (1:ℝ) * (fA i q.1 * gB i q.2)) =
          fun _ => 1 := by
        funext q
        obtain ⟨i0, _, _, he⟩ := hgen (fun _ => 1) q.1 q.2
        exact he
      rw [this]; simp
    rw [integral_finsetSum] at h1
    · rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [one_mul]
      unfold mu0
      rw [integral_prod_mul (fun x => fA i x) (fun H => gB i H)]
      simp only [hfA, hgB, chi]
      rw [show (∫ x, (T.A i).indicator (fun _ => (1:ℝ)) x ∂(sigmaU n)) = (sigmaU n).real (T.A i)
          from integral_indicator_one (T.measurableSet_A i),
        show (∫ H, (T.B i).indicator (fun _ => (1:ℝ)) H ∂(grassLaw n)) = (grassLaw n).real (T.B i)
          from integral_indicator_one (T.measurableSet_B i)]
    · intro i _
      obtain ⟨hm1, c1, hc1'⟩ := bddM_of_Bdd (hfAb i)
      obtain ⟨hm2, c2, hc2'⟩ := hgBb i
      exact (BddM.const_mul (BddM.mul ⟨hm1.comp measurable_fst, c1, fun q => hc1' q.1⟩
        ⟨hm2.comp measurable_snd, c2, fun q => hc2' q.2⟩) 1).integrable
  -- the identity 4 adv = Σ c_i Φ_i + 2 Σ_k ∫ ψ K_k
  set Ph : Fin T.m → ℝ := fun i => Phi J (T.B i) (fA i) with hPh
  have hPhe : ∀ i, Ph i = (∫ H, gB i H * Rs (fA i) H ∂(grassLaw n) -
      ∫ H, gB i H * Rs (fA i) Hᗮ ∂(grassLaw n)) -
      2 * ∑ k ∈ S, ∫ H, gB i H * Kint k (fA i) H ∂(grassLaw n) :=
    fun i => Phi_expand hn1 J (T.B i) (T.measurableSet_B i) (hfAb i)
  have hkey : 4 * adv n ψ = ∑ i, c i * Ph i +
      2 * ∑ k ∈ S, ∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n) := by
    have hswap : ∑ k ∈ S, ∑ i, c i * ∫ H, gB i H * Kint k (fA i) H ∂(grassLaw n) =
        ∑ i, c i * ∑ k ∈ S, ∫ H, gB i H * Kint k (fA i) H ∂(grassLaw n) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    unfold adv promiseMean
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [hpm1, hpm2]
    simp_rw [hker, hPhe]
    rw [hswap, show ∀ A B : ℝ, 4 * ((A - B) / 4) = A - B from fun A B => by ring,
      ← Finset.sum_sub_distrib, Finset.mul_sum (s := (Finset.univ : Finset (Fin T.m))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- bounds
  set a := aCoef n (J + 1)
  have ha0 : 0 ≤ a := aCoef_nonneg hn4 (J + 1)
  set u : Fin T.m → ℝ := fun i =>
    Real.sqrt ((sigmaU n).real (T.A i)) * Real.sqrt ((grassLaw n).real (T.B i)) with hu
  have hPhb : ∀ i, |Ph i| ≤ 2 * Real.sqrt a * u i := by
    intro i
    have := Phi_ind hn hn4 J hJ (T.B i) (T.measurableSet_B i) (T.A i) (T.measurableSet_A i)
    simp only [hPh, hu]; linarith
  have hu2 : ∑ i, u i ^ 2 = 1 := by
    rw [← hsum1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu]
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
  have hu0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => by positivity
  have husum : ∑ i, u i ≤ Real.sqrt (T.m : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T.m))) (f := u)
    rw [hu2, Finset.card_univ, Fintype.card_fin, mul_one] at this
    exact this
  have hsumc : ∑ i, c i * Ph i ≤ 2 * Real.sqrt a * Real.sqrt (T.m : ℝ) := by
    calc ∑ i, c i * Ph i ≤ ∑ i, 2 * Real.sqrt a * u i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : |c i * Ph i| = |Ph i| := by
            rcases hc1 i with h | h <;> simp [h]
          exact (le_abs_self _).trans (this ▸ hPhb i)
      _ = 2 * Real.sqrt a * ∑ i, u i := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left husum (by positivity)
  have hsk : ∑ k ∈ S, ∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n) ≤
      ∑ k ∈ S, |∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n)| :=
    Finset.sum_le_sum fun k _ => le_abs_self _
  have hm : Real.sqrt a * Real.sqrt (T.m : ℝ) ≤ Real.sqrt (2 ^ d * a) := by
    rw [← Real.sqrt_mul ha0, mul_comm a]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ ha0
    exact_mod_cast T.card_le
  linarith

end VSPSqrt.TruncAux

open VSPSqrt in
theorem solution (n d J : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hJ : 1 ≤ J)
    (T : RectPartition (Sphere n) (Submodule ℝ (Vec n)) d)
    (ψ : Sphere n × Submodule ℝ (Vec n) → ℝ)
    (hψ : ∀ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ x ∈ T.A i, ∀ H ∈ T.B i, ψ (x, H) = c) :
    adv n ψ ≤
      (1 / 2) * ∑ k ∈ (Finset.Icc 1 J).filter Odd,
          |∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n)| +
        (1 / 2) * Real.sqrt (2 ^ d * aCoef n (J + 1)) :=
  VSPSqrt.TruncAux.main_bound n d J hn hn4 hJ T ψ hψ
