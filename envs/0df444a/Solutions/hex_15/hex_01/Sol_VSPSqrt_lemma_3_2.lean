-- Prove2me | solution 1 for VSPSqrt.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-13T00:00:12.852043+00:00
-- url     : https://prove2.me/submissions/51c2eda4-412a-4b92-9dd3-4a5156ee0a13

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory

namespace VSPSqrt.SpecAux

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


end VSPSqrt.SpecAux

/-! ############################################################
## Lemma 3.2 interface (appended after Base.lean content)
############################################################ -/

namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-- evaluation of a polynomial at a vector -/
noncomputable def evv (p : MvPolynomial (Fin n) ℝ) (y : Vec n) : ℝ :=
  MvPolynomial.eval (fun i => y i) p

lemma evv_coe (p : MvPolynomial (Fin n) ℝ) (x : Sphere n) : evv p (x : Vec n) = ev p x := rfl

/-- matrix entries of `S_H = 2 P_H - I` -/
noncomputable def sEntry (H : Submodule ℝ (Vec n)) (i j : Fin n) : ℝ :=
  inner ℝ (EuclideanSpace.single i (1 : ℝ))
    ((2 : ℝ) • H.starProjection (EuclideanSpace.single j (1 : ℝ)) - EuclideanSpace.single j (1 : ℝ))

/-- the quadratic form `x^T S_H x` as a polynomial -/
noncomputable def SPoly (H : Submodule ℝ (Vec n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (sEntry H i j) * MvPolynomial.X i * MvPolynomial.X j

/-- Gaussian expectation of a polynomial -/
noncomputable def EG (n : ℕ) (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∫ g, evv p g ∂(gaussVec n)

end VSPSqrt.SpecAux

namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Arithmetic of `aCoef` -/

lemma A_prod (n k : ℕ) :
    aCoef n k = ∏ j ∈ Finset.range k, ((1 / 2 + (j : ℝ)) / (((n : ℝ) - 1) / 2 + j)) := by
  unfold aCoef
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    rw [mul_div_mul_comm]

lemma A_factor_nonneg (hn4 : 4 ≤ n) (j : ℕ) :
    0 ≤ (1 / 2 + (j : ℝ)) / (((n : ℝ) - 1) / 2 + j) := by
  have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hj : (0 : ℝ) ≤ j := by positivity
  apply div_nonneg <;> linarith

lemma A_nonneg (hn4 : 4 ≤ n) (k : ℕ) : 0 ≤ aCoef n k := by
  rw [A_prod]
  exact Finset.prod_nonneg fun j _ => A_factor_nonneg hn4 j

theorem part5 (hn4 : 4 ≤ n) : ∀ k : ℕ, 1 ≤ k → aCoef n (k + 1) ≤ aCoef n k := by
  intro k _
  rw [A_prod, A_prod, Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ j ∈ Finset.range k, ((1 / 2 + (j : ℝ)) / (((n : ℝ) - 1) / 2 + j)) :=
    Finset.prod_nonneg fun j _ => A_factor_nonneg hn4 j
  have h1 : (1 / 2 + (k : ℝ)) / (((n : ℝ) - 1) / 2 + k) ≤ 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hk0 : (0 : ℝ) ≤ k := by positivity
    rw [div_le_one (by linarith)]
    linarith
  calc _ ≤ (∏ j ∈ Finset.range k, ((1 / 2 + (j : ℝ)) / (((n : ℝ) - 1) / 2 + j))) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

theorem part6 (hn4 : 4 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → aCoef n k ≤ (2 * (k : ℝ) / ((n : ℝ) - 1)) ^ k := by
  intro k _
  rw [A_prod]
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  calc ∏ j ∈ Finset.range k, ((1 / 2 + (j : ℝ)) / (((n : ℝ) - 1) / 2 + j))
      ≤ ∏ _j ∈ Finset.range k, (2 * (k : ℝ) / ((n : ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun j _ => A_factor_nonneg hn4 j) fun j hj => ?_
        have hjk : (j : ℝ) + 1 ≤ k := by
          have := Finset.mem_range.mp hj; exact_mod_cast this
        have hj0 : (0 : ℝ) ≤ j := by positivity
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

end VSPSqrt.SpecAux
namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Part B: algebra (agent B) -/

open MvPolynomial in
theorem evv_smul_hom {m : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m) (c : ℝ)
    (y : Vec n) : evv p (c • y) = c ^ m * evv p y := by
  unfold evv
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = m := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma B_inner_eq (x y : Vec n) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma B_sEntry (H : Submodule ℝ (Vec n)) (i j : Fin n) :
    sEntry H i j = ((2 : ℝ) • H.starProjection (EuclideanSpace.single j (1 : ℝ)) -
      EuclideanSpace.single j (1 : ℝ)) i := by
  unfold sEntry
  rw [EuclideanSpace.inner_single_left]; simp

lemma B_decomp (y : Vec n) : y = ∑ j, y j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

open MvPolynomial in
theorem evv_SPoly (H : Submodule ℝ (Vec n)) (y : Vec n) : evv (SPoly H) y = reflForm n H y := by
  unfold evv SPoly reflForm
  set L : Vec n →L[ℝ] Vec n := (2 : ℝ) • H.starProjection - ContinuousLinearMap.id ℝ (Vec n) with hL
  have hLy : ∀ v : Vec n, (2 : ℝ) • H.starProjection v - v = L v := by
    intro v; simp [hL]
  rw [hLy, B_inner_eq]
  conv_rhs => rw [B_decomp y]
  simp only [map_sum, map_smul, map_mul, eval_C, eval_X, B_sEntry, hLy]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem SPoly_hom (H : Submodule ℝ (Vec n)) : (SPoly H).IsHomogeneous 2 := by
  unfold SPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using ((MvPolynomial.isHomogeneous_C (Fin n) (sEntry H i j)).mul
    (MvPolynomial.isHomogeneous_X ℝ i)).mul (MvPolynomial.isHomogeneous_X ℝ j)

lemma B_continuous_evv (p : MvPolynomial (Fin n) ℝ) : Continuous (evv p) := by
  unfold evv
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)

lemma B_radon_odd {j : ℕ} (hj : Odd j) (h : Vec n → ℝ) (hh : IsSphericalHarmonic n j h)
    (V : Submodule ℝ (Vec n)) : radon n h V = 0 := by
  obtain ⟨p, hp, -, hpx⟩ := hh
  set F : Vec n → ℝ := evv p with hFdef
  have hF : Measurable F := (B_continuous_evv p).measurable
  have h1 : radon n h V = ∫ x : Sphere n, F x ∂(sphereLaw n V) := by
    unfold radon
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : ‖(x : Vec n)‖ = 1 := by simp
    simp only [hpx _ hx, hFdef, evv]
  rw [h1, integral_sphereLaw' V F hF]
  set G : Vec n → ℝ := fun g => (Sphere n : Set (Vec n)).indicator F (phi V.starProjection g)
    with hGdef
  have hG : Measurable G := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact (hF.indicator measurableSet_sphere).comp this
  let U : Vec n ≃ₗᵢ[ℝ] Vec n := LinearIsometryEquiv.neg ℝ
  have hmap := mix_gauss_map (n := n) U
  have hneg : ∀ g, G (U g) = - G g := by
    intro g
    have e1 : phi V.starProjection (U g) = -(phi V.starProjection g) := by
      simp [U, phi, smul_neg]
    simp only [hGdef, e1]
    by_cases hs : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
    · have hs' : -(phi V.starProjection g) ∈ (Sphere n : Set (Vec n)) := by
        rw [mem_sphere_zero_iff_norm, norm_neg]; rwa [mem_sphere_zero_iff_norm] at hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      have := evv_smul_hom p hp (-1) (phi V.starProjection g)
      rw [neg_one_smul, hj.neg_one_pow] at this
      simp only [hFdef, this]; ring
    · have hs' : -(phi V.starProjection g) ∉ (Sphere n : Set (Vec n)) := by
        rw [mem_sphere_zero_iff_norm, norm_neg]; rwa [mem_sphere_zero_iff_norm] at hs
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs', neg_zero]
  have h2 : ∫ g, G g ∂(gaussVec n) = ∫ g, G (U g) ∂(gaussVec n) := by
    conv_lhs => rw [← hmap]
    rw [integral_map U.continuous.measurable.aemeasurable hG.aestronglyMeasurable]
  have h3 : ∫ g, G (U g) ∂(gaussVec n) = - ∫ g, G g ∂(gaussVec n) := by
    simp only [hneg, integral_neg]
  show ∫ g, G g ∂(gaussVec n) = 0
  linarith

theorem part2 :
    ∀ (j : ℕ) (h : Vec n → ℝ), Odd j → IsSphericalHarmonic n j h →
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = 0 ∧ radonPerp n h H = 0 := by
  intro j h hj hh H _
  exact ⟨B_radon_odd hj h hh H, B_radon_odd hj h hh Hᗮ⟩

lemma B_refl_inner (H : Submodule ℝ (Vec n)) (u v : Vec n) :
    inner ℝ ((2 : ℝ) • H.starProjection u - u) ((2 : ℝ) • H.starProjection v - v) =
      inner ℝ u v := by
  have h1 : inner ℝ (H.starProjection u) (H.starProjection v) = inner ℝ u (H.starProjection v) := by
    rw [Submodule.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr (H.starProjection_apply_mem v)]
  have h2 : inner ℝ (H.starProjection u) v = inner ℝ u (H.starProjection v) :=
    Submodule.inner_starProjection_left_eq_right H u v
  have h3 : inner ℝ v (H.starProjection u) = inner ℝ u (H.starProjection v) := by
    rw [real_inner_comm, h2]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
    RCLike.conj_to_real]
  ring

lemma B_sym (H : Submodule ℝ (Vec n)) (i j : Fin n) : sEntry H i j = sEntry H j i := by
  unfold sEntry
  rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    ← Submodule.inner_starProjection_left_eq_right,
    real_inner_comm (H.starProjection (EuclideanSpace.single i (1:ℝ))),
    real_inner_comm (EuclideanSpace.single j (1:ℝ))]
  congr 1; exact real_inner_comm _ _

lemma B_sq (H : Submodule ℝ (Vec n)) (i j : Fin n) :
    ∑ l, sEntry H i l * sEntry H l j = if i = j then 1 else 0 := by
  have : ∀ l, sEntry H i l * sEntry H l j = sEntry H l i * sEntry H l j := by
    intro l; rw [B_sym H i l]
  rw [Finset.sum_congr rfl fun l _ => this l]
  simp only [B_sEntry]
  rw [← B_inner_eq, B_refl_inner, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

lemma B_trace (H : Submodule ℝ (Vec n)) :
    ∑ i, sEntry H i i = 2 * (Module.finrank ℝ H : ℝ) - n := by
  have hP : LinearMap.IsProj H (H.starProjection : Vec n →L[ℝ] Vec n).toLinearMap :=
    ⟨fun x => H.starProjection_apply_mem x, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have htr := hP.trace
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)] at htr
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.inner_single_left, map_one, one_mul] at htr
  unfold sEntry
  simp only [inner_sub_right, inner_smul_right, Finset.sum_sub_distrib, ← Finset.mul_sum, htr,
    EuclideanSpace.inner_single_left]
  simp

section BAlg
open MvPolynomial

/-- gradient pairing -/
noncomputable def B_gp (F G : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, pderiv i F * pderiv i G

/-- row `i` of `S` as a linear form -/
noncomputable def B_lin (H : Submodule ℝ (Vec n)) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ l, C (sEntry H i l) * X l

lemma B_pderiv_pow (i : Fin n) (F : MvPolynomial (Fin n) ℝ) (b : ℕ) :
    pderiv i (F ^ b) = (b : MvPolynomial (Fin n) ℝ) * F ^ (b - 1) * pderiv i F := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring

lemma B_lap_pow (F : MvPolynomial (Fin n) ℝ) (a : ℕ) :
    laplacianPoly (F ^ a) = (a : MvPolynomial (Fin n) ℝ) * ((a - 1 : ℕ) : MvPolynomial (Fin n) ℝ) *
      F ^ (a - 1 - 1) * B_gp F F + (a : MvPolynomial (Fin n) ℝ) * F ^ (a - 1) * laplacianPoly F := by
  unfold laplacianPoly B_gp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [B_pderiv_pow, pderiv_mul, Derivation.map_natCast]
  ring

lemma B_gp_comm (F G : MvPolynomial (Fin n) ℝ) : B_gp F G = B_gp G F := by
  unfold B_gp; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma B_gp_pow (F G : MvPolynomial (Fin n) ℝ) (a : ℕ) :
    B_gp (F ^ a) G = (a : MvPolynomial (Fin n) ℝ) * F ^ (a - 1) * B_gp F G := by
  unfold B_gp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B_pderiv_pow]; ring

lemma B_pderiv_S (H : Submodule ℝ (Vec n)) (i : Fin n) :
    pderiv i (SPoly H) = 2 * B_lin H i := by
  unfold SPoly B_lin
  simp only [map_sum, pderiv_mul, pderiv_C, alg_pderiv_X, zero_mul, zero_add, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, B_sym H _ i]
  ring

lemma B_pderiv_lin (H : Submodule ℝ (Vec n)) (i j : Fin n) :
    pderiv j (B_lin H i) = C (sEntry H i j) := by
  unfold B_lin
  simp only [map_sum, pderiv_mul, pderiv_C, alg_pderiv_X, zero_mul, zero_add, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma B_lap_S (H : Submodule ℝ (Vec n)) (hn : Even n) (hH : Module.finrank ℝ H = n / 2) :
    laplacianPoly (SPoly H) = 0 := by
  unfold laplacianPoly
  simp only [B_pderiv_S, pderiv_mul, alg_pderiv_two, zero_mul, zero_add, B_pderiv_lin]
  rw [← Finset.mul_sum, ← map_sum, B_trace, hH]
  obtain ⟨m, rfl⟩ := hn
  have : (m + m) / 2 = m := by omega
  rw [this]; push_cast; ring_nf; simp

lemma B_gp_SS (H : Submodule ℝ (Vec n)) : B_gp (SPoly H) (SPoly H) = 4 * alg_r n := by
  have key : ∑ i, B_lin H i * B_lin H i = alg_r n := by
    unfold B_lin alg_r
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    have : ∀ m, ∑ i, C (sEntry H i l) * X l * (C (sEntry H i m) * X m) =
        C (∑ i, sEntry H l i * sEntry H i m) * X l * X m := by
      intro m
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [B_sym H i l, map_mul]; ring
    simp only [this, B_sq, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold B_gp
  simp only [B_pderiv_S]
  rw [← key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma B_gp_Sr (H : Submodule ℝ (Vec n)) : B_gp (SPoly H) (alg_r n) = 4 * SPoly H := by
  have key : ∑ i, B_lin H i * X i = SPoly H := by
    unfold B_lin SPoly
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold B_gp
  simp only [B_pderiv_S, alg_pderiv_r]
  rw [← key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma B_gp_rr : B_gp (alg_r n) (alg_r n) = 4 * alg_r n := by
  unfold B_gp
  simp only [alg_pderiv_r]
  unfold alg_r
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

end BAlg

section BAlg2
open MvPolynomial

lemma B_lap_FG (F G : MvPolynomial (Fin n) ℝ) (hFF : B_gp F F = 4 * G) (hFG : B_gp F G = 4 * F)
    (hGG : B_gp G G = 4 * G) (hF : laplacianPoly F = 0) (hG : laplacianPoly G = ((2 * n : ℕ) : MvPolynomial (Fin n) ℝ))
    (a b : ℕ) :
    laplacianPoly (F ^ a * G ^ b) =
      C (4 * (a : ℝ) * ((a : ℝ) - 1)) * (F ^ (a - 2) * G ^ (b + 1)) +
      C (8 * (a : ℝ) * b + 4 * (b : ℝ) * ((b : ℝ) - 1) + 2 * (n : ℝ) * b) * (F ^ a * G ^ (b - 1)) := by
  rw [alg_lap_mul, show (∑ i, pderiv i (F ^ a) * pderiv i (G ^ b)) = B_gp (F ^ a) (G ^ b) from rfl,
    B_lap_pow F, B_lap_pow G, B_gp_pow, B_gp_comm F (G ^ b), B_gp_pow, B_gp_comm G F, hFF, hFG, hGG,
    hF, hG]
  simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one]
  have h2 : ∀ x : ℕ, x + 1 + 1 - 2 = x := fun x => by omega
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp only [h2, Nat.add_sub_cancel, Nat.zero_sub, zero_add, Nat.sub_self, pow_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] <;> ring

end BAlg2

/-- Gegenbauer coefficient including the factor `2^(k-2j)` -/
noncomputable def B_c (lam : ℝ) (k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (ascPochhammer ℝ (k - j)).eval lam /
    ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) * 2 ^ (k - 2 * j)

lemma B_coef (j m : ℕ) :
    B_c (lamN n) (2 * j + 2 + m) j *
        (4 * ((2 * j + 2 + m - 2 * j : ℕ) : ℝ) * (((2 * j + 2 + m - 2 * j : ℕ) : ℝ) - 1)) +
      B_c (lamN n) (2 * j + 2 + m) (j + 1) *
        (8 * ((2 * j + 2 + m - 2 * (j + 1) : ℕ) : ℝ) * ((2 * (j + 1) : ℕ) : ℝ) +
          4 * ((2 * (j + 1) : ℕ) : ℝ) * (((2 * (j + 1) : ℕ) : ℝ) - 1) +
          2 * (n : ℝ) * ((2 * (j + 1) : ℕ) : ℝ)) = 0 := by
  unfold B_c
  have e1 : 2 * j + 2 + m - 2 * j = m + 1 + 1 := by omega
  have e2 : 2 * j + 2 + m - j = (m + j + 1) + 1 := by omega
  have e3 : 2 * j + 2 + m - 2 * (j + 1) = m := by omega
  have e4 : 2 * j + 2 + m - (j + 1) = m + j + 1 := by omega
  rw [e1, e2, e3, e4, ascPochhammer_succ_eval]
  simp only [Nat.factorial_succ, pow_succ]
  unfold lamN
  push_cast
  field_simp
  ring

section BAlg3
open MvPolynomial

lemma B_lap_Cmul (c : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    laplacianPoly (C c * P) = C c * laplacianPoly P := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, alg_lap_smul]

lemma B_lap_P0 (F G : MvPolynomial (Fin n) ℝ) (hFF : B_gp F F = 4 * G) (hFG : B_gp F G = 4 * F)
    (hGG : B_gp G G = 4 * G) (hF : laplacianPoly F = 0)
    (hG : laplacianPoly G = ((2 * n : ℕ) : MvPolynomial (Fin n) ℝ)) (k : ℕ) :
    laplacianPoly (∑ j ∈ Finset.range (k / 2 + 1),
      C (B_c (lamN n) k j) * (F ^ (k - 2 * j) * G ^ (2 * j))) = 0 := by
  rw [alg_lap_sum]
  have hdist : ∀ (c a b : ℝ) (P Q : MvPolynomial (Fin n) ℝ),
      C c * (C a * P + C b * Q) = C (c * a) * P + C (c * b) * Q := by
    intro c a b P Q; simp only [map_mul]; ring
  simp only [B_lap_Cmul, B_lap_FG F G hFF hFG hGG hF hG, hdist, Finset.sum_add_distrib]
  set J := k / 2 with hJ
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hα : (4 * ((k - 2 * J : ℕ) : ℝ) * (((k - 2 * J : ℕ) : ℝ) - 1)) = 0 := by
    have : k - 2 * J = 0 ∨ k - 2 * J = 1 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  rw [hα]
  simp only [mul_zero, map_zero, zero_mul, add_zero, Nat.cast_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : 2 * j + 2 ≤ k := by simp only [Finset.mem_range] at hj; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
  have e1 : 2 * j + 2 + m - 2 * (j + 1) = 2 * j + 2 + m - 2 * j - 2 := by omega
  have e2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1, e2, ← add_mul, ← map_add, ← e1, B_coef, map_zero, zero_mul]

end BAlg3

open MvPolynomial in
theorem part1 (hn : Even n) (hn4 : 4 ≤ n) :
    ∀ (k : ℕ) (H : Submodule ℝ (Vec n)), Module.finrank ℝ H = n / 2 →
      IsSphericalHarmonic n (2 * k) (fun x => Kk n k x H) := by
  intro k H hH
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨C 1, ?_, ?_, ?_⟩
    · simpa using isHomogeneous_C (Fin n) (1 : ℝ)
    · exact alg_lap_lt_two (C 1) (isHomogeneous_C (Fin n) (1 : ℝ)) (by norm_num)
    · intro x _; simp [Kk]
  · refine ⟨C ((lamN n + k) / lamN n) * ∑ j ∈ Finset.range (k / 2 + 1),
      C (B_c (lamN n) k j) * (SPoly H ^ (k - 2 * j) * alg_r n ^ (2 * j)), ?_, ?_, ?_⟩
    · have h := (isHomogeneous_C (Fin n) ((lamN n + k) / lamN n)).mul
        (IsHomogeneous.sum (Finset.range (k / 2 + 1))
          (fun j => C (B_c (lamN n) k j) * (SPoly H ^ (k - 2 * j) * alg_r n ^ (2 * j))) (2 * k)
          fun j hj => by
            have h1 := (isHomogeneous_C (Fin n) (B_c (lamN n) k j)).mul
              (((SPoly_hom H).pow (k - 2 * j)).mul ((alg_r_hom n).pow (2 * j)))
            have hj' : j ≤ k / 2 := by simpa [Nat.lt_succ_iff] using hj
            have : 0 + (2 * (k - 2 * j) + 2 * (2 * j)) = 2 * k := by omega
            rwa [this] at h1)
      simpa using h
    · rw [B_lap_Cmul, B_lap_P0 (SPoly H) (alg_r n) (B_gp_SS H) (B_gp_Sr H) B_gp_rr
        (B_lap_S H hn hH) alg_lap_r, mul_zero]
    · intro x hx
      have hS : MvPolynomial.eval (fun i => x i) (SPoly H) = reflForm n H x := evv_SPoly H x
      simp only [Kk, if_neg (Nat.pos_iff_ne_zero.mp hk), map_mul, map_sum, map_pow, eval_C, hS,
        alg_eval_r x hx, one_pow, mul_one]
      congr 1
      unfold gegenbauer B_c
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring

end VSPSqrt.SpecAux
namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Part D: Gaussian polynomial calculus (agent D) -/

open MvPolynomial
open scoped ENNReal

/-! ### All moments framework (real-valued) -/

/-- `f` has all natural moments. -/
def D_AM {X : Type*} [MeasurableSpace X] (ρ : Measure X) (f : X → ℝ) : Prop :=
  ∀ p : ℕ, MemLp f p ρ

instance D_holder2 (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h2 : ((2 * p : ℕ) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by push_cast; ring
    rw [h2, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]

section AMsec
variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

lemma D_AM.integrable {f : X → ℝ} (h : D_AM ρ f) : Integrable f ρ := by
  have := h 1
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

lemma D_AM.mul {f g : X → ℝ} (hf : D_AM ρ f) (hg : D_AM ρ g) :
    D_AM ρ (fun x => f x * g x) := by
  intro p
  exact (hg (2 * p)).mul' (hf (2 * p))

lemma D_AM.add {f g : X → ℝ} (hf : D_AM ρ f) (hg : D_AM ρ g) :
    D_AM ρ (fun x => f x + g x) := fun p => (hf p).add (hg p)

lemma D_AM.const [IsFiniteMeasure ρ] (c : ℝ) : D_AM ρ (fun _ : X => c) := fun _ => memLp_const c

lemma D_AM.const_mul [IsFiniteMeasure ρ] {f : X → ℝ} (c : ℝ) (hf : D_AM ρ f) :
    D_AM ρ (fun x => c * f x) := (D_AM.const c).mul hf

lemma D_AM.sum [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, D_AM ρ (f i)) : D_AM ρ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_AM.const (ρ := ρ) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma D_AM.prod [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, D_AM ρ (f i)) : D_AM ρ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_AM.const (ρ := ρ) (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma D_AM.pow [IsFiniteMeasure ρ] {f : X → ℝ} (hf : D_AM ρ f) (m : ℕ) :
    D_AM ρ (fun x => f x ^ m) := by
  have := D_AM.prod (Finset.range m) (f := fun _ => f) (fun _ _ => hf)
  simpa using this

lemma D_AM.comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : X → ℝ} (hf : D_AM ρ f)
    {g : Y → X} (hg : MeasurePreserving g ν ρ) : D_AM ν (fun y => f (g y)) :=
  fun p => (hf p).comp_measurePreserving hg

lemma D_AM.eval [IsFiniteMeasure ρ] {ι : Type*} [Fintype ι] {x : ι → X → ℝ}
    (hx : ∀ i, D_AM ρ (x i)) (P : MvPolynomial ι ℝ) :
    D_AM ρ (fun ω => MvPolynomial.eval (fun i => x i ω) P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact D_AM.sum _ fun s _ => D_AM.const_mul _ (D_AM.prod _ fun i _ => (hx i).pow _)

end AMsec

instance D_isGaussian (n : ℕ) : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance

lemma D_AM_dual (L : StrongDual ℝ (Vec n)) : D_AM (gaussVec n) (fun g => L g) :=
  fun p => IsGaussian.memLp_dual (gaussVec n) L p (by simp)

lemma D_AM_coord (i : Fin n) : D_AM (gaussVec n) (fun g : Vec n => g i) :=
  D_AM_dual (EuclideanSpace.proj i)

lemma D_AM_evv (q : MvPolynomial (Fin n) ℝ) : D_AM (gaussVec n) (evv q) :=
  D_AM.eval (fun i => D_AM_coord i) q

lemma D_int (q : MvPolynomial (Fin n) ℝ) : Integrable (evv q) (gaussVec n) :=
  (D_AM_evv q).integrable

/-! ### Linearity of `EG` -/

lemma D_evv_add (p q : MvPolynomial (Fin n) ℝ) (y : Vec n) :
    evv (p + q) y = evv p y + evv q y := by simp [evv]

lemma D_evv_mul (p q : MvPolynomial (Fin n) ℝ) (y : Vec n) :
    evv (p * q) y = evv p y * evv q y := by simp [evv]

lemma D_evv_C (c : ℝ) (y : Vec n) : evv (C c : MvPolynomial (Fin n) ℝ) y = c := by simp [evv]

lemma D_evv_X (i : Fin n) (y : Vec n) : evv (X i : MvPolynomial (Fin n) ℝ) y = y i := by
  simp [evv]

lemma D_EG_add (p q : MvPolynomial (Fin n) ℝ) : EG n (p + q) = EG n p + EG n q := by
  unfold EG
  simp_rw [D_evv_add]
  exact integral_add (D_int p) (D_int q)

lemma D_EG_sub (p q : MvPolynomial (Fin n) ℝ) : EG n (p - q) = EG n p - EG n q := by
  unfold EG
  have : ∀ y, evv (p - q) y = evv p y - evv q y := fun y => by simp [evv]
  simp_rw [this]
  exact integral_sub (D_int p) (D_int q)

lemma D_EG_C_mul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) : EG n (C c * p) = c * EG n p := by
  unfold EG
  simp_rw [D_evv_mul, D_evv_C]
  exact integral_const_mul c _

lemma D_EG_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) : EG n (c • p) = c * EG n p := by
  rw [MvPolynomial.smul_eq_C_mul, D_EG_C_mul]

lemma D_EG_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    EG n (∑ i ∈ s, f i) = ∑ i ∈ s, EG n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EG, evv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D_EG_add, ih]

lemma D_EG_C (c : ℝ) : EG n (C c : MvPolynomial (Fin n) ℝ) = c := by
  unfold EG; simp_rw [D_evv_C]; simp

lemma D_EG_zero : EG n (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simpa using D_EG_C (n := n) 0

lemma D_EG_natCast_mul (c : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    EG n ((c : MvPolynomial (Fin n) ℝ) * p) = c * EG n p := by
  rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin n) ℝ), D_EG_C_mul]

/-! ### One-dimensional Gaussian moments -/

noncomputable def D_m (a : ℕ) : ℝ := ∫ x, x ^ a ∂(gaussianReal 0 1)

lemma D_int1 (a : ℕ) : Integrable (fun x : ℝ => x ^ a) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (a : ℝ≥0∞) (by simp)).integrable_norm_pow
    (by omega)
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

lemma D_intpdf (a : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ a) volume := by
  have h := D_int1 a
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

lemma D_m_eq (a : ℕ) : D_m a = ∫ x, gaussianPDFReal 0 1 x * x ^ a := by
  rw [D_m, integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

lemma D_pdf_deriv (x : ℝ) :
    HasDerivAt (fun x => -gaussianPDFReal 0 1 x) (x * gaussianPDFReal 0 1 x) x := by
  have h1 : (fun x => -gaussianPDFReal 0 1 x) =
      fun x => -((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    funext x; simp [gaussianPDFReal]
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine this.congr_deriv ?_
    norm_num
    ring
  have h3 := (h2.exp.const_mul (√(2 * Real.pi))⁻¹).neg
  refine h3.congr_deriv ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

lemma D_m_one : D_m 1 = 0 := by
  simp [D_m]

lemma D_m_succ_succ (a : ℕ) : D_m (a + 2) = (a + 1) * D_m a := by
  rw [D_m_eq, D_m_eq]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (a + 1)) (u' := fun x => (a + 1 : ℝ) * x ^ a)
    (v := fun x => -gaussianPDFReal 0 1 x) (v' := fun x => x * gaussianPDFReal 0 1 x)
    (fun x _ => by
      have := hasDerivAt_pow (a + 1) x
      simpa using this)
    (fun x _ => D_pdf_deriv x)
    (by
      have := D_intpdf (a + 2)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := (D_intpdf a).const_mul (-(a + 1 : ℝ))
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := (D_intpdf (a + 1)).neg
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]; ring)
  have e1 : (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ (a + 2)) =
      fun x => x ^ (a + 1) * (x * gaussianPDFReal 0 1 x) := by funext x; ring
  have e2 : (fun x : ℝ => (a + 1 : ℝ) * x ^ a * -gaussianPDFReal 0 1 x) =
      fun x => -((a + 1 : ℝ) * (gaussianPDFReal 0 1 x * x ^ a)) := by funext x; ring
  rw [e1, hibp, e2, integral_neg, integral_const_mul]
  ring

lemma D_m_rec (a : ℕ) : D_m (a + 1) = a * D_m (a - 1) := by
  rcases a with _ | a
  · simp [D_m_one]
  · rw [show a + 1 + 1 = a + 2 by ring, D_m_succ_succ]
    simp

/-! ### Monomials and Stein's identity -/

lemma D_evv_monomial (s : Fin n →₀ ℕ) (c : ℝ) (y : Vec n) :
    evv (monomial s c) y = c * ∏ j, y j ^ s j := by
  rw [evv, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma D_EG_monomial (s : Fin n →₀ ℕ) (c : ℝ) :
    EG n (monomial s c) = c * ∏ j, D_m (s j) := by
  unfold EG
  simp_rw [D_evv_monomial]
  rw [integral_const_mul, gaussVec, ← map_pi_eq_stdGaussian,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1
  exact integral_fintype_prod_eq_prod (fun j x => x ^ s j)

lemma D_stein_monomial (i : Fin n) (s : Fin n →₀ ℕ) (c : ℝ) :
    EG n (X i * monomial s c) = EG n (pderiv i (monomial s c)) := by
  classical
  rw [pderiv_monomial, X, monomial_mul, D_EG_monomial, D_EG_monomial, one_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, D_m ((Finsupp.single i 1 + s : Fin n →₀ ℕ) j) =
      ∏ j ∈ Finset.univ.erase i, D_m ((s - Finsupp.single i 1 : Fin n →₀ ℕ) j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji.symm]
  rw [hrest]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_tsub, Pi.sub_apply]
  rw [add_comm 1 (s i), D_m_rec]
  ring

theorem D_stein (i : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    EG n (X i * q) = EG n (pderiv i q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial s c => exact D_stein_monomial i s c
  | add p q hp hq => rw [mul_add, D_EG_add, hp, hq, map_add, D_EG_add]


/-! ### Linear forms and directional derivatives -/

noncomputable def D_lin (b : Vec n) : MvPolynomial (Fin n) ℝ := ∑ i, C (b i) * X i

noncomputable def D_dir (b : Vec n) (q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (b i) * pderiv i q

lemma D_stein_lin (b : Vec n) (q : MvPolynomial (Fin n) ℝ) :
    EG n (D_lin b * q) = EG n (D_dir b q) := by
  unfold D_lin D_dir
  rw [Finset.sum_mul, D_EG_sum, D_EG_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, D_EG_C_mul, D_EG_C_mul, D_stein]

lemma D_evv_pow (q : MvPolynomial (Fin n) ℝ) (m : ℕ) (y : Vec n) :
    evv (q ^ m) y = evv q y ^ m := by simp [evv]

lemma D_evv_lin (b y : Vec n) : evv (D_lin b) y = inner ℝ b y := by
  simp [evv, D_lin, PiLp.inner_apply, mul_comm]

lemma D_evv_r (y : Vec n) : evv (alg_r n) y = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [evv, alg_r, sq]

lemma D_dir_add (b : Vec n) (p q : MvPolynomial (Fin n) ℝ) :
    D_dir b (p + q) = D_dir b p + D_dir b q := by
  simp [D_dir, mul_add, Finset.sum_add_distrib]

lemma D_dir_zero (b : Vec n) : D_dir b 0 = 0 := by simp [D_dir]

lemma D_dir_one (b : Vec n) : D_dir b 1 = 0 := by simp [D_dir]

lemma D_dir_mul (b : Vec n) (p q : MvPolynomial (Fin n) ℝ) :
    D_dir b (p * q) = D_dir b p * q + p * D_dir b q := by
  unfold D_dir
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul]; ring

lemma D_dir_pow (b : Vec n) (q : MvPolynomial (Fin n) ℝ) (m : ℕ) :
    D_dir b (q ^ m) = (m : MvPolynomial (Fin n) ℝ) * q ^ (m - 1) * D_dir b q := by
  unfold D_dir
  simp only [pderiv_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma D_pderiv_lin (i : Fin n) (c : Vec n) : pderiv i (D_lin c) = C (c i) := by
  classical
  simp [D_lin, pderiv_X, Pi.single_apply]

lemma D_dir_lin (b c : Vec n) : D_dir b (D_lin c) = C (inner ℝ b c) := by
  unfold D_dir
  simp_rw [D_pderiv_lin, ← map_mul, ← map_sum]
  congr 1
  simp [PiLp.inner_apply, mul_comm]

lemma D_lin_hom (b : Vec n) : (D_lin b).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using MvPolynomial.IsHomogeneous.mul (isHomogeneous_C (Fin n) (b i))
      (isHomogeneous_X ℝ i)

lemma D_dir_hom (b : Vec n) {m : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m) :
    (D_dir b p).IsHomogeneous (m - 1) :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using MvPolynomial.IsHomogeneous.mul (isHomogeneous_C (Fin n) (b i))
      (hp.pderiv (i := i))

lemma D_pderiv_comm (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    simp only [pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · congr 1
      · rw [tsub_right_comm]
      · simp [hij, Ne.symm hij]
        ring
  | add p q hp hq => simp only [map_add, hp, hq]

lemma D_lap_pderiv (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    laplacianPoly (pderiv i p) = pderiv i (laplacianPoly p) := by
  unfold laplacianPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_pderiv_comm j i p, D_pderiv_comm j i (pderiv j p)]

lemma D_lap_dir (b : Vec n) (p : MvPolynomial (Fin n) ℝ) :
    laplacianPoly (D_dir b p) = D_dir b (laplacianPoly p) := by
  unfold D_dir
  rw [alg_lap_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, alg_lap_smul, D_lap_pderiv]

lemma D_evv_dir_self (b : Vec n) {m : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous m) : evv (D_dir b p) b = m * evv p b := by
  have h := congrArg (fun q => evv q b) hp.sum_X_mul_pderiv
  simp only [evv, map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [evv, D_dir, map_sum, map_mul, eval_C]
  exact h

/-! ### Consequences of Stein's identity -/

lemma D_EG_one : EG n (1 : MvPolynomial (Fin n) ℝ) = 1 := by
  simpa using D_EG_C (n := n) 1

lemma D_EG_r_mul {d : ℕ} (G : MvPolynomial (Fin n) ℝ) (hG : G.IsHomogeneous d) :
    EG n (alg_r n * G) = (n + d) * EG n G := by
  have h1 : alg_r n * G = ∑ i, X i * (X i * G) := by
    unfold alg_r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, D_EG_sum]
  simp_rw [D_stein, pderiv_mul, pderiv_X_self, one_mul, D_EG_add]
  rw [Finset.sum_add_distrib, ← D_EG_sum (f := fun i => X i * pderiv i G), hG.sum_X_mul_pderiv,
    nsmul_eq_mul, D_EG_natCast_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma D_EG_lap {m d : ℕ} (p F : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m)
    (hpΔ : laplacianPoly p = 0) (hF : F.IsHomogeneous d) :
    EG n (p * laplacianPoly F) = ((d : ℝ) - m) * EG n (p * F) := by
  set G := ∑ i, EG n (pderiv i p * pderiv i F) with hG
  have h1 : EG n (∑ i, X i * (p * pderiv i F)) = d * EG n (p * F) := by
    have e : ∑ i, X i * (p * pderiv i F) = (d : MvPolynomial (Fin n) ℝ) * (p * F) := by
      have : ∑ i, X i * (p * pderiv i F) = p * ∑ i, X i * pderiv i F := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hF.sum_X_mul_pderiv, nsmul_eq_mul]; ring
    rw [e, D_EG_natCast_mul]
  have h1' : EG n (∑ i, X i * (p * pderiv i F)) = G + EG n (p * laplacianPoly F) := by
    rw [D_EG_sum]
    simp_rw [D_stein, pderiv_mul, D_EG_add]
    rw [Finset.sum_add_distrib, laplacianPoly, Finset.mul_sum, D_EG_sum]
  have h2 : EG n (∑ i, X i * (pderiv i p * F)) = m * EG n (p * F) := by
    have e : ∑ i, X i * (pderiv i p * F) = (m : MvPolynomial (Fin n) ℝ) * (p * F) := by
      have : ∑ i, X i * (pderiv i p * F) = (∑ i, X i * pderiv i p) * F := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hp.sum_X_mul_pderiv, nsmul_eq_mul]; ring
    rw [e, D_EG_natCast_mul]
  have h2' : EG n (∑ i, X i * (pderiv i p * F)) = EG n (laplacianPoly p * F) + G := by
    rw [D_EG_sum]
    simp_rw [D_stein, pderiv_mul, D_EG_add]
    rw [Finset.sum_add_distrib, laplacianPoly, Finset.sum_mul, D_EG_sum]
  rw [hpΔ, zero_mul, D_EG_zero, zero_add] at h2'
  rw [sub_mul]
  linarith

lemma D_vanish {m : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m)
    (hpΔ : laplacianPoly p = 0) :
    ∀ d, d < m → ∀ F : MvPolynomial (Fin n) ℝ, F.IsHomogeneous d → EG n (p * F) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd F hF
  have hlap := D_EG_lap p F hp hpΔ hF
  have hz : EG n (p * laplacianPoly F) = 0 := by
    by_cases h2 : d < 2
    · rw [alg_lap_lt_two F hF h2, mul_zero, D_EG_zero]
    · exact ih (d - 2) (by omega) (by omega) _ (alg_lap_hom F hF)
  rw [hz] at hlap
  have hne : (d : ℝ) - m ≠ 0 := by
    have : (d : ℝ) < m := by exact_mod_cast hd
    linarith
  rcases mul_eq_zero.1 hlap.symm with h | h
  · exact absurd h hne
  · exact h

lemma D_EG_r_pow_mul {d : ℕ} (G : MvPolynomial (Fin n) ℝ) (hG : G.IsHomogeneous d) (j : ℕ) :
    ∃ c : ℝ, EG n (alg_r n ^ j * G) = c * EG n G := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(n + (2 * j + d)) * c, ?_⟩
    rw [pow_succ', mul_assoc, D_EG_r_mul _ ((alg_r_pow_hom n j).mul hG), hc]
    push_cast; ring

lemma D_vanish_r {m d : ℕ} (p F : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m)
    (hpΔ : laplacianPoly p = 0) (hF : F.IsHomogeneous d) (hd : d < m) (j : ℕ) :
    EG n (alg_r n ^ j * (p * F)) = 0 := by
  obtain ⟨c, hc⟩ := D_EG_r_pow_mul (p * F) (hp.mul hF) j
  rw [hc, D_vanish p hp hpΔ d hd F hF, mul_zero]

lemma D_lin_pow_hom (b : Vec n) (j : ℕ) : (D_lin b ^ j).IsHomogeneous j := by
  simpa using (D_lin_hom b).pow j

/-- `E[p ⟨b,X⟩^m] = m! p(b)` for `p` harmonic homogeneous of degree `m`. -/
lemma D_T1 (m : ℕ) : ∀ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous m → laplacianPoly p = 0 →
    ∀ b : Vec n, EG n (p * D_lin b ^ m) = m.factorial * evv p b := by
  induction m with
  | zero =>
    intro p hp _ b
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, pow_zero, mul_one, D_EG_C, D_evv_C]
    simp
  | succ m ih =>
    intro p hp hpΔ b
    have e : p * D_lin b ^ (m + 1) = D_lin b * (p * D_lin b ^ m) := by ring
    rw [e, D_stein_lin, D_dir_mul, D_EG_add]
    have h1 : EG n (D_dir b p * D_lin b ^ m) = m.factorial * evv (D_dir b p) b :=
      ih _ (by simpa using D_dir_hom b p hp) (by rw [D_lap_dir, hpΔ, D_dir_zero]) b
    have h2 : EG n (p * D_dir b (D_lin b ^ m)) = 0 := by
      rcases m with _ | m
      · rw [pow_zero, D_dir_one, mul_zero, D_EG_zero]
      · rw [D_dir_pow, D_dir_lin]
        have e2 : p * (((m + 1 : ℕ) : MvPolynomial (Fin n) ℝ) * D_lin b ^ (m + 1 - 1) *
            C (inner ℝ b b)) = C (((m + 1 : ℕ) : ℝ) * inner ℝ b b) * (p * D_lin b ^ m) := by
          rw [map_mul, map_natCast, Nat.add_sub_cancel]; ring
        rw [e2, D_EG_C_mul, D_vanish p hp hpΔ m (by omega) _ (D_lin_pow_hom b m), mul_zero]
    rw [h1, h2, D_evv_dir_self b p hp, Nat.factorial_succ]
    push_cast; ring

lemma D_EG_lin_pow (c : Vec n) (k : ℕ) :
    EG n (D_lin c ^ (2 * k)) = (∏ i ∈ Finset.range k, (2 * i + 1 : ℝ)) * (inner ℝ c c) ^ k := by
  induction k with
  | zero => simp [D_EG_one]
  | succ k ih =>
    have e : D_lin c ^ (2 * (k + 1)) = D_lin c * D_lin c ^ (2 * k + 1) := by ring
    rw [e, D_stein_lin, D_dir_pow, D_dir_lin]
    have e2 : ((2 * k + 1 : ℕ) : MvPolynomial (Fin n) ℝ) * D_lin c ^ (2 * k + 1 - 1) *
        C (inner ℝ c c) = C (((2 * k + 1 : ℕ) : ℝ) * inner ℝ c c) * D_lin c ^ (2 * k) := by
      rw [map_mul, map_natCast, Nat.add_sub_cancel]; ring
    rw [e2, D_EG_C_mul, ih, Finset.prod_range_succ]
    push_cast; ring

lemma D_fact_eq (k : ℕ) : ((2 * k).factorial : ℝ) =
    2 ^ k * k.factorial * ∏ i ∈ Finset.range k, (2 * i + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [ih]; ring


/-! ### Projection formula -/

lemma D_inner_sum (u v : Vec n) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

lemma D_proj_formula (P : Vec n →L[ℝ] Vec n)
    (hP : ∀ u v : Vec n, inner ℝ (P u) v = inner ℝ u (P v))
    {k : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous (2 * k))
    (hpΔ : laplacianPoly p = 0) :
    ∫ w, evv p (P w) ∂(gaussVec n) =
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∫ g, evv p g * ‖P g‖ ^ (2 * k) ∂(gaussVec n) := by
  set A := ∏ i ∈ Finset.range k, (2 * i + 1 : ℝ) with hAdef
  have hA : 0 < A := Finset.prod_pos fun i _ => by positivity
  have hfac : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 : ∀ w, evv p (P w) = ((2 * k).factorial : ℝ)⁻¹ *
      ∫ g, evv p g * (inner ℝ (P w) g) ^ (2 * k) ∂(gaussVec n) := by
    intro w
    have := D_T1 (2 * k) p hp hpΔ (P w)
    unfold EG at this
    simp_rw [D_evv_mul, D_evv_pow, D_evv_lin] at this
    rw [this]
    field_simp
  have hint : Integrable (Function.uncurry fun w g => evv p g * (inner ℝ (P w) g) ^ (2 * k))
      ((gaussVec n).prod (gaussVec n)) := by
    have hg : D_AM ((gaussVec n).prod (gaussVec n)) (fun z : Vec n × Vec n => evv p z.2) :=
      (D_AM_evv p).comp (measurePreserving_snd)
    have hin : D_AM ((gaussVec n).prod (gaussVec n))
        (fun z : Vec n × Vec n => ∑ i, (P z.1) i * z.2 i) :=
      D_AM.sum _ fun i _ =>
        ((D_AM_dual ((EuclideanSpace.proj i).comp P)).comp measurePreserving_fst).mul
          ((D_AM_coord i).comp measurePreserving_snd)
    have := (hg.mul (hin.pow (2 * k))).integrable
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry, D_inner_sum]
  have h2 := integral_integral_swap hint
  have h3 : ∀ g, ∫ w, evv p g * (inner ℝ (P w) g) ^ (2 * k) ∂(gaussVec n) =
      A * (evv p g * ‖P g‖ ^ (2 * k)) := by
    intro g
    rw [integral_const_mul]
    have := D_EG_lin_pow (P g) k
    unfold EG at this
    simp_rw [D_evv_pow, D_evv_lin] at this
    have e : ∀ w, inner ℝ (P w) g = inner ℝ (P g) w := fun w => by
      rw [hP, real_inner_comm]
    simp_rw [e, this, real_inner_self_eq_norm_sq, ← pow_mul]
    ring
  calc ∫ w, evv p (P w) ∂(gaussVec n)
      = ∫ w, ((2 * k).factorial : ℝ)⁻¹ *
          ∫ g, evv p g * (inner ℝ (P w) g) ^ (2 * k) ∂(gaussVec n) ∂(gaussVec n) := by
        simp_rw [← h1]
    _ = ((2 * k).factorial : ℝ)⁻¹ * ∫ g, A * (evv p g * ‖P g‖ ^ (2 * k)) ∂(gaussVec n) := by
        rw [integral_const_mul, h2]
        simp_rw [h3]
    _ = ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∫ g, evv p g * ‖P g‖ ^ (2 * k) ∂(gaussVec n) := by
        rw [integral_const_mul, D_fact_eq, ← hAdef]
        field_simp

lemma D_norm_proj_sq (V : Submodule ℝ (Vec n)) (g : Vec n) :
    ‖V.starProjection g‖ ^ 2 = inner ℝ g (V.starProjection g) := by
  rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V g)]

lemma D_expand {k : ℕ} (p A : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous (2 * k))
    (hpΔ : laplacianPoly p = 0) (hA : A.IsHomogeneous 2) :
    EG n (p * (A + alg_r n) ^ k) = EG n (p * A ^ k) := by
  rw [add_pow, Finset.sum_range_succ, mul_add, D_EG_add, Finset.mul_sum, D_EG_sum]
  have hz : ∀ m ∈ Finset.range k,
      EG n (p * (A ^ m * alg_r n ^ (k - m) * ((k.choose m : ℕ) : MvPolynomial (Fin n) ℝ))) = 0 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    have e : p * (A ^ m * alg_r n ^ (k - m) * ((k.choose m : ℕ) : MvPolynomial (Fin n) ℝ)) =
        alg_r n ^ (k - m) * (p * (C ((k.choose m : ℕ) : ℝ) * A ^ m)) := by
      rw [map_natCast]; ring
    rw [e]
    have hF : (C ((k.choose m : ℕ) : ℝ) * A ^ m).IsHomogeneous (2 * m) := by
      simpa [mul_comm] using
        MvPolynomial.IsHomogeneous.mul (isHomogeneous_C (Fin n) ((k.choose m : ℕ) : ℝ))
          (hA.pow m)
    exact D_vanish_r p _ hp hpΔ hF (by omega) _
  rw [Finset.sum_eq_zero hz, zero_add]
  simp

/-! ### Main statements -/

theorem EG_SR_vanish (H : Submodule ℝ (Vec n)) {k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) (i : ℕ) (hi1 : 1 ≤ i)
    (hik : i ≤ k) : EG n (p * SPoly H ^ (k - i) * alg_r n ^ i) = 0 := by
  have e : p * SPoly H ^ (k - i) * alg_r n ^ i = alg_r n ^ i * (p * SPoly H ^ (k - i)) := by ring
  rw [e]
  have hF : (SPoly H ^ (k - i)).IsHomogeneous (2 * (k - i)) := by
    simpa [mul_comm] using (SPoly_hom H).pow (k - i)
  exact D_vanish_r p _ hp hpΔ hF (by omega) i

theorem gauss_H (H : Submodule ℝ (Vec n)) {k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) :
    ∫ g, evv p (H.starProjection g) ∂(gaussVec n) =
      ((4 : ℝ) ^ k * k.factorial)⁻¹ * EG n (p * SPoly H ^ k) := by
  rw [D_proj_formula H.starProjection (fun u v => Submodule.inner_starProjection_left_eq_right H u v)
    p hp hpΔ]
  have hnorm : ∀ g, ‖H.starProjection g‖ ^ (2 * k) =
      (1 / 2 : ℝ) ^ k * evv ((SPoly H + alg_r n) ^ k) g := by
    intro g
    have h1 : ‖H.starProjection g‖ ^ 2 = (reflForm n H g + ‖g‖ ^ 2) / 2 := by
      rw [D_norm_proj_sq, reflForm, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    rw [pow_mul, h1, D_evv_pow, D_evv_add, evv_SPoly, D_evv_r, ← mul_pow]
    ring
  simp_rw [hnorm]
  have h2 : ∫ g, evv p g * ((1 / 2 : ℝ) ^ k * evv ((SPoly H + alg_r n) ^ k) g) ∂(gaussVec n) =
      (1 / 2 : ℝ) ^ k * EG n (p * (SPoly H + alg_r n) ^ k) := by
    unfold EG
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [D_evv_mul]
    ring
  rw [h2, D_expand p (SPoly H) hp hpΔ (SPoly_hom H)]
  rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num,
    show ((1 : ℝ) / 2) ^ k = ((2 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
  field_simp

theorem gauss_hyp (x : Vec n) (hx : ‖x‖ = 1) {k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) :
    ∫ g, evv p ((ℝ ∙ x)ᗮ.starProjection g) ∂(gaussVec n) =
      (-1) ^ k * (((2 * k).factorial : ℝ) / (2 ^ k * k.factorial)) * evv p x := by
  rw [D_proj_formula (ℝ ∙ x)ᗮ.starProjection
    (fun u v => Submodule.inner_starProjection_left_eq_right (ℝ ∙ x)ᗮ u v) p hp hpΔ]
  have hnorm : ∀ g, ‖(ℝ ∙ x)ᗮ.starProjection g‖ ^ (2 * k) =
      evv ((-(D_lin x ^ 2) + alg_r n) ^ k) g := by
    intro g
    have h1 : ‖(ℝ ∙ x)ᗮ.starProjection g‖ ^ 2 = ‖g‖ ^ 2 - (inner ℝ x g) ^ 2 := by
      rw [D_norm_proj_sq, Submodule.starProjection_orthogonal', ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, Submodule.starProjection_singleton, hx, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g x]
      simp
      ring
    rw [pow_mul, h1, D_evv_pow, D_evv_add, D_evv_r]
    simp only [evv, map_neg, map_pow]
    rw [← evv, D_evv_lin]
    ring
  simp_rw [hnorm]
  have hA : (-(D_lin x ^ 2)).IsHomogeneous 2 := by
    simpa using ((D_lin_hom x).pow 2).neg
  have h2 : ∫ g, evv p g * evv ((-(D_lin x ^ 2) + alg_r n) ^ k) g ∂(gaussVec n) =
      (-1) ^ k * ((2 * k).factorial * evv p x) := by
    have e0 : ∫ g, evv p g * evv ((-(D_lin x ^ 2) + alg_r n) ^ k) g ∂(gaussVec n) =
        EG n (p * (-(D_lin x ^ 2) + alg_r n) ^ k) := by
      unfold EG; simp_rw [D_evv_mul]
    have e : p * (-(D_lin x ^ 2)) ^ k = C ((-1 : ℝ) ^ k) * (p * D_lin x ^ (2 * k)) := by
      rw [neg_pow, map_pow, map_neg, map_one, pow_mul]; ring
    rw [e0, D_expand p _ hp hpΔ hA, e, D_EG_C_mul, D_T1 (2 * k) p hp hpΔ x]
  rw [h2]
  field_simp


lemma D_evv_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) (y : Vec n) :
    evv (∑ i ∈ s, f i) y = ∑ i ∈ s, evv (f i) y := by simp [evv]

lemma D_dir_sum (b : Vec n) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    D_dir b (∑ j ∈ s, f j) = ∑ j ∈ s, D_dir b (f j) := by
  unfold D_dir
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma D_trace_proj (V : Submodule ℝ (Vec n)) :
    ∑ i, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (V.starProjection (EuclideanSpace.single i 1))
      = (Module.finrank ℝ V : ℝ) := by
  have h1 := LinearMap.trace_eq_sum_inner (V.starProjection : Vec n →ₗ[ℝ] Vec n)
    (EuclideanSpace.basisFun (Fin n) ℝ)
  have hproj : LinearMap.IsProj V (V.starProjection : Vec n →ₗ[ℝ] Vec n) :=
    ⟨fun x => Submodule.starProjection_apply_mem V x,
      fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [hproj.trace] at h1
  rw [h1]
  simp [EuclideanSpace.basisFun_apply]

theorem moment_proj (V : Submodule ℝ (Vec n)) (k : ℕ) :
    ∫ g, ‖V.starProjection g‖ ^ (2 * k) ∂(gaussVec n) =
      ∏ i ∈ Finset.range k, ((Module.finrank ℝ V : ℝ) + 2 * i) := by
  set P := V.starProjection with hPdef
  set c : Fin n → Vec n := fun i => P (EuclideanSpace.single i 1) with hc
  set U : MvPolynomial (Fin n) ℝ := ∑ i, D_lin (c i) ^ 2 with hU
  have hsa : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v) := fun u v =>
    Submodule.inner_starProjection_left_eq_right V u v
  have hidem : ∀ u, P (P u) = P u := fun u =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V u)
  have hci : ∀ i v, inner ℝ (c i) v = P v i := by
    intro i v
    simp only [hc]
    rw [hsa, EuclideanSpace.inner_single_left]
    simp
  have hPc : ∀ i, P (c i) = c i := fun i => hidem _
  have hevvU : ∀ g, evv U g = ‖P g‖ ^ 2 := by
    intro g
    rw [EuclideanSpace.real_norm_sq_eq, hU, D_evv_sum]
    simp_rw [D_evv_pow, D_evv_lin, hci]
  have hkey : ∀ i v, ∑ j, inner ℝ (c j) v * inner ℝ (c i) (c j) = inner ℝ (c i) v := by
    intro i v
    have e1 : ∀ j, inner ℝ (c i) (c j) = c i j := fun j => by
      rw [real_inner_comm, hci, hPc]
    have e2 : ∀ j, inner ℝ (c j) v * inner ℝ (c i) (c j) = c i j * P v j := fun j => by
      rw [hci j v, e1]; ring
    rw [Finset.sum_congr rfl fun j _ => e2 j, ← D_inner_sum, ← hsa, hPc]
  have htr : ∑ i, inner ℝ (c i) (c i) = (Module.finrank ℝ V : ℝ) := by
    rw [← D_trace_proj V]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hci, hPc, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_one, one_mul]
    rfl
  -- the polynomial identity
  have hdirU : ∀ i, D_dir (c i) U = ∑ j, 2 * D_lin (c j) * C (inner ℝ (c i) (c j)) := by
    intro i
    rw [hU, D_dir_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_dir_pow, D_dir_lin]
    norm_num
  have hpoly : ∑ i, D_lin (c i) * D_dir (c i) U = 2 * U := by
    apply MvPolynomial.funext
    intro y
    have hev : ∀ q : MvPolynomial (Fin n) ℝ, eval y q = evv q (WithLp.toLp 2 y) := fun q => rfl
    rw [hev, hev]
    set v : Vec n := WithLp.toLp 2 y
    simp_rw [hdirU]
    have h2 : evv (2 : MvPolynomial (Fin n) ℝ) v = 2 := by simp [evv]
    simp only [D_evv_sum, D_evv_mul, D_evv_lin, D_evv_C, h2, hU, D_evv_pow]
    have h3 : ∀ i, ∑ j, 2 * inner ℝ (c j) v * inner ℝ (c i) (c j) = 2 * inner ℝ (c i) v := by
      intro i
      rw [← hkey i v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h3]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hUmul : ∀ W, U * W = ∑ i, D_lin (c i) * (D_lin (c i) * W) := fun W => by
    rw [hU, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrec : ∀ k : ℕ, EG n (U ^ (k + 1)) = ((Module.finrank ℝ V : ℝ) + 2 * k) * EG n (U ^ k) := by
    intro k
    rw [pow_succ', hUmul, D_EG_sum]
    simp_rw [D_stein_lin, D_dir_mul, D_dir_lin, D_EG_add, D_EG_C_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htr, ← D_EG_sum]
    have e : ∑ i, D_lin (c i) * D_dir (c i) (U ^ k) =
        C (2 * (k : ℝ)) * U ^ k := by
      simp_rw [D_dir_pow]
      have : ∑ i, D_lin (c i) * ((k : MvPolynomial (Fin n) ℝ) * U ^ (k - 1) * D_dir (c i) U) =
          (k : MvPolynomial (Fin n) ℝ) * U ^ (k - 1) * ∑ i, D_lin (c i) * D_dir (c i) U := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hpoly]
      rcases k with _ | k
      · simp
      · rw [map_mul, map_natCast, Nat.add_sub_cancel, pow_succ]
        rw [show (C (2 : ℝ) : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]
        push_cast
        ring
    rw [e, D_EG_C_mul]
    ring
  have hmom : ∀ k : ℕ, EG n (U ^ k) = ∏ i ∈ Finset.range k, ((Module.finrank ℝ V : ℝ) + 2 * i) := by
    intro k
    induction k with
    | zero => simp [D_EG_one]
    | succ k ih => rw [hrec, ih, Finset.prod_range_succ]; ring
  rw [← hmom k]
  unfold EG
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [D_evv_pow, hevvU, ← pow_mul]

end VSPSqrt.SpecAux
namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Part E: polar decomposition (agent E) -/

section PartE
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

/-- direction map `y ↦ y/|y|` (`0` at `0`) -/
noncomputable def E_dir {d : ℕ} (y : Vec d) : Vec d := ‖y‖⁻¹ • y

lemma E_measurable_dir {d : ℕ} : Measurable (E_dir (d := d)) :=
  measurable_id.norm.inv.smul measurable_id

lemma E_dir_map {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) (y : Vec d) : U (E_dir y) = E_dir (U y) := by
  simp [E_dir]

lemma E_norm_dir {d : ℕ} (y : Vec d) (hy : y ≠ 0) : ‖E_dir y‖ = 1 := by
  rw [E_dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma E_norm_dir_le {d : ℕ} (y : Vec d) : ‖E_dir y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [E_dir, hy]
  · rw [E_norm_dir y hy]

lemma E_ae_ne_zero {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ g ∂(gaussVec d), g ≠ 0 := by
  have h := gaussVec_submodule_eq_zero (n := d) ⊥ (mix_top_ne_bot hd).symm
  rw [ae_iff]
  simpa using h

lemma E_hom_pt {d : ℕ} (h : Vec d → ℝ) (m : ℕ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ y, h (c • y) = c ^ m * h y) (g : Vec d) :
    h g = ‖g‖ ^ m * h (E_dir g) := by
  by_cases hg : g = 0
  · subst hg
    simp only [E_dir, norm_zero, inv_zero, smul_zero]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · have h2 := hhom 2 (by norm_num) 0
      rw [smul_zero] at h2
      have h3 : (h 0) * (2 ^ m - 1) = 0 := by linarith
      have h4 : (2 : ℝ) ^ m - 1 ≠ 0 := by
        have : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      have h5 : h 0 = 0 := by
        rcases mul_eq_zero.mp h3 with h6 | h6
        · exact h6
        · exact absurd h6 h4
      rw [h5, mul_zero]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have : g = ‖g‖ • E_dir g := by
      rw [E_dir, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    conv_lhs => rw [this]
    exact hhom _ hpos _

lemma E_integrable_pow {d : ℕ} (m : ℕ) : Integrable (fun g : Vec d => ‖g‖ ^ m) (gaussVec d) := by
  unfold gaussVec
  exact (IsGaussian.memLp_id (stdGaussian (Vec d)) m (by simp)).integrable_norm_pow'

lemma E_moment_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : 0 < ∫ g : Vec d, ‖g‖ ^ m ∂(gaussVec d) := by
  rw [integral_pos_iff_support_of_nonneg (fun g => by positivity) (E_integrable_pow m)]
  have hsub : {g : Vec d | g ≠ 0} ⊆ Function.support (fun g : Vec d => ‖g‖ ^ m) := by
    intro g hg
    simp only [Function.mem_support]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have h1 : gaussVec d {g : Vec d | g ≠ 0} = 1 := by
    have h0 := gaussVec_submodule_eq_zero (n := d) ⊥ (mix_top_ne_bot hd).symm
    rw [Submodule.bot_coe] at h0
    have : {g : Vec d | g ≠ 0} = ({0} : Set (Vec d))ᶜ := by ext; simp
    rw [this, prob_compl_eq_one_sub (measurableSet_singleton 0), h0, tsub_zero]
  rw [h1]; exact one_pos

lemma E_withDensity_inv {d : ℕ} (ρ : Vec d → ℝ≥0∞) (hρ : Measurable ρ)
    (hρU : ∀ (U : Vec d ≃ₗᵢ[ℝ] Vec d) y, ρ (U y) = ρ y) (U : Vec d ≃ₗᵢ[ℝ] Vec d) :
    ((gaussVec d).withDensity ρ).map U = (gaussVec d).withDensity ρ := by
  ext s hs
  have hUm : Measurable U := U.continuous.measurable
  rw [Measure.map_apply hUm hs, withDensity_apply _ (hUm hs), withDensity_apply _ hs]
  conv_rhs => rw [← mix_gauss_map U]
  rw [setLIntegral_map hs hρ hUm]
  simp only [hρU]

lemma E_polar_top {d : ℕ} (hd : 1 ≤ d) (h : Vec d → ℝ) (hh : Continuous h) (m : ℕ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ y, h (c • y) = c ^ m * h y) :
    ∫ g, h g ∂(gaussVec d) =
      (∫ g, ‖g‖ ^ m ∂(gaussVec d)) * ∫ g, h (E_dir g) ∂(gaussVec d) := by
  set M := ∫ g, ‖g‖ ^ m ∂(gaussVec d) with hMdef
  have hM : 0 < M := E_moment_pos hd m
  set ρ : Vec d → ℝ≥0∞ := fun g => ENNReal.ofReal (‖g‖ ^ m / M) with hρdef
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((measurable_norm.pow_const m).div_const M)
  have hρU : ∀ (U : Vec d ≃ₗᵢ[ℝ] Vec d) y, ρ (U y) = ρ y := by
    intro U y; simp [hρdef]
  set μw := (gaussVec d).withDensity ρ with hμw
  have : IsProbabilityMeasure μw := by
    constructor
    rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hρdef,
      ← ofReal_integral_eq_lintegral_ofReal ((E_integrable_pow m).div_const M)
        (ae_of_all _ (fun g => by positivity)),
      integral_div, ← hMdef, div_self hM.ne', ENNReal.ofReal_one]
  set ν := μw.map E_dir with hν
  set ν0 := (gaussVec d).map E_dir with hν0
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map E_measurable_dir.aemeasurable
  have : IsProbabilityMeasure ν0 := Measure.isProbabilityMeasure_map E_measurable_dir.aemeasurable
  have hsph : MeasurableSet {x : Vec d | ‖x‖ = 1} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have hae0 : ∀ᵐ g ∂(gaussVec d), ‖E_dir g‖ = 1 := by
    filter_upwards [E_ae_ne_zero hd] with g hg using E_norm_dir g hg
  have hinv : ∀ (μ : Measure (Vec d)), (∀ U : Vec d ≃ₗᵢ[ℝ] Vec d, μ.map U = μ) →
      ∀ U : Vec d ≃ₗᵢ[ℝ] Vec d, (μ.map E_dir).map U = μ.map E_dir := by
    intro μ hμ U
    have hUm : Measurable U := U.continuous.measurable
    rw [Measure.map_map hUm E_measurable_dir]
    have : (U ∘ E_dir) = E_dir ∘ U := by funext y; exact E_dir_map U y
    rw [this, ← Measure.map_map E_measurable_dir hUm, hμ U]
  have heq : ν0 = ν := by
    apply mix_unique (n := d) ν0 ν
    · exact hinv _ mix_gauss_map
    · exact hinv _ (E_withDensity_inv ρ hρm hρU)
    · rw [hν0, ae_map_iff E_measurable_dir.aemeasurable hsph]; exact hae0
    · rw [hν, ae_map_iff E_measurable_dir.aemeasurable hsph]
      exact (withDensity_absolutelyContinuous _ _).ae_le hae0
  have h1 : ∫ g, h (E_dir g) ∂(gaussVec d) = ∫ g, (‖g‖ ^ m / M) * h (E_dir g) ∂(gaussVec d) := by
    have e1 : ∫ g, h (E_dir g) ∂(gaussVec d) = ∫ x, h x ∂ν0 := by
      rw [hν0, integral_map E_measurable_dir.aemeasurable hh.aestronglyMeasurable]
    have e2 : ∫ x, h x ∂ν = ∫ g, h (E_dir g) ∂μw := by
      rw [hν, integral_map E_measurable_dir.aemeasurable hh.aestronglyMeasurable]
    rw [e1, heq, e2, hμw, integral_withDensity_eq_integral_toReal_smul hρm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    congr 1; funext g
    rw [hρdef, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [h1, ← integral_const_mul]
  congr 1; funext g
  rw [E_hom_pt h m hhom g]
  field_simp

/-- isometric embedding `Vec (finrank V) → Vec n` onto `V` -/
noncomputable def E_J (V : Submodule ℝ (Vec n)) : Vec (Module.finrank ℝ V) →ₗᵢ[ℝ] Vec n :=
  V.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ V).repr.symm.toLinearIsometry

/-- its adjoint -/
noncomputable def E_K (V : Submodule ℝ (Vec n)) (t : Vec n) : Vec (Module.finrank ℝ V) :=
  (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto t)

lemma E_J_apply (V : Submodule ℝ (Vec n)) (y : Vec (Module.finrank ℝ V)) :
    E_J V y = (((stdOrthonormalBasis ℝ V).repr.symm y : V) : Vec n) := rfl

lemma E_inner_J (V : Submodule ℝ (Vec n)) (y : Vec (Module.finrank ℝ V)) (t : Vec n) :
    inner ℝ (E_J V y) t = inner ℝ y (E_K V t) := by
  rw [E_J_apply, E_K, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← (stdOrthonormalBasis ℝ V).repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

lemma E_norm_K (V : Submodule ℝ (Vec n)) (t : Vec n) : ‖E_K V t‖ = ‖V.starProjection t‖ := by
  rw [E_K, LinearIsometryEquiv.norm_map, Submodule.starProjection_apply]
  rfl

lemma E_law (V : Submodule ℝ (Vec n)) :
    (gaussVec n).map V.starProjection = (gaussVec (Module.finrank ℝ V)).map (E_J V) := by
  have hP : Measurable V.starProjection := V.starProjection.continuous.measurable
  have hJ : Measurable (E_J V) := (E_J V).continuous.measurable
  have := Measure.isProbabilityMeasure_map (μ := gaussVec n) hP.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := gaussVec (Module.finrank ℝ V)) hJ.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply, integral_map hP.aemeasurable (by fun_prop),
    integral_map hJ.aemeasurable (by fun_prop)]
  have e1 : ∫ x, cexp ((inner ℝ (V.starProjection x) t : ℝ) * I) ∂(gaussVec n) =
      charFun (gaussVec n) (V.starProjection t) := by
    rw [charFun_apply]; congr 1; funext x; rw [Submodule.inner_starProjection_left_eq_right]
  have e2 : ∫ x, cexp ((inner ℝ (E_J V x) t : ℝ) * I) ∂(gaussVec (Module.finrank ℝ V)) =
      charFun (gaussVec (Module.finrank ℝ V)) (E_K V t) := by
    rw [charFun_apply]; congr 1; funext x; rw [E_inner_J]
  rw [e1, e2]
  unfold gaussVec
  rw [charFun_stdGaussian, charFun_stdGaussian, E_norm_K]

lemma E_transfer (V : Submodule ℝ (Vec n)) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ g, F (V.starProjection g) ∂(gaussVec n) =
      ∫ y, F (E_J V y) ∂(gaussVec (Module.finrank ℝ V)) := by
  have hP : Measurable V.starProjection := V.starProjection.continuous.measurable
  have hJ : Measurable (E_J V) := (E_J V).continuous.measurable
  rw [← integral_map hP.aemeasurable hF.aestronglyMeasurable, E_law V,
    integral_map hJ.aemeasurable hF.aestronglyMeasurable]

theorem T2_sub (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) (f : Vec n → ℝ) (hf : Continuous f)
    (m : ℕ) (hhom : ∀ c : ℝ, 0 < c → ∀ y, f (c • y) = c ^ m * f y) :
    ∫ g, f (V.starProjection g) ∂(gaussVec n) =
      (∫ g, ‖V.starProjection g‖ ^ m ∂(gaussVec n)) * ∫ x, f x ∂(sphereLaw n V) := by
  have hd : 1 ≤ Module.finrank ℝ V :=
    Nat.pos_of_ne_zero (fun h => hV (Submodule.finrank_eq_zero.mp h))
  have hJc : Continuous (E_J V) := (E_J V).continuous
  rw [E_transfer V f hf.measurable, E_transfer V (fun y => ‖y‖ ^ m) (measurable_norm.pow_const m),
    integral_sphereLaw' V f hf.measurable]
  have hS : Measurable (fun y : Vec n =>
      (Sphere n : Set (Vec n)).indicator f (‖y‖⁻¹ • y)) :=
    (hf.measurable.indicator measurableSet_sphere).comp (measurable_id.norm.inv.smul measurable_id)
  have e3 : ∫ g, (Sphere n : Set (Vec n)).indicator f (phi V.starProjection g) ∂(gaussVec n) =
      ∫ y, f (E_J V (E_dir y)) ∂(gaussVec (Module.finrank ℝ V)) := by
    rw [show (fun g => (Sphere n : Set (Vec n)).indicator f (phi V.starProjection g)) =
      fun g => (fun y : Vec n => (Sphere n : Set (Vec n)).indicator f (‖y‖⁻¹ • y))
        (V.starProjection g) from rfl, E_transfer V _ hS]
    refine integral_congr_ae ?_
    filter_upwards [E_ae_ne_zero hd] with y hy
    have h1 : ‖E_J V y‖⁻¹ • E_J V y = E_J V (E_dir y) := by
      rw [E_dir, LinearIsometry.map_smul, LinearIsometry.norm_map]
    have h2 : E_J V (E_dir y) ∈ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map, E_norm_dir y hy]
    simp only [h1, Set.indicator_of_mem h2]
  rw [e3]
  simp only [LinearIsometry.norm_map]
  exact E_polar_top hd (fun y => f (E_J V y)) (hf.comp hJc) m
    (fun c hc y => by simp only [LinearIsometry.map_smul]; exact hhom c hc _)

end PartE

end VSPSqrt.SpecAux

namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Hyperplane sections (main) -/

lemma Hy_continuous_evv (p : MvPolynomial (Fin n) ℝ) : Continuous (evv p) := by
  unfold evv
  exact (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => (EuclideanSpace.proj i).continuous)

lemma Hy_hom (m : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous m) :
    ∀ c : ℝ, 0 < c → ∀ y, evv p (c • y) = c ^ m * evv p y :=
  fun c _ y => evv_smul_hom p hp c y

lemma Hy_fact (k : ℕ) :
    ((2 * k).factorial : ℝ) / (2 ^ k * k.factorial) =
      ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hk2 : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
    ring

lemma Hy_aCoef (n k : ℕ) (hn : 2 ≤ n) :
    ((2 * k).factorial : ℝ) / (2 ^ k * k.factorial) /
        ∏ i ∈ Finset.range k, (((n - 1 : ℕ) : ℝ) + 2 * i) = aCoef n k := by
  rw [Hy_fact, A_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ i := by positivity
  field_simp
  ring

lemma Hy_finrank (hn : 2 ≤ n) (x : Vec n) (hx : ‖x‖ = 1) :
    Module.finrank ℝ (ℝ ∙ x)ᗮ = n - 1 := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  rw [finrank_span_singleton hx0, finrank_vec] at h1
  omega

theorem hyp_section (hn : 2 ≤ n) {k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) (x : Vec n) (hx : ‖x‖ = 1) :
    ∫ y, ev p y ∂(sphereLaw n (ℝ ∙ x)ᗮ) = (-1) ^ k * aCoef n k * evv p x := by
  set V := (ℝ ∙ x)ᗮ with hVdef
  have hfr : Module.finrank ℝ V = n - 1 := Hy_finrank hn x hx
  have hV : V ≠ ⊥ := by
    intro h
    have : Module.finrank ℝ V = 0 := by rw [h, finrank_bot]
    omega
  have hT := T2_sub V hV (evv p) (Hy_continuous_evv p) (2 * k) (Hy_hom _ p hp)
  rw [gauss_hyp x hx p hp hpΔ, moment_proj V k, hfr] at hT
  have hM : 0 < ∏ i ∈ Finset.range k, (((n - 1 : ℕ) : ℝ) + 2 * i) :=
    Finset.prod_pos fun i _ => by
      have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      positivity
  have hcoe : ∫ y, ev p y ∂(sphereLaw n V) = ∫ y, evv p (y : Vec n) ∂(sphereLaw n V) := rfl
  rw [hcoe, ← Hy_aCoef n k hn]
  have hT' : ∫ y, evv p (y : Vec n) ∂(sphereLaw n V) =
      (-1) ^ k * (((2 * k).factorial : ℝ) / (2 ^ k * k.factorial)) * evv p x /
        ∏ i ∈ Finset.range k, (((n - 1 : ℕ) : ℝ) + 2 * i) := by
    rw [hT]; field_simp
  rw [hT']
  ring

end VSPSqrt.SpecAux
namespace VSPSqrt.SpecAux

variable {n : ℕ}

open MeasureTheory

/-! ### Part F: the cross formula via Haar averaging (agent F) -/

/-- the star (adjoint) is continuous on operators -/
instance F_cstar : ContinuousStar (Vec n →L[ℝ] Vec n) :=
  ⟨by
    have : (star : (Vec n →L[ℝ] Vec n) → (Vec n →L[ℝ] Vec n)) =
        fun A => ContinuousLinearMap.adjoint A := by
      funext A; exact ContinuousLinearMap.star_eq_adjoint A
    rw [this]; exact (ContinuousLinearMap.adjoint).continuous⟩

/-- the orthogonal group `O(n)` -/
abbrev F_G (n : ℕ) := ↥(unitary (Vec n →L[ℝ] Vec n))

instance F_compact : CompactSpace (F_G n) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun u hu => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul, u.norm_map_of_mem_unitary hu]

/-- a right-invariant Haar probability measure on `O(n)` -/
noncomputable def F_rho (n : ℕ) : Measure (F_G n) := (Measure.haarMeasure ⊤).inv

instance F_rho_prob : IsProbabilityMeasure (F_rho n) := by
  constructor
  rw [F_rho, Measure.inv_apply, Set.inv_univ]
  have := Measure.haarMeasure_self (G := F_G n) (K₀ := ⊤)
  simpa using this

instance F_rho_right : (F_rho n).IsMulRightInvariant := by
  unfold F_rho; infer_instance

@[fun_prop]
lemma F_cont_evv (q : MvPolynomial (Fin n) ℝ) : Continuous (evv q) :=
  (MvPolynomial.continuous_eval q).comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)

@[fun_prop]
lemma F_cont_app {α : Type} [TopologicalSpace α] {f : α → F_G n} {g : α → Vec n}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => ((f a : F_G n) : Vec n →L[ℝ] Vec n) (g a)) :=
  (continuous_subtype_val.comp hf).clm_apply hg

lemma F_norm (u : F_G n) (x : Vec n) : ‖(u : Vec n →L[ℝ] Vec n) x‖ = ‖x‖ :=
  Unitary.norm_map u x

lemma F_int_cont {α : Type} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

lemma F_rinv (R : Vec n ≃ₗᵢ[ℝ] Vec n) (f : (Vec n → Vec n) → ℝ) :
    ∫ u : F_G n, f (fun z => (u : Vec n →L[ℝ] Vec n) (R z)) ∂(F_rho n) =
      ∫ u : F_G n, f (fun z => (u : Vec n →L[ℝ] Vec n) z) ∂(F_rho n) := by
  have := integral_mul_right_eq_self (μ := F_rho n)
    (fun u : F_G n => f (fun z => (u : Vec n →L[ℝ] Vec n) z)) (Unitary.linearIsometryEquiv.symm R)
  rw [← this]
  rfl

lemma F_refl2 (x y x' y' : Vec n) (hx : ‖x'‖ = ‖x‖) (hy : ‖y'‖ = ‖y‖)
    (hxy : inner ℝ x y = 0) (hxy' : inner ℝ x' y' = 0) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, R x' = x ∧ R y' = y := by
  set R1 : Vec n ≃ₗᵢ[ℝ] Vec n := Submodule.reflection (ℝ ∙ (x' - x))ᗮ with hR1
  have h1 : R1 x' = x := Submodule.reflection_sub hx
  set y1 := R1 y' with hy1def
  have hy1 : ‖y1‖ = ‖y‖ := by rw [hy1def, LinearIsometryEquiv.norm_map, hy]
  have hxy1 : inner ℝ (y1 - y) x = 0 := by
    rw [inner_sub_left, hy1def, ← h1, LinearIsometryEquiv.inner_map_map, real_inner_comm, hxy',
      h1, real_inner_comm, hxy, sub_zero]
  refine ⟨R1.trans (Submodule.reflection (ℝ ∙ (y1 - y))ᗮ), ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, h1]
    exact Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxy1)
  · rw [LinearIsometryEquiv.trans_apply]
    exact Submodule.reflection_sub hy1

lemma F_orbit (hn : 1 ≤ n) (x : Vec n) (hx : ‖x‖ = 1) (φ : Vec n → ℝ) (hφ : Continuous φ) :
    ∫ u : F_G n, φ ((u : Vec n →L[ℝ] Vec n) x) ∂(F_rho n) = ∫ y : Sphere n, φ y ∂(sigmaU n) := by
  have := sigmaU_prob hn
  have h1 : ∀ y : Sphere n, ∫ u : F_G n, φ ((u : Vec n →L[ℝ] Vec n) y) ∂(F_rho n) =
      ∫ u : F_G n, φ ((u : Vec n →L[ℝ] Vec n) x) ∂(F_rho n) := by
    intro y
    have hy : ‖x‖ = ‖(y : Vec n)‖ := by rw [hx]; simp
    obtain ⟨R, hR⟩ : ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, R x = y := ⟨_, Submodule.reflection_sub hy⟩
    rw [← hR]
    exact F_rinv R (fun g => φ (g x))
  have hint : Integrable (Function.uncurry fun (y : Sphere n) (u : F_G n) =>
      φ ((u : Vec n →L[ℝ] Vec n) y)) ((sigmaU n).prod (F_rho n)) :=
    F_int_cont _ _ (by unfold Function.uncurry; fun_prop)
  calc ∫ u : F_G n, φ ((u : Vec n →L[ℝ] Vec n) x) ∂(F_rho n)
      = ∫ y : Sphere n, ∫ u : F_G n, φ ((u : Vec n →L[ℝ] Vec n) y) ∂(F_rho n) ∂(sigmaU n) := by
        simp only [h1, integral_const, probReal_univ, one_smul]
    _ = ∫ u : F_G n, ∫ y : Sphere n, φ ((u : Vec n →L[ℝ] Vec n) y) ∂(sigmaU n) ∂(F_rho n) :=
        integral_integral_swap hint
    _ = ∫ u : F_G n, ∫ y : Sphere n, φ y ∂(sigmaU n) ∂(F_rho n) := by
        congr 1; funext u
        exact sigmaU_invariant (Unitary.linearIsometryEquiv u) φ hφ.measurable
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

lemma F_sphereLaw_map (U : Vec n ≃ₗᵢ[ℝ] Vec n) (V : Submodule ℝ (Vec n)) (f : Vec n → ℝ)
    (hf : Measurable f) :
    ∫ x : Sphere n, f x ∂(sphereLaw n (mixMapU U V)) = ∫ x : Sphere n, f (U x) ∂(sphereLaw n V) := by
  rw [integral_sphereLaw' _ f hf,
    integral_sphereLaw' V (fun y => f (U y)) (hf.comp U.continuous.measurable)]
  conv_lhs => rw [← mix_gauss_map U]
  have hG : Measurable (fun g => (Sphere n : Set (Vec n)).indicator f
      (phi (mixMapU U V).starProjection g)) :=
    by
      have h0 := measurable_phi.comp (measurable_const.prodMk measurable_id :
        Measurable fun g : Vec n => ((mixMapU U V).starProjection, g))
      have h1 := (hf.indicator measurableSet_sphere).comp h0
      exact h1
  rw [integral_map U.continuous.measurable.aemeasurable hG.aestronglyMeasurable]
  congr 1; funext g
  have h1 : phi (mixMapU U V).starProjection (U g) = U (phi V.starProjection g) :=
    mix_Psi_equiv (V := fun H => H) (fun _ _ => rfl) U (V, g)
  rw [h1]
  by_cases hs : phi V.starProjection g ∈ (Sphere n : Set (Vec n))
  · have hs' : U (phi V.starProjection g) ∈ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs]
  · have hs' : U (phi V.starProjection g) ∉ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs]

lemma F_ae_mem (V : Submodule ℝ (Vec n)) :
    ∀ᵐ x ∂(sphereLaw n V), ((x : Sphere n) : Vec n) ∈ V := by
  rw [ae_iff]
  unfold sphereLaw
  rw [(MeasurableEmbedding.subtype_coe measurableSet_sphere).comap_apply]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  have hVc : MeasurableSet ((V : Set (Vec n))ᶜ) :=
    (Submodule.closed_of_finiteDimensional V).measurableSet.compl
  refine measure_mono_null (t := (V : Set (Vec n))ᶜ) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hx
  · rw [Measure.map_apply hφ hVc]
    have : (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) ⁻¹' (V : Set (Vec n))ᶜ = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact phi_mem V g
    rw [this, measure_empty]

/-- `Φ(x, y) = ∫ q(Qx) p(Qy) dρ(Q)` -/
noncomputable def F_Phi (p q : MvPolynomial (Fin n) ℝ) (x y : Vec n) : ℝ :=
  ∫ u : F_G n, evv q ((u : Vec n →L[ℝ] Vec n) x) * evv p ((u : Vec n →L[ℝ] Vec n) y) ∂(F_rho n)

lemma F_Phi_const (p q : MvPolynomial (Fin n) ℝ) (x y x' y' : Vec n) (hx : ‖x'‖ = ‖x‖)
    (hy : ‖y'‖ = ‖y‖) (hxy : inner ℝ x y = 0) (hxy' : inner ℝ x' y' = 0) :
    F_Phi p q x y = F_Phi p q x' y' := by
  obtain ⟨R, h1, h2⟩ := F_refl2 x y x' y' hx hy hxy hxy'
  unfold F_Phi; rw [← h1, ← h2]
  exact F_rinv R (fun g => evv q (g x') * evv p (g y'))

lemma F_perp_ne_bot (hn : 2 ≤ n) (x0 : Vec n) (hx0 : ‖x0‖ = 1) : (ℝ ∙ x0)ᗮ ≠ ⊥ := by
  rw [Ne, Submodule.orthogonal_eq_bot_iff]
  intro h
  have h1 := finrank_span_singleton (K := ℝ) (v := x0)
    (by rw [← norm_ne_zero_iff, hx0]; norm_num)
  rw [h, finrank_top, finrank_vec] at h1
  omega

lemma F_c_eq (hn : 2 ≤ n) (p q : MvPolynomial (Fin n) ℝ) (x0 : Vec n) (hx0 : ‖x0‖ = 1)
    (x y : Vec n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    F_Phi p q x y = ∫ w : Sphere n, F_Phi p q x0 w ∂(sphereLaw n (ℝ ∙ x0)ᗮ) := by
  have := sphereLaw_prob _ (F_perp_ne_bot hn x0 hx0)
  have : ∀ᵐ w ∂(sphereLaw n (ℝ ∙ x0)ᗮ), F_Phi p q x0 ((w : Sphere n) : Vec n) = F_Phi p q x y := by
    filter_upwards [F_ae_mem (ℝ ∙ x0)ᗮ] with w hw
    exact F_Phi_const p q x0 w x y (by rw [hx, hx0]) (by rw [hy]; simp)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw) hxy
  rw [integral_congr_ae this]; simp

lemma F_c_val (hn : 2 ≤ n) {k : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) (x0 : Vec n) (hx0 : ‖x0‖ = 1) :
    ∫ w : Sphere n, F_Phi p q x0 w ∂(sphereLaw n (ℝ ∙ x0)ᗮ) =
      (-1) ^ k * aCoef n k * ∫ x, ev q x * ev p x ∂(sigmaU n) := by
  unfold F_Phi
  have hint : Integrable (Function.uncurry fun (w : Sphere n) (u : F_G n) =>
      evv q ((u : Vec n →L[ℝ] Vec n) x0) * evv p ((u : Vec n →L[ℝ] Vec n) w))
      ((sphereLaw n (ℝ ∙ x0)ᗮ).prod (F_rho n)) :=
    F_int_cont _ _ (by unfold Function.uncurry; fun_prop)
  rw [integral_integral_swap hint]
  have h2 : ∀ u : F_G n, ∫ w : Sphere n, evv q ((u : Vec n →L[ℝ] Vec n) x0) *
      evv p ((u : Vec n →L[ℝ] Vec n) w) ∂(sphereLaw n (ℝ ∙ x0)ᗮ) =
      (-1) ^ k * aCoef n k * (evv q ((u : Vec n →L[ℝ] Vec n) x0) *
        evv p ((u : Vec n →L[ℝ] Vec n) x0)) := by
    intro u
    rw [integral_const_mul]
    have h3 := F_sphereLaw_map (Unitary.linearIsometryEquiv u) (ℝ ∙ x0)ᗮ (evv p)
      (F_cont_evv p).measurable
    have h4 : mixMapU (Unitary.linearIsometryEquiv u) (ℝ ∙ x0)ᗮ =
        (ℝ ∙ (u : Vec n →L[ℝ] Vec n) x0)ᗮ := by
      rw [mixMapU, Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
      rfl
    rw [h4] at h3
    have h5 := hyp_section hn p hp hpΔ ((u : Vec n →L[ℝ] Vec n) x0) (by rw [F_norm, hx0])
    have h6 : ∫ w : Sphere n, evv p ((u : Vec n →L[ℝ] Vec n) w) ∂(sphereLaw n (ℝ ∙ x0)ᗮ) =
        (-1) ^ k * aCoef n k * evv p ((u : Vec n →L[ℝ] Vec n) x0) := by
      rw [← h5]; exact h3.symm
    rw [h6]; ring
  simp_rw [h2]
  rw [integral_const_mul]
  congr 1
  exact F_orbit (by omega) x0 hx0 (fun y => evv q y * evv p y) (by fun_prop)

theorem cross_formula (hn : Even n) (hn4 : 4 ≤ n) {k : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) :
    ∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ)) ∂(grassLaw n) =
      (-1) ^ k * aCoef n k * ∫ x, ev q x * ev p x ∂(sigmaU n) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  set x0 : Vec n := (pt hn1 : Vec n) with hx0def
  have hx0 : ‖x0‖ = 1 := mem_sphere_zero_iff_norm.mp (pt hn1).2
  rw [← F_c_val hn2 p q hp hpΔ x0 hx0]
  set c := ∫ w : Sphere n, F_Phi p q x0 w ∂(sphereLaw n (ℝ ∙ x0)ᗮ) with hc
  set Fp : F_G n → Submodule ℝ (Vec n) → ℝ := fun u H =>
    (∫ x : Sphere n, evv q ((u : Vec n →L[ℝ] Vec n) x) ∂(sphereLaw n H)) *
      (∫ y : Sphere n, evv p ((u : Vec n →L[ℝ] Vec n) y) ∂(sphereLaw n Hᗮ)) with hFp
  -- invariance of `ν`
  have hGm : Measurable (fun H : Submodule ℝ (Vec n) =>
      (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ))) :=
    (measurable_Rs hn1 (continuous_ev q).measurable).mul
      (measurable_Rs_perp hn1 (continuous_ev p).measurable)
  have hA : ∀ u : F_G n,
      ∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ)) ∂(grassLaw n) =
        ∫ H, Fp u H ∂(grassLaw n) := by
    intro u
    set L := Unitary.linearIsometryEquiv u
    conv_lhs => rw [← mix_grass_inv L]
    rw [integral_map (mix_measurable_mapU L).aemeasurable hGm.aestronglyMeasurable]
    congr 1; funext H
    rw [show (mixMapU L H)ᗮ = mixMapU L Hᗮ from (Submodule.map_orthogonal_equiv H L).symm]
    have e1 := F_sphereLaw_map L H (evv q) (F_cont_evv q).measurable
    have e2 := F_sphereLaw_map L Hᗮ (evv p) (F_cont_evv p).measurable
    exact congrArg₂ (· * ·) e1 e2
  -- measurability and boundedness of `Fp`
  have hS : ∀ (f : MvPolynomial (Fin n) ℝ), Measurable (fun t : F_G n × Sphere n ×
      Submodule ℝ (Vec n) => evv f ((t.1 : Vec n →L[ℝ] Vec n) (t.2.1 : Vec n))) := by
    intro f
    have hc : Continuous (fun s : F_G n × Sphere n => evv f ((s.1 : Vec n →L[ℝ] Vec n) s.2)) := by
      fun_prop
    have hm : Measurable (fun t : F_G n × Sphere n × Submodule ℝ (Vec n) => (t.1, t.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h3 := hc.measurable.comp hm
    exact h3
  have hFm : Measurable (Function.uncurry Fp) := by
    have h1 := measurable_sphereInt (α := F_G n) (pt hn1) (fun H => H) measurable_starProj _ (hS q)
    have h2 := measurable_sphereInt (α := F_G n) (pt hn1) (fun H => Hᗮ) measurable_starProj_perp _
      (hS p)
    exact h1.mul h2
  obtain ⟨-, Cq, hCq0, hCq⟩ := bdd_ev q
  obtain ⟨-, Cp, hCp0, hCp⟩ := bdd_ev p
  have hmemS : ∀ (u : F_G n) (x : Sphere n), (u : Vec n →L[ℝ] Vec n) x ∈ (Sphere n : Set (Vec n)) := by
    intro u x
    rw [mem_sphere_zero_iff_norm, F_norm]; simp
  have hFb : ∀ z : F_G n × Submodule ℝ (Vec n), |Function.uncurry Fp z| ≤ Cq * Cp := by
    rintro ⟨u, H⟩
    simp only [Function.uncurry_apply_pair, hFp, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hCq0
    · exact integral_abs_le_of_bound _ (sphereLaw_real_le H) _ Cq hCq0
        (fun x => hCq ⟨_, hmemS u x⟩)
    · exact integral_abs_le_of_bound _ (sphereLaw_real_le Hᗮ) _ Cp hCp0
        (fun x => hCp ⟨_, hmemS u x⟩)
  have hint : Integrable (Function.uncurry Fp) ((F_rho n).prod (grassLaw n)) :=
    integrable_of_bdd _ _ hFm (Cq * Cp) hFb
  -- the average over `O(n)` for a fixed half-dimensional `H`
  have hC : ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
      ∫ u, Fp u H ∂(F_rho n) = c := by
    intro H hH
    have := sphereLaw_prob H (mix_hVne_id hn4 H hH)
    have := sphereLaw_prob Hᗮ (mix_hVne_perp hn4 H hH)
    have e1 : ∀ u : F_G n, Fp u H = ∫ z : Sphere n × Sphere n,
        evv q ((u : Vec n →L[ℝ] Vec n) z.1) * evv p ((u : Vec n →L[ℝ] Vec n) z.2)
          ∂((sphereLaw n H).prod (sphereLaw n Hᗮ)) := fun u =>
      (integral_prod_mul (fun x : Sphere n => evv q ((u : Vec n →L[ℝ] Vec n) x))
        (fun y : Sphere n => evv p ((u : Vec n →L[ℝ] Vec n) y))).symm
    simp only [e1]
    have hint2 : Integrable (Function.uncurry fun (u : F_G n) (z : Sphere n × Sphere n) =>
        evv q ((u : Vec n →L[ℝ] Vec n) z.1) * evv p ((u : Vec n →L[ℝ] Vec n) z.2))
        ((F_rho n).prod ((sphereLaw n H).prod (sphereLaw n Hᗮ))) :=
      F_int_cont _ _ (by unfold Function.uncurry; fun_prop)
    rw [integral_integral_swap hint2]
    have hae : ∀ᵐ z ∂((sphereLaw n H).prod (sphereLaw n Hᗮ)),
        ∫ u : F_G n, evv q ((u : Vec n →L[ℝ] Vec n) z.1) * evv p ((u : Vec n →L[ℝ] Vec n) z.2)
          ∂(F_rho n) = c := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := sphereLaw n H)
        (ν := sphereLaw n Hᗮ)).ae (F_ae_mem H)
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := sphereLaw n H)
        (ν := sphereLaw n Hᗮ)).ae (F_ae_mem Hᗮ)
      filter_upwards [h1, h2] with z hz1 hz2
      exact F_c_eq hn2 p q x0 hx0 z.1 z.2 (by simp) (by simp)
        (Submodule.inner_right_of_mem_orthogonal hz1 hz2)
    rw [integral_congr_ae hae]; simp
  have hmeasI : Measurable (fun H => ∫ u, Fp u H ∂(F_rho n)) :=
    (hFm.stronglyMeasurable.integral_prod_left (μ := F_rho n)).measurable
  calc ∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ)) ∂(grassLaw n)
      = ∫ u : F_G n, (∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ))
          ∂(grassLaw n)) ∂(F_rho n) := by simp
    _ = ∫ u : F_G n, ∫ H, Fp u H ∂(grassLaw n) ∂(F_rho n) := by
        congr 1; funext u; exact hA u
    _ = ∫ H, ∫ u : F_G n, Fp u H ∂(F_rho n) ∂(grassLaw n) := integral_integral_swap hint
    _ = ∫ H, c ∂(grassLaw n) :=
        integral_congr_ae (ae_grass _ (hmeasI (measurableSet_singleton c)) hC)
    _ = c := by simp

end VSPSqrt.SpecAux

namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ### Kernel normalization (main) -/

lemma K_poch (lam : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval lam = ∏ i ∈ Finset.range k, (lam + i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

lemma K_poch_shift (lam : ℝ) (k : ℕ) :
    (lam + k) * ∏ i ∈ Finset.range k, (lam + i) = lam * ∏ i ∈ Finset.range k, (lam + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have : (lam + ((k + 1 : ℕ) : ℝ)) * ((∏ i ∈ Finset.range k, (lam + i)) * (lam + k)) =
        (lam + 1 + k) * ((lam + k) * ∏ i ∈ Finset.range k, (lam + i)) := by push_cast; ring
    rw [this, ih]; ring

lemma K_prod2 (a : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), (a + 2 * i) =
      (8 : ℝ) ^ k * (∏ i ∈ Finset.range k, (a / 2 + 2 * i)) *
        ∏ i ∈ Finset.range k, ((a - 2) / 4 + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast; ring

lemma K_hom_q {k j : ℕ} (H : Submodule ℝ (Vec n)) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hj : 2 * j ≤ k) :
    (p * SPoly H ^ (k - 2 * j) * alg_r n ^ (2 * j)).IsHomogeneous (2 * (2 * k)) := by
  have h := (hp.mul ((SPoly_hom H).pow (k - 2 * j))).mul ((alg_r_hom n).pow (2 * j))
  convert h using 1
  omega

lemma K_evv_q (H : Submodule ℝ (Vec n)) (p : MvPolynomial (Fin n) ℝ) (a b : ℕ) (x : Sphere n) :
    ev (p * SPoly H ^ a * alg_r n ^ b) x = ev p x * reflForm n H x ^ a := by
  have hx : ‖(x : Vec n)‖ = 1 := by simp
  have h1 : ev (p * SPoly H ^ a * alg_r n ^ b) x =
      ev p x * evv (SPoly H) (x : Vec n) ^ a * (MvPolynomial.eval (fun i => (x : Vec n) i)
        (alg_r n)) ^ b := by
    simp [ev, evv]
  rw [h1, alg_eval_r _ hx, evv_SPoly]; ring

lemma K_sphere_int (hn : 1 ≤ n) (q : MvPolynomial (Fin n) ℝ) (m : ℕ)
    (hq : q.IsHomogeneous (2 * m)) :
    ∫ x, ev q x ∂(sigmaU n) = EG n q / ∏ i ∈ Finset.range m, ((n : ℝ) + 2 * i) := by
  have hT := T2_sub (⊤ : Submodule ℝ (Vec n)) (mix_top_ne_bot hn) (evv q) (Hy_continuous_evv q)
    (2 * m) (Hy_hom _ q hq)
  rw [moment_proj, finrank_top, finrank_vec] at hT
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at hT
  have hM : 0 < ∏ i ∈ Finset.range m, ((n : ℝ) + 2 * i) :=
    Finset.prod_pos fun i _ => by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
  have h2 : ∫ x, ev q x ∂(sigmaU n) = ∫ x, evv q (x : Vec n) ∂(sphereLaw n ⊤) := rfl
  rw [h2, eq_div_iff hM.ne', mul_comm, EG, hT]

lemma K_Kk_expand (hn4 : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (H : Submodule ℝ (Vec n))
    (p : MvPolynomial (Fin n) ℝ) (x : Sphere n) :
    ev p x * Kk n k x H = ∑ j ∈ Finset.range (k / 2 + 1),
      ((lamN n + k) / lamN n * ((-1 : ℝ) ^ j * (ascPochhammer ℝ (k - j)).eval (lamN n) /
        ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) * 2 ^ (k - 2 * j))) *
        ev (p * SPoly H ^ (k - 2 * j) * alg_r n ^ (2 * j)) x := by
  have hk0 : k ≠ 0 := by omega
  simp only [Kk, hk0, if_false, gegenbauer, K_evv_q]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]; ring

theorem kernel_formula (hn : Even n) (hn4 : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0)
    (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    ∫ x, ev p x ∂(sphereLaw n H) = ∫ x, ev p x * Kk n k x H ∂(sigmaU n) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  -- right-hand side
  simp_rw [K_Kk_expand hn4 hk H p]
  rw [integral_finsetSum _ (fun j _ => (integrable_ev _).const_mul _)]
  simp_rw [integral_const_mul]
  have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
      ∫ x, ev (p * SPoly H ^ (k - 2 * j) * alg_r n ^ (2 * j)) x ∂(sigmaU n) =
        if j = 0 then EG n (p * SPoly H ^ k) / ∏ i ∈ Finset.range (2 * k), ((n : ℝ) + 2 * i)
        else 0 := by
    intro j hj
    have hj2 : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [K_sphere_int hn1 _ (2 * k) (K_hom_q H p hp hj2)]
    split_ifs with hj0
    · subst hj0; simp
    · have := EG_SR_vanish H p hp hpΔ (2 * j) (by omega) hj2
      rw [this, zero_div]
  rw [Finset.sum_congr rfl (fun j hj => by rw [hterm j hj])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (k / 2 + 1)) 0, if_pos (by simp)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero, Nat.sub_zero]
  -- left-hand side
  have hHne : H ≠ ⊥ := mix_hVne_id hn4 H hH
  have hT := T2_sub H hHne (evv p) (Hy_continuous_evv p) (2 * k) (Hy_hom _ p hp)
  rw [moment_proj, hH, gauss_H H p hp hpΔ] at hT
  have hcoe : ∫ x, ev p x ∂(sphereLaw n H) = ∫ x, evv p (x : Vec n) ∂(sphereLaw n H) := rfl
  have hA : 0 < ∏ i ∈ Finset.range k, (((n / 2 : ℕ) : ℝ) + 2 * i) :=
    Finset.prod_pos fun i _ => by
      have : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
      positivity
  have hB : 0 < ∏ i ∈ Finset.range (2 * k), ((n : ℝ) + 2 * i) :=
    Finset.prod_pos fun i _ => by positivity
  have hLHS : ∫ x, ev p x ∂(sphereLaw n H) = ((4 : ℝ) ^ k * k.factorial)⁻¹ *
      EG n (p * SPoly H ^ k) / ∏ i ∈ Finset.range k, (((n / 2 : ℕ) : ℝ) + 2 * i) := by
    rw [hcoe, hT]; field_simp
  rw [hLHS]
  -- arithmetic
  have hn2 : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := hn
    rw [hm, show m + m = 2 * m by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast; ring
  rw [hn2, K_prod2 (n : ℝ) k, K_poch]
  have hlam : lamN n = ((n : ℝ) - 2) / 4 := rfl
  have hlam0 : 0 < lamN n := by rw [hlam]; linarith
  have hsh := K_poch_shift (lamN n) k
  have hA' : 0 < ∏ i ∈ Finset.range k, ((n : ℝ) / 2 + 2 * i) :=
    Finset.prod_pos fun i _ => by positivity
  have hC : 0 < ∏ i ∈ Finset.range k, (((n : ℝ) - 2) / 4 + 1 + i) :=
    Finset.prod_pos fun i _ => by
      have : (0 : ℝ) ≤ i := by positivity
      linarith
  rw [← hlam] at hC ⊢
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have e1 : (lamN n + k) / lamN n * ∏ i ∈ Finset.range k, (lamN n + i) =
      ∏ i ∈ Finset.range k, (lamN n + 1 + i) := by
    rw [div_mul_eq_mul_div, hsh]; field_simp
  set P := ∏ i ∈ Finset.range k, (lamN n + i) with hP
  set C := ∏ i ∈ Finset.range k, (lamN n + 1 + i) with hC'
  set A := ∏ i ∈ Finset.range k, ((n : ℝ) / 2 + 2 * i) with hA''
  set E := EG n (p * SPoly H ^ k) with hE
  rw [show (8 : ℝ) ^ k = 4 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  field_simp
  linear_combination (-E) * hsh

end VSPSqrt.SpecAux

namespace VSPSqrt.SpecAux

variable {n : ℕ}

/-! ## Main assembly -/

lemma M_radon_eq (h : Vec n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hpe : ∀ x : Vec n, ‖x‖ = 1 → h x = MvPolynomial.eval (fun i => x i) p)
    (V : Submodule ℝ (Vec n)) : radon n h V = ∫ x, ev p x ∂(sphereLaw n V) := by
  unfold radon
  congr 1; funext x
  exact hpe _ (by simp)

lemma M_sq_eq (h : Vec n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hpe : ∀ x : Vec n, ‖x‖ = 1 → h x = MvPolynomial.eval (fun i => x i) p) :
    ∫ x, h x ^ 2 ∂(sigmaU n) = ∫ x, ev p x * ev p x ∂(sigmaU n) := by
  congr 1; funext x
  rw [hpe _ (by simp), sq]; rfl

lemma M_measurable_R (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) :
    Measurable (fun H : Submodule ℝ (Vec n) => ∫ x, ev p x ∂(sphereLaw n H)) :=
  measurable_Rs hn (continuous_ev p).measurable

lemma M_measurable_Rperp (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) :
    Measurable (fun H : Submodule ℝ (Vec n) => ∫ x, ev p x ∂(sphereLaw n Hᗮ)) :=
  measurable_Rs_perp hn (continuous_ev p).measurable

lemma M_bound (p : MvPolynomial (Fin n) ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ H : Submodule ℝ (Vec n),
    |∫ x, ev p x ∂(sphereLaw n H)| ≤ c := by
  obtain ⟨_, c, hc0, hc⟩ := bdd_ev p
  exact ⟨c, hc0, fun H => abs_Rs_le c hc0 hc H⟩

lemma M_integrable_prod (hn : 1 ≤ n) (p q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun H : Submodule ℝ (Vec n) =>
      (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n H))) (grassLaw n) := by
  obtain ⟨a, ha0, ha⟩ := M_bound q
  obtain ⟨b, hb0, hb⟩ := M_bound p
  refine integrable_of_bdd _ _ ((M_measurable_R hn q).mul (M_measurable_R hn p)) (a * b)
    fun H => ?_
  rw [abs_mul]; exact mul_le_mul (ha H) (hb H) (abs_nonneg _) ha0

lemma M_finrank_perp (hn : Even n) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    Module.finrank ℝ Hᗮ = n / 2 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal H
  rw [finrank_vec] at h1
  obtain ⟨m, hm⟩ := hn
  omega

lemma M_reflForm_perp (H : Submodule ℝ (Vec n)) (x : Vec n) :
    reflForm n Hᗮ x = - reflForm n H x := by
  unfold reflForm
  rw [Submodule.starProjection_orthogonal' H]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, smul_sub,
    inner_sub_right, inner_smul_right]
  ring

lemma M_gegenbauer_neg (k : ℕ) (lam t : ℝ) :
    gegenbauer k lam (-t) = (-1) ^ k * gegenbauer k lam t := by
  unfold gegenbauer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : 2 * j ≤ k := by
    have := Finset.mem_range.mp hj; omega
  have : (2 * -t) ^ (k - 2 * j) = (-1) ^ k * (2 * t) ^ (k - 2 * j) := by
    rw [show 2 * -t = (-1) * (2 * t) by ring, mul_pow]
    congr 1
    rw [show k = (k - 2 * j) + 2 * j from (Nat.sub_add_cancel hj').symm, pow_add,
      Nat.add_sub_cancel, pow_mul]
    simp
  rw [this]; ring

lemma M_Kk_perp (k : ℕ) (H : Submodule ℝ (Vec n)) (x : Vec n) :
    Kk n k x Hᗮ = (-1) ^ k * Kk n k x H := by
  unfold Kk
  split_ifs with hk
  · subst hk; simp
  · rw [M_reflForm_perp, M_gegenbauer_neg]; ring

/-- (3b) pointwise -/
lemma M_perp_eq (hn : Even n) (hn4 : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) :
    ∫ x, ev p x ∂(sphereLaw n Hᗮ) = (-1) ^ k * ∫ x, ev p x ∂(sphereLaw n H) := by
  rw [kernel_formula hn hn4 hk p hp hpΔ Hᗮ (M_finrank_perp hn H hH),
    kernel_formula hn hn4 hk p hp hpΔ H hH, ← integral_const_mul]
  congr 1; funext x
  rw [M_Kk_perp]; ring

lemma M_ae_perp (hn : Even n) (hn4 : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) :
    ∀ᵐ H ∂(grassLaw n),
      ∫ x, ev p x ∂(sphereLaw n Hᗮ) = (-1) ^ k * ∫ x, ev p x ∂(sphereLaw n H) := by
  have hn1 : 1 ≤ n := by omega
  refine ae_grass _ (measurableSet_eq_fun (M_measurable_Rperp hn1 p)
    ((M_measurable_R hn1 p).const_mul _)) fun H hH => M_perp_eq hn hn4 hk p hp hpΔ H hH

/-- (3a) and (4) core: -/
lemma M_pair (hn : Even n) (hn4 : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k) (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous (2 * k)) (hpΔ : laplacianPoly p = 0) :
    ∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n H)) ∂(grassLaw n) =
      aCoef n k * ∫ x, ev q x * ev p x ∂(sigmaU n) := by
  have h1 : ∫ H, (∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n H)) ∂(grassLaw n) =
      ∫ H, (-1) ^ k * ((∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n Hᗮ)))
        ∂(grassLaw n) := by
    refine integral_congr_ae ?_
    filter_upwards [M_ae_perp hn hn4 hk p hp hpΔ] with H hH
    rw [hH]
    have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination -((∫ x, ev q x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n H))) * this
  rw [h1, integral_const_mul, cross_formula hn hn4 p q hp hpΔ]
  have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (aCoef n k * ∫ x, ev q x * ev p x ∂(sigmaU n)) * this

lemma M_odd_zero (hn4 : 4 ≤ n) (j : ℕ) (h : Vec n → ℝ) (hj : Odd j)
    (hh : IsSphericalHarmonic n j h) : ∀ᵐ H ∂(grassLaw n), radon n h H = 0 := by
  obtain ⟨p, hp, hpΔ, hpe⟩ := hh
  have hn1 : 1 ≤ n := by omega
  have hm : Measurable (fun H : Submodule ℝ (Vec n) => radon n h H) := by
    have : (fun H => radon n h H) = fun H => ∫ x, ev p x ∂(sphereLaw n H) := by
      funext H; exact M_radon_eq h p hpe H
    rw [this]; exact M_measurable_R hn1 p
  refine ae_grass _ (measurableSet_eq_fun hm measurable_const) fun H hH =>
    (part2 j h hj ⟨p, hp, hpΔ, hpe⟩ H hH).1

lemma M_part4 (hn : Even n) (hn4 : 4 ≤ n) :
    ∀ (j j' : ℕ) (h h' : Vec n → ℝ), j ≠ j' → IsSphericalHarmonic n j h →
      IsSphericalHarmonic n j' h' →
        ∫ H, radon n h H * radon n h' H ∂(grassLaw n) = 0 := by
  -- reduce to the case where `j'` is a positive even number or `j` odd
  have key : ∀ (j j' : ℕ) (h h' : Vec n → ℝ), j ≠ j' → IsSphericalHarmonic n j h →
      IsSphericalHarmonic n j' h' → (Odd j ∨ Odd j' ∨ 1 ≤ j') →
        ∫ H, radon n h H * radon n h' H ∂(grassLaw n) = 0 := by
    intro j j' h h' hjj hh hh' hcase
    rcases hcase with hodd | hodd | hpos
    · refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [M_odd_zero hn4 j h hodd hh] with H hH
      simp [hH]
    · refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [M_odd_zero hn4 j' h' hodd hh'] with H hH
      simp [hH]
    · by_cases hj'o : Odd j'
      · refine (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [M_odd_zero hn4 j' h' hj'o hh'] with H hH
        simp [hH]
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hj'o
        obtain ⟨p, hp, hpΔ, hpe⟩ := hh'
        obtain ⟨q, hq, hqΔ, hqe⟩ := hh
        have hk2 : j' = 2 * k := by omega
        subst hk2
        have hk1 : 1 ≤ k := by omega
        simp_rw [M_radon_eq h q hqe, M_radon_eq h' p hpe]
        rw [M_pair hn hn4 hk1 p q hp hpΔ, orth_poly (by omega) q p hq hqΔ hp hpΔ hjj, mul_zero]
  intro j j' h h' hjj hh hh'
  by_cases hc : Odd j ∨ Odd j' ∨ 1 ≤ j'
  · exact key j j' h h' hjj hh hh' hc
  · have hj' : j' = 0 := by omega
    have hj1 : 1 ≤ j := by omega
    have := key j' j h' h (Ne.symm hjj) hh' hh (Or.inr (Or.inr hj1))
    rw [← this]
    congr 1; funext H; ring

theorem main (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) :
    (∀ (k : ℕ) (H : Submodule ℝ (Vec n)), Module.finrank ℝ H = n / 2 →
      IsSphericalHarmonic n (2 * k) (fun x => Kk n k x H)) ∧
    (∀ (j : ℕ) (h : Vec n → ℝ), Odd j → IsSphericalHarmonic n j h →
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = 0 ∧ radonPerp n h H = 0) ∧
    (∀ (k : ℕ) (h : Vec n → ℝ), 1 ≤ k → IsSphericalHarmonic n (2 * k) h →
      ∫ H, radon n h H ^ 2 ∂(grassLaw n) = aCoef n k * ∫ x, h x ^ 2 ∂(sigmaU n) ∧
      (∀ᵐ H ∂(grassLaw n), radonPerp n h H = (-1) ^ k * radon n h H) ∧
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = ∫ x, h x * Kk n k x H ∂(sigmaU n)) ∧
    (∀ (j j' : ℕ) (h h' : Vec n → ℝ), j ≠ j' → IsSphericalHarmonic n j h →
      IsSphericalHarmonic n j' h' →
        ∫ H, radon n h H * radon n h' H ∂(grassLaw n) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n (k + 1) ≤ aCoef n k) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n k ≤ (2 * (k : ℝ) / ((n : ℝ) - 1)) ^ k) := by
  refine ⟨part1 hn hn4, part2, ?_, M_part4 hn hn4, part5 hn4, part6 hn4⟩
  intro k h hk hh
  obtain ⟨p, hp, hpΔ, hpe⟩ := hh
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ∫ H, radon n h H ^ 2 ∂(grassLaw n) =
        ∫ H, (∫ x, ev p x ∂(sphereLaw n H)) * (∫ y, ev p y ∂(sphereLaw n H)) ∂(grassLaw n) := by
      congr 1; funext H; rw [M_radon_eq h p hpe, sq]
    rw [e1, M_pair hn hn4 hk p p hp hpΔ, M_sq_eq h p hpe]
  · filter_upwards [M_ae_perp hn hn4 hk p hp hpΔ] with H hH
    unfold radonPerp
    rw [M_radon_eq h p hpe, M_radon_eq h p hpe, hH]
  · intro H hH
    rw [M_radon_eq h p hpe, kernel_formula hn hn4 hk p hp hpΔ H hH]
    congr 1; funext x
    rw [hpe _ (by simp)]; rfl

end VSPSqrt.SpecAux

open VSPSqrt VSPSqrt.SpecAux MeasureTheory ProbabilityTheory in
theorem solution (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) :
    (∀ (k : ℕ) (H : Submodule ℝ (Vec n)), Module.finrank ℝ H = n / 2 →
      IsSphericalHarmonic n (2 * k) (fun x => Kk n k x H)) ∧
    (∀ (j : ℕ) (h : Vec n → ℝ), Odd j → IsSphericalHarmonic n j h →
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = 0 ∧ radonPerp n h H = 0) ∧
    (∀ (k : ℕ) (h : Vec n → ℝ), 1 ≤ k → IsSphericalHarmonic n (2 * k) h →
      ∫ H, radon n h H ^ 2 ∂(grassLaw n) = aCoef n k * ∫ x, h x ^ 2 ∂(sigmaU n) ∧
      (∀ᵐ H ∂(grassLaw n), radonPerp n h H = (-1) ^ k * radon n h H) ∧
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = ∫ x, h x * Kk n k x H ∂(sigmaU n)) ∧
    (∀ (j j' : ℕ) (h h' : Vec n → ℝ), j ≠ j' → IsSphericalHarmonic n j h →
      IsSphericalHarmonic n j' h' →
        ∫ H, radon n h H * radon n h' H ∂(grassLaw n) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n (k + 1) ≤ aCoef n k) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n k ≤ (2 * (k : ℝ) / ((n : ℝ) - 1)) ^ k) :=
  VSPSqrt.SpecAux.main n hn hn4
