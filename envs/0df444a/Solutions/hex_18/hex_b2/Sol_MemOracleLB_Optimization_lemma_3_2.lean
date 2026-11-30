-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:57.403477+00:00
-- url     : https://prove2.me/submissions/df1d78b6-442a-480d-b2bc-b79a9fd33e22

import Mathlib
import Definitions.hex_a2.hex_22.Def_MemOracleLB_Optimization_Partitions
import Theorems.hex_f9.hex_13.Thm_MemOracleLB_Optimization_lemma_2_4
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace L32
open MemOracleLB.Optimization


lemma gaussianReal_le_smul_volume :
    gaussianReal 0 1 ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDF, gaussianPDFReal]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
    rw [neg_div]; linarith
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  simpa using mul_le_of_le_one_right h2 h1

lemma volume_disc (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure (ℝ × ℝ)) {p | p.1 ^ 2 + p.2 ^ 2 ≤ s} = ENNReal.ofReal (s * Real.pi) := by
  have hf : MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) := by
    exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [← hf.measure_preimage hD.nullMeasurableSet]
  have : (fun x : EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) ⁻¹'
      {p | p.1 ^ 2 + p.2 ^ 2 ≤ s} = Metric.closedBall 0 (Real.sqrt s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff hs]
    simp [MeasurableEquiv.finTwoArrow, Fin.sum_univ_two, sq_abs]
  rw [this, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hs, ← ENNReal.ofReal_mul hs]

theorem gauss2_disc (s : ℝ) (hs : 0 ≤ s) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s}
      ≤ ENNReal.ofReal (s / 2) := by
  set c := ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hle := gaussianReal_le_smul_volume
  calc ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s}
      = ∫⁻ a, gaussianReal 0 1 (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s})
          ∂(gaussianReal 0 1) := Measure.prod_apply hD
    _ ≤ ∫⁻ a, (c • (volume : Measure ℝ)) (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s})
          ∂(c • (volume : Measure ℝ)) := lintegral_mono' hle (fun a => hle _)
    _ = c * c * (volume : Measure (ℝ × ℝ)) {p | p.1 ^ 2 + p.2 ^ 2 ≤ s} := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hD, lintegral_smul_measure]
        simp only [Measure.smul_apply, smul_eq_mul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    _ = ENNReal.ofReal (s / 2) := by
        rw [volume_disc s hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hp : 0 < Real.pi := Real.pi_pos
        have h2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        field_simp
        nlinarith [h2]






lemma pi_two_coord {k : ℕ} (s : ℝ) (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin 2 ⊕ Fin k => gaussianReal 0 1)
      {x | x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2 ≤ s} ≤ ENNReal.ofReal (s / 2) := by
  have h1 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 2 ⊕ Fin k => ℝ)
    (fun _ => gaussianReal 0 1)
  have hD2 : MeasurableSet {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hset : {x : Fin 2 ⊕ Fin k → ℝ | x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2 ≤ s} =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin k => ℝ)) ⁻¹'
        ({z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ s} ×ˢ Set.univ) := by
    ext x; simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [hset, h1.measure_preimage (hD2.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one]
  have h2 := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have : {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 ≤ s} =
      MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s} := by
    ext z; simp [MeasurableEquiv.finTwoArrow]
  rw [this, h2.measure_preimage hD.nullMeasurableSet]
  exact gauss2_disc s hs

/-- Two orthonormal vectors in the orthogonal complement of a small subspace. -/
lemma exists_two_orth {n : ℕ} (H : Submodule ℝ (E n)) (hH : Module.finrank ℝ H + 2 ≤ n) :
    ∃ w : Fin 2 → E n, Orthonormal ℝ w ∧ ∀ j, w j ∈ Hᗮ := by
  have hK : 2 ≤ Module.finrank ℝ Hᗮ := by
    have := Submodule.finrank_add_finrank_orthogonal H
    rw [finrank_euclideanSpace_fin] at this; omega
  let bK := stdOrthonormalBasis ℝ Hᗮ
  have hb : Orthonormal ℝ (fun j : Fin 2 => bK (Fin.castLE hK j)) :=
    bK.orthonormal.comp _ (Fin.castLE_injective hK)
  refine ⟨fun j => (bK (Fin.castLE hK j) : E n), ?_, fun j => (bK _).2⟩
  exact hb.comp_linearIsometry Hᗮ.subtypeₗᵢ

lemma exists_basis_ext {n : ℕ} (hn : 2 ≤ n) (w : Fin 2 → E n) (hw : Orthonormal ℝ w) :
    ∃ b : OrthonormalBasis (Fin 2 ⊕ Fin (n - 2)) ℝ (E n), ∀ j, b (Sum.inl j) = w j := by
  have hcard : Module.finrank ℝ (E n) = Fintype.card (Fin 2 ⊕ Fin (n - 2)) := by
    simp; omega
  have hv : Orthonormal ℝ ((Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin (n - 2))).domRestrict
      (Sum.elim w 0)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [Set.domRestrict_apply, Sum.elim_inl]
    rw [orthonormal_iff_ite.mp hw i j]
    congr 1
    exact propext ⟨fun h => by subst h; rfl, fun h => by
      have := congrArg Subtype.val h; simpa using this⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, fun j => by simpa using hb (Sum.inl j) ⟨j, rfl⟩⟩

theorem section_bound {n : ℕ} (H : Submodule ℝ (E n)) (hH : Module.finrank ℝ H + 2 ≤ n)
    (r : ℝ) (hr : 0 ≤ r) :
    scaledGaussian n {x | Metric.infDist x (H : Set (E n)) ≤ r} ≤
      ENNReal.ofReal (n * r ^ 2 / 2) := by
  have hn : 2 ≤ n := by omega
  obtain ⟨w, hw, hwH⟩ := exists_two_orth H hH
  obtain ⟨b, hb⟩ := exists_basis_ext hn w hw
  -- inclusion into a quadratic set
  have hsub : {x : E n | Metric.infDist x (H : Set (E n)) ≤ r} ⊆
      {x | ⟪w 0, x⟫ ^ 2 + ⟪w 1, x⟫ ^ 2 ≤ r ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : Real.sqrt (⟪w 0, x⟫ ^ 2 + ⟪w 1, x⟫ ^ 2) ≤ Metric.infDist x (H : Set (E n)) := by
      rw [Metric.le_infDist ⟨0, H.zero_mem⟩]
      intro h hh
      rw [dist_eq_norm]
      have hbes := hw.sum_inner_products_le (x - h) (s := Finset.univ)
      have hj : ∀ j, ⟪w j, x - h⟫ = ⟪w j, x⟫ := by
        intro j
        rw [inner_sub_right, (Submodule.mem_orthogonal' H (w j)).mp (hwH j) h hh, sub_zero]
      simp only [Fin.sum_univ_two, hj, Real.norm_eq_abs, sq_abs] at hbes
      rw [Real.sqrt_le_left (norm_nonneg _)]
      exact hbes
    have h0 : 0 ≤ Real.sqrt (⟪w 0, x⟫ ^ 2 + ⟪w 1, x⟫ ^ 2) := Real.sqrt_nonneg _
    have := Real.sq_sqrt (show 0 ≤ ⟪w 0, x⟫ ^ 2 + ⟪w 1, x⟫ ^ 2 by positivity)
    nlinarith
  have hT : MeasurableSet {x : E n | ⟪w 0, x⟫ ^ 2 + ⟪w 1, x⟫ ^ 2 ≤ r ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  refine (measure_mono hsub).trans ?_
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [scaledGaussian, Measure.map_apply (by fun_prop) hT,
    stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply (by fun_prop)
      (measurableSet_preimage (by fun_prop) hT)]
  refine le_of_eq_of_le ?_ (pi_two_coord (k := n - 2) (n * r ^ 2) (by positivity))
  · congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_smul_right]
    have h0 : ⟪w 0, ∑ i, x i • b i⟫ = x (Sum.inl 0) := by
      rw [← hb 0]; exact b.orthonormal.inner_right_fintype x (Sum.inl 0)
    have h1 : ⟪w 1, ∑ i, x i • b i⟫ = x (Sum.inl 1) := by
      rw [← hb 1]; exact b.orthonormal.inner_right_fintype x (Sum.inl 1)
    rw [h0, h1]
    have hs : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hnpos.le]
    constructor
    · intro h
      have : (n : ℝ)⁻¹ * (x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2) ≤ r ^ 2 := by
        nlinarith [hs]
      rw [inv_mul_le_iff₀ hnpos] at this; linarith
    · intro h
      have : (n : ℝ)⁻¹ * (x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2) ≤ r ^ 2 := by
        rw [inv_mul_le_iff₀ hnpos]; linarith
      nlinarith [hs]






lemma span_others_eq {m n : ℕ} (A : Fin m → E n) (i : Fin m) :
    {x | ∃ j, j ≠ i ∧ A j = x} = Set.range (fun k : {j // j ≠ i} => A k) := by
  ext x; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩

lemma rowResidual_eq_iInf {m n : ℕ} (A : Fin m → E n) (i : Fin m) :
    rowResidual A i = ⨅ q : ({j // j ≠ i} → ℚ), dist (A i) (∑ k, ((q k : ℚ) : ℝ) • A k) := by
  set f : ({j // j ≠ i} → ℝ) → E n := fun c => ∑ k, c k • A k with hf
  have hfc : Continuous f := by fun_prop
  have hspan : ((Submodule.span ℝ {x | ∃ j, j ≠ i ∧ A j = x} : Submodule ℝ (E n)) : Set (E n))
      = Set.range f := by
    rw [span_others_eq]
    ext x
    simp only [SetLike.mem_coe, Set.mem_range]
    rw [Submodule.mem_span_range_iff_exists_fun]
  set g : ({j // j ≠ i} → ℚ) → ({j // j ≠ i} → ℝ) := fun q k => (q k : ℝ)
  have hg : DenseRange g := by
    have : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    exact DenseRange.piMap (fun _ => this)
  have h1 : Set.range (f ∘ g) ⊆ Set.range f := Set.range_comp_subset_range g f
  have h2 : Set.range f ⊆ closure (Set.range (f ∘ g)) := by
    rw [Set.range_comp]; exact hfc.range_subset_closure_image_dense hg
  unfold rowResidual
  rw [hspan]
  apply le_antisymm
  · calc Metric.infDist (A i) (Set.range f) ≤ Metric.infDist (A i) (Set.range (f ∘ g)) :=
          Metric.infDist_le_infDist_of_subset h1 ⟨_, ⟨fun _ => 0, rfl⟩⟩
      _ = _ := by rw [Metric.infDist_eq_iInf, iInf_range']; rfl
  · calc (⨅ q : ({j // j ≠ i} → ℚ), dist (A i) (∑ k, ((q k : ℚ) : ℝ) • A k))
          = Metric.infDist (A i) (Set.range (f ∘ g)) := by
            rw [Metric.infDist_eq_iInf, iInf_range']; rfl
      _ = Metric.infDist (A i) (closure (Set.range (f ∘ g))) := Metric.infDist_closure.symm
      _ ≤ Metric.infDist (A i) (Set.range f) :=
          Metric.infDist_le_infDist_of_subset h2 ⟨f 0, ⟨0, rfl⟩⟩

lemma measurable_rowResidual {m n : ℕ} (i : Fin m) :
    Measurable (fun A : Fin m → E n => rowResidual A i) := by
  simp_rw [rowResidual_eq_iInf]
  exact Measurable.iInf (fun q => by fun_prop)

theorem resid_bound {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (r : ℝ) (hr : 0 ≤ r) :
    rowLaw m (m + 1) {A | rowResidual A i ≤ r} ≤
      ENNReal.ofReal ((m + 1 : ℕ) * r ^ 2 / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hE : MeasurableSet {A : Fin (k + 1) → E (k + 1 + 1) | rowResidual A i ≤ r} :=
    measurableSet_le (measurable_rowResidual i) measurable_const
  have hprob : IsProbabilityMeasure (scaledGaussian (k + 1 + 1)) := by
    unfold scaledGaussian; exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hsf : ∀ _j : Fin (k + 1), SigmaFinite (scaledGaussian (k + 1 + 1)) := fun _ => inferInstance
  have hmp := @measurePreserving_piFinSuccAbove k (fun _ => E (k + 1 + 1)) _
    (fun _ : Fin (k + 1) => scaledGaussian (k + 1 + 1)) hsf i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E (k + 1 + 1)) i
  have hset : {A : Fin (k + 1) → E (k + 1 + 1) | rowResidual A i ≤ r} =
      e ⁻¹' (e.symm ⁻¹' {A | rowResidual A i ≤ r}) := by
    ext A; simp
  unfold rowLaw
  rw [hset, hmp.measure_preimage (e.symm.measurable hE).nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hE)]
  calc ∫⁻ y, scaledGaussian (k + 1 + 1)
          ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' {A | rowResidual A i ≤ r}))
          ∂(Measure.pi fun _ : Fin k => scaledGaussian (k + 1 + 1))
      ≤ ∫⁻ _y, ENNReal.ofReal ((k + 1 + 1 : ℕ) * r ^ 2 / 2)
          ∂(Measure.pi fun _ : Fin k => scaledGaussian (k + 1 + 1)) := by
        refine lintegral_mono fun y => ?_
        set H : Submodule ℝ (E (k + 1 + 1)) := Submodule.span ℝ (Set.range y)
        have hH : Module.finrank ℝ H + 2 ≤ k + 1 + 1 := by
          have := finrank_range_le_card (R := ℝ) y
          simp only [Fintype.card_fin] at this
          change Module.finrank ℝ H ≤ k at this; omega
        refine le_trans (measure_mono ?_) (section_bound H hH r hr)
        intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        have hsym : e.symm (x, y) = Fin.insertNth i x y := rfl
        rw [hsym] at hx
        unfold rowResidual at hx
        have hS : {z | ∃ j, j ≠ i ∧ (Fin.insertNth i x y : Fin (k + 1) → E (k + 1 + 1)) j = z}
            = Set.range y := by
          ext z; constructor
          · rintro ⟨j, hj, rfl⟩
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
            exact ⟨j', by simp⟩
          · rintro ⟨j', rfl⟩
            exact ⟨i.succAbove j', Fin.succAbove_ne i j', by simp⟩
        rw [hS] at hx
        simpa using hx
    _ = ENNReal.ofReal ((k + 1 + 1 : ℕ) * r ^ 2 / 2) := by
        rw [lintegral_const, measure_univ, mul_one]







lemma isProb_scaledGaussian (n : ℕ) : IsProbabilityMeasure (scaledGaussian n) := by
  unfold scaledGaussian; exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma scaledGaussian_ac (n : ℕ) (hn : 0 < n) : scaledGaussian n ≪ volume := by
  have hp := isProb_scaledGaussian n
  have h := (lemma_2_4 n hn Set.univ convex_univ (by simp)).1
  rwa [HasDensity, cond_univ] at h

/-- Measurable version of a product part. -/
noncomputable def mpart {ι : Type*} {m n : ℕ} (P : ConvexProductPartition ι m n) (p : ι) :
    Set (Fin m → E n) :=
  Set.univ.pi (fun i => toMeasurable (scaledGaussian n) (P.factor p i))

lemma mpart_meas {ι : Type*} {m n : ℕ} (P : ConvexProductPartition ι m n) (p : ι) :
    MeasurableSet (mpart P p) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_toMeasurable _ _)

lemma factor_null {ι : Type*} {m n : ℕ} (hn : 0 < n) (P : ConvexProductPartition ι m n)
    (p : ι) (i : Fin m) : NullMeasurableSet (P.factor p i) (scaledGaussian n) :=
  ((P.convex_factor p i).nullMeasurableSet volume).mono_ac (scaledGaussian_ac n hn)

lemma mpart_ae {ι : Type*} {m n : ℕ} (hn : 0 < n) (P : ConvexProductPartition ι m n) (p : ι) :
    mpart P p =ᵐ[rowLaw m n] P.part p := by
  have := isProb_scaledGaussian n
  exact Measure.ae_eq_set_pi (fun i _ => (factor_null hn P p i).toMeasurable_ae_eq)

lemma cond_mpart {ι : Type*} {m n : ℕ} (hn : 0 < n) (P : ConvexProductPartition ι m n) (p : ι) :
    cond (rowLaw m n) (P.part p) = cond (rowLaw m n) (mpart P p) := by
  unfold ProbabilityTheory.cond
  rw [measure_congr (mpart_ae hn P p), Measure.restrict_congr_set (mpart_ae hn P p)]

lemma pi_partLaws {ι : Type*} {m n : ℕ} (hn : 0 < n) (P : ConvexProductPartition ι m n) (p : ι) :
    Measure.pi (P.partLaws p) = cond (rowLaw m n) (mpart P p) := by
  have hpr := isProb_scaledGaussian n
  set F' := fun i => toMeasurable (scaledGaussian n) (P.factor p i)
  have hcF : ∀ i, P.partLaws p i = cond (scaledGaussian n) (F' i) := by
    intro i
    unfold ConvexProductPartition.partLaws ProbabilityTheory.cond
    rw [measure_toMeasurable, Measure.restrict_congr_set
      (factor_null hn P p i).toMeasurable_ae_eq.symm]
  have hfin : ∀ i, IsFiniteMeasure (P.partLaws p i) := by
    intro i; unfold ConvexProductPartition.partLaws; infer_instance
  have hsf : ∀ i, SigmaFinite (P.partLaws p i) := fun i => inferInstance
  apply Measure.pi_eq
  intro s hs
  have hQ : MeasurableSet (mpart P p) := mpart_meas P p
  rw [cond_apply hQ, mpart, ← Set.pi_inter_distrib, rowLaw, Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top _ _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hcF i, cond_apply (measurableSet_toMeasurable _ _)]

theorem main {m : ℕ} (hm : 1 ≤ m) (c C : ℝ)
    (hc : 0 < c) (hc1 : c < 1) (hC : 1 ≤ C) (hshort : ShortResidualProperty m c C)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) {ι : Type} [Countable ι]
    (P : ConvexProductPartition ι m (m + 1)) (S : Set ι)
    (hpos : ∀ p ∈ S, 0 < rowLaw m (m + 1) (P.part p))
    (u : ι → E (m + 1)) (hloc : Localizes P S u (t / C)) :
    ∃ B : Set ι, B ⊆ S ∧ P.mass B ≤ ENNReal.ofReal (t / (2 * c)) ∧
      ∀ p ∈ S \ B, projectedFlip (P.partLaws p) (u p) < 1 / 8 := by
  have hn : 0 < m + 1 := by omega
  have hpr := isProb_scaledGaussian (m + 1)
  set ρ := rowLaw m (m + 1) with hρ
  have hρp : IsProbabilityMeasure ρ := by rw [hρ, rowLaw]; infer_instance
  set B := {p | p ∈ S ∧ 1 / 8 ≤ projectedFlip (P.partLaws p) (u p)} with hB
  refine ⟨B, fun p hp => hp.1, ?_, fun p hp => ?_⟩
  swap
  · by_contra h
    exact hp.2 ⟨hp.1, not_lt.mp h⟩
  set r := t / Real.sqrt (m + 1) with hr
  set Ev : Fin m → Set (Fin m → E (m + 1)) := fun i => {A | rowResidual A i ≤ r}
  have hEv : ∀ i, MeasurableSet (Ev i) := fun i =>
    measurableSet_le (measurable_rowResidual i) measurable_const
  -- per-part inequality
  have hper : ∀ p ∈ B, ENNReal.ofReal (c * t) * ρ (P.part p) ≤
      (m : ℝ≥0∞)⁻¹ * ∑ i, ρ (mpart P p ∩ Ev i) := by
    intro p hp
    have hp0 := hpos p hp.1
    have hfac : ∀ i, 0 < scaledGaussian (m + 1) (P.factor p i) := by
      intro i
      have h := hp0
      rw [hρ, rowLaw, ConvexProductPartition.part, Measure.pi_pi] at h
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ i))
    have h24 := fun i => lemma_2_4 (m + 1) hn (P.factor p i) (P.convex_factor p i) (hfac i)
    have hprob : ∀ i, IsProbabilityMeasure (P.partLaws p i) := fun i =>
      cond_isProbabilityMeasure (hfac i).ne'
    have hlc : ∀ i, LogConcaveLaw (P.partLaws p i) := fun i => (h24 i).2.1
    have hcov : ∀ i, CovarianceBound (P.partLaws p i) (1 / (m + 1 : ℝ)) := by
      intro i; have := (h24 i).2.2; push_cast at this; exact this
    obtain ⟨hnorm, hl⟩ := hloc p hp.1 hp0
    have hpi := pi_partLaws hn P p
    rw [cond_mpart hn P p, ← hpi] at hl
    have key := hshort t ht ht1 (P.partLaws p) hprob hlc hcov (u p) hnorm hl hp.2
    rw [hpi] at key
    -- convert
    have hQ := mpart_meas P p
    have ha : ρ (mpart P p) = ρ (P.part p) := measure_congr (mpart_ae hn P p)
    have ha0 : ρ (mpart P p) ≠ 0 := by rw [ha]; exact hp0.ne'
    have hat : ρ (mpart P p) ≠ ⊤ := measure_ne_top _ _
    have hb : ∀ i, (cond ρ (mpart P p)).real {A | rowResidual A i ≤ t / Real.sqrt (m + 1)} =
        (ρ (mpart P p ∩ Ev i)).toReal / (ρ (mpart P p)).toReal := by
      intro i
      rw [Measure.real, cond_apply hQ, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm]
      rfl
    rw [← hρ] at key
    simp only [hb, ← Finset.sum_div] at key
    rw [← ha]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hapos : 0 < (ρ (mpart P p)).toReal := ENNReal.toReal_pos ha0 hat
    have key2 : c * t * (ρ (mpart P p)).toReal ≤
        (∑ i, (ρ (mpart P p ∩ Ev i)).toReal) / m := by
      rw [div_div] at key
      rw [le_div_iff₀ (by positivity)] at key
      rw [le_div_iff₀ hm']; nlinarith
    calc ENNReal.ofReal (c * t) * ρ (mpart P p)
        = ENNReal.ofReal (c * t * (ρ (mpart P p)).toReal) := by
          rw [ENNReal.ofReal_mul (p := c * t) (by positivity), ENNReal.ofReal_toReal hat]
      _ ≤ ENNReal.ofReal ((∑ i, (ρ (mpart P p ∩ Ev i)).toReal) / m) :=
          ENNReal.ofReal_le_ofReal key2
      _ = (m : ℝ≥0∞)⁻¹ * ∑ i, ρ (mpart P p ∩ Ev i) := by
          rw [ENNReal.ofReal_div_of_pos hm', ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm,
            ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
  -- disjoint union bound
  have hunion : ∀ i, ∑' p : B, ρ (mpart P p ∩ Ev i) ≤ ρ (Ev i) := by
    intro i
    rw [← measure_iUnion₀]
    · exact measure_mono (Set.iUnion_subset fun p => Set.inter_subset_right)
    · intro p q hpq
      have hne : (p : ι) ≠ q := fun h => hpq (Subtype.ext h)
      have hd := P.disjoint_parts hne
      change ρ ((mpart P p ∩ Ev i) ∩ (mpart P q ∩ Ev i)) = 0
      refine measure_mono_null (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) ?_
      rw [measure_congr ((mpart_ae hn P p).inter (mpart_ae hn P q))]
      have : P.part p ∩ P.part q = ∅ := Set.disjoint_iff_inter_eq_empty.mp hd
      rw [this, measure_empty]
    · exact fun p => ((mpart_meas P p).inter (hEv i)).nullMeasurableSet
  have hEbound : ∀ i, ρ (Ev i) ≤ ENNReal.ofReal (t ^ 2 / 2) := by
    intro i
    refine (resid_bound hm i r (by positivity)).trans (le_of_eq ?_)
    congr 1
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  have htot : ENNReal.ofReal (c * t) * P.mass B ≤ ENNReal.ofReal (t ^ 2 / 2) := by
    unfold ConvexProductPartition.mass
    rw [← ENNReal.tsum_mul_left]
    calc ∑' p : B, ENNReal.ofReal (c * t) * ρ (P.part p)
        ≤ ∑' p : B, (m : ℝ≥0∞)⁻¹ * ∑ i, ρ (mpart P p ∩ Ev i) :=
          ENNReal.tsum_le_tsum fun p => hper p p.2
      _ = (m : ℝ≥0∞)⁻¹ * ∑ i, ∑' p : B, ρ (mpart P p ∩ Ev i) := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      _ ≤ (m : ℝ≥0∞)⁻¹ * ∑ _i : Fin m, ENNReal.ofReal (t ^ 2 / 2) := by
          gcongr with i
          exact (hunion i).trans (hEbound i)
      _ = ENNReal.ofReal (t ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : m ≠ 0)) (ENNReal.natCast_ne_top m),
            one_mul]
  have hct0 : ENNReal.ofReal (c * t) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  rw [← ENNReal.mul_le_mul_iff_right hct0 ENNReal.ofReal_ne_top]
  refine htot.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp


end L32

open MemOracleLB.Optimization in
theorem solution {m : ℕ} (hm : 1 ≤ m) (c C : ℝ)
    (hc : 0 < c) (hc1 : c < 1) (hC : 1 ≤ C) (hshort : ShortResidualProperty m c C)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) {ι : Type} [Countable ι]
    (P : ConvexProductPartition ι m (m + 1)) (S : Set ι)
    (hpos : ∀ p ∈ S, 0 < rowLaw m (m + 1) (P.part p))
    (u : ι → E (m + 1)) (hloc : Localizes P S u (t / C)) :
    ∃ B : Set ι, B ⊆ S ∧ P.mass B ≤ ENNReal.ofReal (t / (2 * c)) ∧
      ∀ p ∈ S \ B, projectedFlip (P.partLaws p) (u p) < 1 / 8 :=
  L32.main hm c C hc hc1 hC hshort t ht ht1 P S hpos u hloc
