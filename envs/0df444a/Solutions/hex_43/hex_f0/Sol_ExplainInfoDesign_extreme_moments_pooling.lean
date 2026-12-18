-- Prove2me | solution 1 for ExplainInfoDesign.extreme_moments_pooling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:59:26.001906+00:00
-- url     : https://prove2.me/submissions/2c0f8ee2-56c6-44c4-a6c1-fd557766ecd7

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace ExplainInfoDesign
namespace SLE

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] {K : ℕ}

noncomputable def mom (F : Measure E) (π : Scheme E K) : Fin K → ℝ × E :=
  fun s => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)

lemma sig_le_one (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  rw [← π.sum_sig θ]
  exact Finset.single_le_sum (fun t _ => π.sig_nonneg t θ) (Finset.mem_univ s)

lemma sig_int (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F :=
  Integrable.of_bound (π.measurable_sig s).aestronglyMeasurable 1
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ)

lemma sigθ_int (F : Measure E) (hint : Integrable (fun θ : E => θ) F) (π : Scheme E K)
    (s : Fin K) : Integrable (fun θ => π.sig s θ • θ) F :=
  hint.bdd_smul 1 (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ)

lemma mom_eq (F : Measure E) (π : Scheme E K) :
    (fun s : Fin K => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) = mom F π := rfl

/-- constant scheme -/
noncomputable def constS (s0 : Fin K) : Scheme E K where
  sig t _ := if t = s0 then 1 else 0
  measurable_sig _ := measurable_const
  sig_nonneg t _ := by split_ifs <;> norm_num
  sum_sig _ := by simp

/-- mixture -/
noncomputable def mixS (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p q : Scheme E K) : Scheme E K where
  sig t θ := a * p.sig t θ + b * q.sig t θ
  measurable_sig t := ((p.measurable_sig t).const_mul a).add ((q.measurable_sig t).const_mul b)
  sig_nonneg t θ := add_nonneg (mul_nonneg ha (p.sig_nonneg t θ)) (mul_nonneg hb (q.sig_nonneg t θ))
  sum_sig θ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_sig, q.sum_sig]
    simpa using hab

/-- relabel along `m` -/
noncomputable def relabelS (m : Fin K → Fin K) (q : Scheme E K) : Scheme E K where
  sig s θ := ∑ t ∈ Finset.univ.filter (fun t => m t = s), q.sig t θ
  measurable_sig s := Finset.measurable_sum _ fun t _ => q.measurable_sig t
  sig_nonneg s θ := Finset.sum_nonneg fun t _ => q.sig_nonneg t θ
  sum_sig θ := by
    rw [← q.sum_sig θ]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp

lemma glue_eval {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hdisj : (I : Set ι).PairwiseDisjoint R) (f : ι → E → ℝ) {j : ι} (hj : j ∈ I) {θ : E}
    (hθ : θ ∈ R j) : ∑ i ∈ I, (R i).indicator (f i) θ = f j θ := by
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hθ _
  · intro i hi hij
    apply indicator_of_notMem
    intro hθi
    exact Set.disjoint_left.1 (hdisj hi hj hij) hθi hθ
  · intro h; exact absurd hj h

/-- glue schemes along a finite measurable partition -/
noncomputable def glueS {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hR : ∀ i ∈ I, MeasurableSet (R i)) (hdisj : (I : Set ι).PairwiseDisjoint R)
    (hcov : ∀ θ, ∃ i ∈ I, θ ∈ R i) (π : ι → Scheme E K) : Scheme E K where
  sig s θ := ∑ i ∈ I, (R i).indicator ((π i).sig s) θ
  measurable_sig s := Finset.measurable_sum _ fun i hi => ((π i).measurable_sig s).indicator (hR i hi)
  sig_nonneg s θ := Finset.sum_nonneg fun i _ =>
    indicator_nonneg (fun θ _ => (π i).sig_nonneg s θ) θ
  sum_sig θ := by
    obtain ⟨j, hj, hθ⟩ := hcov θ
    simp_rw [glue_eval I R hdisj (fun i => (π i).sig _) hj hθ]
    exact (π j).sum_sig θ

lemma glueS_eval {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hR : ∀ i ∈ I, MeasurableSet (R i)) (hdisj : (I : Set ι).PairwiseDisjoint R)
    (hcov : ∀ θ, ∃ i ∈ I, θ ∈ R i) (π : ι → Scheme E K) {j : ι} (hj : j ∈ I) {θ : E}
    (hθ : θ ∈ R j) (s : Fin K) : (glueS I R hR hdisj hcov π).sig s θ = (π j).sig s θ :=
  glue_eval I R hdisj (fun i => (π i).sig s) hj hθ

lemma integral_partition {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hR : ∀ i ∈ I, MeasurableSet (R i)) (hdisj : (I : Set ι).PairwiseDisjoint R)
    (hcov : ∀ θ, ∃ i ∈ I, θ ∈ R i) (F : Measure E) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → G) (hf : Integrable f F) :
    ∫ θ, f θ ∂F = ∑ i ∈ I, ∫ θ in R i, f θ ∂F := by
  have hU : (⋃ i ∈ I, R i) = univ := by
    ext θ; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj, h⟩ := hcov θ; exact ⟨j, hj, h⟩
  rw [← integral_biUnion_finset I hR (fun i hi j hj hij => hdisj hi hj hij)
    (fun i _ => hf.integrableOn), hU, setIntegral_univ]

lemma mom_glue {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hR : ∀ i ∈ I, MeasurableSet (R i)) (hdisj : (I : Set ι).PairwiseDisjoint R)
    (hcov : ∀ θ, ∃ i ∈ I, θ ∈ R i) (π : ι → Scheme E K) (F : Measure E) [IsFiniteMeasure F]
    (hint : Integrable (fun θ : E => θ) F) :
    mom F (glueS I R hR hdisj hcov π) = ∑ i ∈ I, mom (F.restrict (R i)) (π i) := by
  funext s
  rw [Finset.sum_apply]
  simp only [mom, sigProb]
  rw [integral_partition I R hR hdisj hcov F _ (sig_int F _ s),
    integral_partition I R hR hdisj hcov F _ (sigθ_int F hint _ s)]
  rw [Prod.ext_iff]
  constructor
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact setIntegral_congr_fun (hR i hi) fun θ hθ => glueS_eval I R hR hdisj hcov π hi hθ s
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact setIntegral_congr_fun (hR i hi) fun θ hθ => by
      rw [glueS_eval I R hR hdisj hcov π hi hθ s]

lemma mom_partition {ι : Type*} (I : Finset ι) (R : ι → Set E)
    (hR : ∀ i ∈ I, MeasurableSet (R i)) (hdisj : (I : Set ι).PairwiseDisjoint R)
    (hcov : ∀ θ, ∃ i ∈ I, θ ∈ R i) (π : Scheme E K) (F : Measure E) [IsFiniteMeasure F]
    (hint : Integrable (fun θ : E => θ) F) :
    mom F π = ∑ i ∈ I, mom (F.restrict (R i)) π := by
  have := mom_glue I R hR hdisj hcov (fun _ => π) F hint
  rw [← this]
  funext s
  simp only [mom, sigProb]
  congr 1
  · congr 1; funext θ
    obtain ⟨j, hj, hθ⟩ := hcov θ
    rw [glueS_eval I R hR hdisj hcov _ hj hθ]
  · congr 1; funext θ
    obtain ⟨j, hj, hθ⟩ := hcov θ
    rw [glueS_eval I R hR hdisj hcov _ hj hθ]

lemma mom_const (F : Measure E) (s0 : Fin K) :
    mom F (constS s0 : Scheme E K) = Pi.single s0 (F.real univ, ∫ θ, θ ∂F) := by
  funext t
  by_cases h : t = s0
  · subst h; simp [mom, sigProb, constS]
  · simp [mom, sigProb, constS, h]

lemma mom_mix (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (p q : Scheme E K) :
    mom F (mixS a b ha hb hab p q) = a • mom F p + b • mom F q := by
  funext s
  simp only [mom, sigProb, mixS, Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul]
  congr 1
  · rw [integral_add ((sig_int F p s).const_mul a) ((sig_int F q s).const_mul b),
      integral_const_mul, integral_const_mul]
  · simp_rw [add_smul, mul_smul]
    have h1 : Integrable (fun θ => a • p.sig s θ • θ) F := (sigθ_int F hint p s).smul a
    have h2 : Integrable (fun θ => b • q.sig s θ • θ) F := (sigθ_int F hint q s).smul b
    rw [integral_add h1 h2, integral_smul, integral_smul]

lemma mom_relabel (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (m : Fin K → Fin K) (q : Scheme E K) (s : Fin K) :
    mom F (relabelS m q) s = ∑ t ∈ Finset.univ.filter (fun t => m t = s), mom F q t := by
  simp only [mom, sigProb, relabelS]
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  constructor
  · exact integral_finsetSum _ fun t _ => sig_int F q t
  · simp_rw [Finset.sum_smul]
    exact integral_finsetSum _ fun t _ => sigθ_int F hint q t

lemma mom_total (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (q : Scheme E K) : ∑ s, mom F q s = (F.real univ, ∫ θ, θ ∂F) := by
  simp only [mom, sigProb]
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  constructor
  · rw [← integral_finsetSum _ fun t _ => sig_int F q t]
    simp [q.sum_sig]
  · rw [← integral_finsetSum _ fun t _ => sigθ_int F hint q t]
    simp_rw [← Finset.sum_smul, q.sum_sig, one_smul]

end Basic


section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {K : ℕ}

lemma ae_mem (Θ : Set E) (F : Measure E) (hF : F Θᶜ = 0) : ∀ᵐ θ ∂F, θ ∈ Θ := ae_iff.2 hF

lemma int_id (Θ : Set E) (hΘk : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F]
    (hF : F Θᶜ = 0) : Integrable (fun θ : E => θ) F := by
  obtain ⟨C, hC⟩ := hΘk.isBounded.exists_norm_le
  exact Integrable.of_bound continuous_id.aestronglyMeasurable C
    ((ae_mem Θ F hF).mono fun θ hθ => hC θ hθ)

lemma tie_null [(volume : Measure E).IsAddHaarMeasure] (Λ : (ℝ × E) →L[ℝ] ℝ)
    (hΛ : ∃ θ, Λ (1, θ) ≠ 0) : (volume : Measure E) {θ | Λ (1, θ) = 0} = 0 := by
  set ℓ : E →ₗ[ℝ] ℝ := (Λ.comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap with hℓ
  have hsplit : ∀ θ, Λ (1, θ) = Λ (1, 0) + ℓ θ := by
    intro θ
    rw [hℓ]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_coe]
    rw [← map_add]; simp
  by_cases hℓ0 : ℓ = 0
  · obtain ⟨θ0, hθ0⟩ := hΛ
    have : {θ | Λ (1, θ) = 0} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hθ0
      rw [hsplit, hℓ0] at h ⊢
      simpa using h
    rw [this, measure_empty]
  · by_cases hne : {θ | Λ (1, θ) = 0}.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hsub : {θ | Λ (1, θ) = 0} ⊆ (AffineSubspace.mk' p (LinearMap.ker ℓ) : Set E) := by
        intro θ hθ
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
        have h1 := hsplit θ
        have h2 := hsplit p
        simp only [mem_ofPred_eq] at hθ hp
        linarith
      refine measure_mono_null hsub ?_
      apply Measure.addHaar_affineSubspace
      intro htop
      have := congrArg AffineSubspace.direction htop
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
      exact hℓ0 (LinearMap.ker_eq_top.1 this)
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty]

lemma tie_null_F [(volume : Measure E).IsAddHaarMeasure] (F : Measure E) (hFac : F ≪ volume)
    (Λ : (ℝ × E) →L[ℝ] ℝ) (hΛ : ∃ θ, Λ (1, θ) ≠ 0) : F {θ | Λ (1, θ) = 0} = 0 :=
  hFac (tie_null Λ hΛ)

lemma int_pair (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F) :
    Integrable (fun θ : E => ((1 : ℝ), θ)) F :=
  (integrable_const (1 : ℝ)).prodMk hint

lemma span_top [(volume : Measure E).IsAddHaarMeasure] (F : Measure E) [IsFiniteMeasure F]
    (hFac : F ≪ volume) (hint : Integrable (fun θ : E => θ) F) (hF0 : F ≠ 0) :
    Submodule.span ℝ {v : ℝ × E | ∃ B, MeasurableSet B ∧ v = (F.real B, ∫ θ in B, θ ∂F)} = ⊤ := by
  by_contra h
  obtain ⟨ℓ, hℓ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  set Λ : (ℝ × E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ with hΛ
  have hΛℓ : ∀ v, Λ v = ℓ v := fun v => rfl
  have hB : ∀ B, MeasurableSet B → ∫ θ in B, Λ (1, θ) ∂F = 0 := by
    intro B hBm
    rw [ContinuousLinearMap.integral_comp_comm Λ (int_pair F hint).integrableOn,
      integral_pair (integrable_const _) hint.integrableOn, setIntegral_const, smul_eq_mul, mul_one,
      hΛℓ]
    exact hle (Submodule.subset_span ⟨B, hBm, rfl⟩)
  have hae : (fun θ => Λ (1, θ)) =ᵐ[F] 0 :=
    ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun B _ _ => (Λ.integrable_comp (int_pair F hint)).integrableOn) (fun B hBm _ => hB B hBm)
  have hex : ∃ θ, Λ (1, θ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hℓ0
    apply LinearMap.ext
    rintro ⟨a, v⟩
    have e1 : (a, v) = a • ((1 : ℝ), (0 : E)) + ((1 : ℝ), v) - ((1 : ℝ), (0 : E)) := by
      ext <;> simp
    rw [LinearMap.zero_apply, ← hΛℓ, e1, map_sub, map_add, map_smul, hall, hall v]
    simp
  have h1 := tie_null_F F hFac Λ hex
  have h2 : F {θ | Λ (1, θ) ≠ 0} = 0 :=
    ae_iff.1 (hae.mono fun θ hθ => by simpa using hθ)
  apply hF0
  rw [← Measure.measure_univ_eq_zero]
  have : (univ : Set E) = {θ | Λ (1, θ) = 0} ∪ {θ | Λ (1, θ) ≠ 0} := by
    ext θ; simp [em]
  rw [this]
  exact measure_union_null h1 h2

lemma mean_mem (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (C : Set E) (hCc : Convex ℝ C) (hCcl : IsClosed C) (hC : ∀ᵐ θ ∂F, θ ∈ C) (w : E → ℝ)
    (hw : Measurable w) (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∀ θ, w θ ≤ 1) (hpos : 0 < ∫ θ, w θ ∂F) :
    (∫ θ, w θ ∂F)⁻¹ • ∫ θ, w θ • θ ∂F ∈ C := by
  by_contra hm
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hCc hCcl hm
  have hwi : Integrable w F := Integrable.of_bound hw.aestronglyMeasurable 1
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (hw0 θ)]; exact hw1 θ)
  have hwθ : Integrable (fun θ => w θ • θ) F := hint.bdd_smul 1 hw.aestronglyMeasurable
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs, abs_of_nonneg (hw0 θ)]; exact hw1 θ)
  have hnn : 0 ≤ ∫ θ, (u * w θ - f (w θ • θ)) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [hC] with θ hθ
    have := hfu θ hθ
    rw [map_smul, smul_eq_mul]
    simp only [Pi.zero_apply]
    nlinarith [hw0 θ]
  rw [integral_sub (hwi.const_mul u) (f.integrable_comp hwθ), integral_const_mul,
    ContinuousLinearMap.integral_comp_comm f hwθ] at hnn
  set I := ∫ θ, w θ ∂F
  have heq : ∫ θ, w θ • θ ∂F = I • (I⁻¹ • ∫ θ, w θ • θ ∂F) := by
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [heq, map_smul, smul_eq_mul] at hnn
  nlinarith

lemma isPooling_of_fintype {d : ℕ} {Θ : Set E} {F : Measure E} {π : Scheme E K} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : ι → Set E) (part : Fin K → ι) (h1 : ∀ i, Convex ℝ (P i))
    (h2 : ∀ i, P i ⊆ Θ) (h3 : Θ ⊆ ⋃ i, P i) (h4 : ∀ i j, i ≠ j → F (P i ∩ P j) = 0)
    (h5 : ∀ s, ∀ᵐ θ ∂F, θ ∉ P (part s) → π.sig s θ = 0)
    (h6 : ∀ i, (Finset.univ.filter (fun s : Fin K => part s = i ∧ 0 < sigProb F π s)).card ≤ d)
    (h7 : ∀ s, 0 < sigProb F π s → postMean F π s ∈ P (part s)) : IsPooling d Θ F π := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => P (e.symm k), fun s => e (part s), fun k => h1 _,
    fun k => h2 _, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h3 hθ)
    exact mem_iUnion.2 ⟨e i, by simpa using hi⟩
  · intro k l hkl
    exact h4 _ _ (fun h => hkl (e.symm.injective h))
  · intro s; simpa using h5 s
  · intro k
    convert h6 (e.symm k) using 3
    simp [← Equiv.eq_symm_apply]
  · intro s hs; simpa using h7 s hs

lemma pooling_single (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (F : Measure E)
    [IsFiniteMeasure F] (hF : F Θᶜ = 0) (d : ℕ) (π : Scheme E K)
    (hcount : (Finset.univ.filter (fun s => 0 < sigProb F π s)).card ≤ d) :
    IsPooling d Θ F π := by
  classical
  refine isPooling_of_fintype (ι := Unit) (fun _ => Θ) (fun _ => ()) (fun _ => hΘc)
    (fun _ => subset_rfl) (fun θ hθ => mem_iUnion.2 ⟨(), hθ⟩) (fun i j h => absurd rfl h)
    (fun s => (ae_mem Θ F hF).mono fun θ hθ h => absurd hθ h) (fun i => by simpa using hcount)
    (fun s hs => ?_)
  exact mean_mem F (int_id Θ hΘk F hF) Θ hΘc hΘk.isClosed (ae_mem Θ F hF) (π.sig s)
    (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) hs

end Analysis

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] {K : ℕ}

def Lset (μ : Fin K → E) : Set (Fin K → ℝ × E) := {y | ∀ s, (y s).2 = (y s).1 • μ s}

def Phi (F : Measure E) (μ : Fin K → E) : Set (Fin K → ℝ × E) := range (mom F) ∩ Lset μ

lemma Lset_add {μ : Fin K → E} {a b : Fin K → ℝ × E} (ha : a ∈ Lset μ) (hb : b ∈ Lset μ) :
    a + b ∈ Lset μ := by
  intro s; simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, add_smul, ha s, hb s]

lemma Lset_sub {μ : Fin K → E} {a b : Fin K → ℝ × E} (ha : a ∈ Lset μ) (hb : b ∈ Lset μ) :
    a - b ∈ Lset μ := by
  intro s; simp only [Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, sub_smul, ha s, hb s]

lemma Lset_smul {μ : Fin K → E} {a : Fin K → ℝ × E} (c : ℝ) (ha : a ∈ Lset μ) :
    c • a ∈ Lset μ := by
  intro s; simp only [Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_smul, ha s]

noncomputable def glue2 (R : Set E) (hR : MeasurableSet R) (p q : Scheme E K) : Scheme E K where
  sig s θ := R.indicator (p.sig s) θ + Rᶜ.indicator (q.sig s) θ
  measurable_sig s := ((p.measurable_sig s).indicator hR).add ((q.measurable_sig s).indicator hR.compl)
  sig_nonneg s θ := add_nonneg (indicator_nonneg (fun θ _ => p.sig_nonneg s θ) θ)
    (indicator_nonneg (fun θ _ => q.sig_nonneg s θ) θ)
  sum_sig θ := by
    by_cases h : θ ∈ R
    · have h' : θ ∉ Rᶜ := fun h2 => h2 h
      simp only [indicator_of_mem h, indicator_of_notMem h', add_zero]
      exact p.sum_sig θ
    · have h' : θ ∈ Rᶜ := h
      simp only [indicator_of_mem h', indicator_of_notMem h, zero_add]
      exact q.sum_sig θ

lemma mom_split (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (R : Set E) (hR : MeasurableSet R) (q : Scheme E K) :
    mom F q = mom (F.restrict R) q + mom (F.restrict Rᶜ) q := by
  funext s
  simp only [mom, sigProb, Pi.add_apply, Prod.mk_add_mk]
  rw [integral_add_compl hR (sig_int F q s), integral_add_compl hR (sigθ_int F hint q s)]

lemma mom_glue2 (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (R : Set E) (hR : MeasurableSet R) (p q : Scheme E K) :
    mom F (glue2 R hR p q) = mom (F.restrict R) p + mom (F.restrict Rᶜ) q := by
  rw [mom_split F hint R hR]
  congr 1
  · funext s
    simp only [mom, sigProb]
    congr 1
    · exact setIntegral_congr_fun hR fun θ hθ => by
        have h' : θ ∉ Rᶜ := fun h2 => h2 hθ
        simp [glue2, indicator_of_mem hθ, indicator_of_notMem h']
    · exact setIntegral_congr_fun hR fun θ hθ => by
        have h' : θ ∉ Rᶜ := fun h2 => h2 hθ
        simp [glue2, indicator_of_mem hθ, indicator_of_notMem h']
  · funext s
    simp only [mom, sigProb]
    congr 1
    · exact setIntegral_congr_fun hR.compl fun θ hθ => by
        have h' : θ ∉ R := hθ
        simp [glue2, indicator_of_mem hθ, indicator_of_notMem h']
    · exact setIntegral_congr_fun hR.compl fun θ hθ => by
        have h' : θ ∉ R := hθ
        simp [glue2, indicator_of_mem hθ, indicator_of_notMem h']

lemma extreme_restrict (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (μ : Fin K → E) (q : Scheme E K) (hx : mom F q ∈ extremePoints ℝ (Phi F μ)) (R : Set E)
    (hR : MeasurableSet R) (hL : mom (F.restrict R) q ∈ Lset μ) :
    mom (F.restrict R) q ∈ extremePoints ℝ (Phi (F.restrict R) μ) := by
  rw [mem_extremePoints_iff_left] at hx ⊢
  refine ⟨⟨⟨q, rfl⟩, hL⟩, ?_⟩
  rintro a ⟨⟨qa, rfl⟩, haL⟩ b ⟨⟨qb, rfl⟩, hbL⟩ hab
  set c := mom (F.restrict Rᶜ) q with hc
  have hsplit := mom_split F hint R hR q
  have hcL : c ∈ Lset μ := by
    have : c = mom F q - mom (F.restrict R) q := by rw [hsplit]; abel
    rw [this]; exact Lset_sub hx.1.2 hL
  have hA : mom F (glue2 R hR qa q) ∈ Phi F μ :=
    ⟨⟨_, rfl⟩, by rw [mom_glue2 F hint]; exact Lset_add haL hcL⟩
  have hB : mom F (glue2 R hR qb q) ∈ Phi F μ :=
    ⟨⟨_, rfl⟩, by rw [mom_glue2 F hint]; exact Lset_add hbL hcL⟩
  have hseg : mom F q ∈ openSegment ℝ (mom F (glue2 R hR qa q)) (mom F (glue2 R hR qb q)) := by
    obtain ⟨u, v, hu, hv, huv, he⟩ := hab
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [mom_glue2 F hint, mom_glue2 F hint, hsplit, ← he, smul_add, smul_add,
      add_add_add_comm, ← add_smul, huv, one_smul]
  have := hx.2 _ hA _ hB hseg
  rw [mom_glue2 F hint, hsplit] at this
  exact add_right_cancel this

lemma sig_ae_zero (F : Measure E) [IsFiniteMeasure F] (q : Scheme E K) (s : Fin K)
    (h : sigProb F q s = 0) : ∀ᵐ θ ∂F, q.sig s θ = 0 := by
  have := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun θ => q.sig_nonneg s θ)
    (sig_int F q s)).1 h
  exact this

lemma mom_zero_of_ae (F : Measure E) (q : Scheme E K) (s : Fin K)
    (h : ∀ᵐ θ ∂F, q.sig s θ = 0) : mom F q s = 0 := by
  simp only [mom, sigProb, Prod.mk_eq_zero]
  constructor
  · exact integral_eq_zero_of_ae (h.mono fun θ hθ => by simp [hθ])
  · exact integral_eq_zero_of_ae (h.mono fun θ hθ => by simp [hθ])

end Ext

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {K : ℕ}

theorem step (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (μ : Fin K → E) (d : ℕ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (hFac : F ≪ volume)
    (A : Finset (Fin K)) (q : Scheme E K) (hx : mom F q ∈ extremePoints ℝ (Phi F μ))
    (hA : ∀ s ∉ A, mom F q s = 0) (Λ : Fin K → (ℝ × E) →L[ℝ] ℝ)
    (hopt : ∀ q' : Scheme E K, ∫ θ, ∑ s, q'.sig s θ * Λ s (1, θ) ∂F ≤
      ∫ θ, ∑ s, q.sig s θ * Λ s (1, θ) ∂F)
    (hout : ∀ s ∉ A, ∃ t ∈ A, ∀ θ, Λ s (1, θ) = Λ t (1, θ))
    (hsplit : ∃ s0 ∈ A, ∃ s1 ∈ A, ∃ θ, Λ s0 (1, θ) ≠ Λ s1 (1, θ))
    (IH : ∀ (F' : Measure E) [IsFiniteMeasure F'], F' Θᶜ = 0 → F' ≪ volume →
      ∀ (A' : Finset (Fin K)), A'.card < A.card →
      ∀ x' ∈ extremePoints ℝ (Phi F' μ), (∀ s ∉ A', x' s = 0) →
      ∃ π : Scheme E K, mom F' π = x' ∧ IsPooling d Θ F' π) :
    ∃ π : Scheme E K, mom F π = mom F q ∧ IsPooling d Θ F π := by
  classical
  set x := mom F q with hxdef
  have hint := int_id Θ hΘk F hF
  set g : Fin K → E → ℝ := fun s θ => Λ s (1, θ) with hgdef
  have hgc : ∀ s, Continuous (g s) := fun s =>
    (Λ s).continuous.comp (continuous_const.prodMk continuous_id)
  have hgm : ∀ s, Measurable (g s) := fun s => (hgc s).measurable
  have hgint : ∀ s, Integrable (g s) F := fun s => (Λ s).integrable_comp (int_pair F hint)
  obtain ⟨s0, hs0, s1, hs1, θ01, hθ01⟩ := hsplit
  have hg01 : g s0 ≠ g s1 := fun h => hθ01 (congrFun h θ01)
  -- representatives
  set B := A.filter (fun r => ∀ t ∈ A, g t = g r → r ≤ t) with hBdef
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hBrepA : ∀ s ∈ A, ∃ r ∈ B, g r = g s := by
    intro s hs
    have hne : (A.filter (fun t => g t = g s)).Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
    have hr := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hr
    refine ⟨_, Finset.mem_filter.2 ⟨hr.1, fun t ht hgt => Finset.min'_le _ _
      (Finset.mem_filter.2 ⟨ht, hgt.trans hr.2⟩)⟩, hr.2⟩
  have hBrep : ∀ s, ∃ r ∈ B, g r = g s := by
    intro s
    by_cases hs : s ∈ A
    · exact hBrepA s hs
    · obtain ⟨t, ht, hst⟩ := hout s hs
      obtain ⟨r, hr, hrt⟩ := hBrepA t ht
      exact ⟨r, hr, hrt.trans (funext hst).symm⟩
  have hBinj : ∀ r ∈ B, ∀ r' ∈ B, g r = g r' → r = r' := by
    intro r hr r' hr' h
    rw [Finset.mem_filter] at hr hr'
    exact le_antisymm (hr.2 r' hr'.1 h.symm) (hr'.2 r hr.1 h)
  have hBne : B.Nonempty := by obtain ⟨r, hr, _⟩ := hBrep s0; exact ⟨r, hr⟩
  set Gm : E → ℝ := fun θ => B.sup' hBne (fun r => g r θ) with hGmdef
  have hGm : Measurable Gm := by
    have := Finset.measurable_sup' hBne (f := g) (fun r _ => hgm r)
    convert this using 1
    funext θ; rw [Finset.sup'_apply]
  have hle : ∀ s θ, g s θ ≤ Gm θ := by
    intro s θ; obtain ⟨r, hr, hrs⟩ := hBrep s
    rw [← hrs]; exact Finset.le_sup' (fun r => g r θ) hr
  -- regions
  set R : Fin K → Set E := fun r => {θ | g r θ = Gm θ ∧ ∀ t ∈ B, t < r → g t θ < Gm θ} with hRdef
  have hRm : ∀ r, MeasurableSet (R r) := by
    intro r
    have : R r = {θ | g r θ = Gm θ} ∩ ⋂ t ∈ B.filter (· < r), {θ | g t θ < Gm θ} := by
      ext θ; simp [R]
    rw [this]
    exact (measurableSet_eq_fun (hgm r) hGm).inter
      (Finset.measurableSet_biInter _ fun t _ => measurableSet_lt (hgm t) hGm)
  have hRdisj : ∀ r ∈ B, ∀ r' ∈ B, r ≠ r' → Disjoint (R r) (R r') := by
    intro r hr r' hr' hne
    rw [Set.disjoint_left]
    intro θ h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact (h2.2 r hr h).ne h1.1
    · exact (h1.2 r' hr' h).ne h2.1
  have hRcov : ∀ θ, ∃ r ∈ B, θ ∈ R r := by
    intro θ
    obtain ⟨r0, hr0, hr0e⟩ := Finset.exists_mem_eq_sup' hBne (fun r => g r θ)
    have hne : (B.filter (fun r => g r θ = Gm θ)).Nonempty :=
      ⟨r0, Finset.mem_filter.2 ⟨hr0, hr0e.symm⟩⟩
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    refine ⟨_, hm.1, hm.2, fun t ht hlt => lt_of_le_of_ne (hle t θ) fun heq => ?_⟩
    exact absurd (Finset.min'_le _ t (Finset.mem_filter.2 ⟨ht, heq⟩)) (not_le.2 hlt)
  have hRmax : ∀ r θ, θ ∈ R r → g r θ = Gm θ := fun r θ h => h.1
  -- subtype indexing
  have hdisjB : ((Finset.univ : Finset {r // r ∈ B}) : Set {r // r ∈ B}).PairwiseDisjoint
      (fun r => R r.1) := by
    intro r _ r' _ hne
    exact hRdisj r.1 r.2 r'.1 r'.2 (fun h => hne (Subtype.ext h))
  have hcovB : ∀ θ, ∃ r ∈ (Finset.univ : Finset {r // r ∈ B}), θ ∈ R r.1 := by
    intro θ; obtain ⟨r, hr, h⟩ := hRcov θ; exact ⟨⟨r, hr⟩, Finset.mem_univ _, h⟩
  have hRmB : ∀ r ∈ (Finset.univ : Finset {r // r ∈ B}), MeasurableSet (R r.1) :=
    fun r _ => hRm r.1
  -- selection scheme and optimality
  set qsel : Scheme E K := glueS Finset.univ (fun r : {r // r ∈ B} => R r.1) hRmB hdisjB hcovB
    (fun r => constS r.1) with hqsel
  have hselval : ∀ θ, ∑ s, qsel.sig s θ * g s θ = Gm θ := by
    intro θ
    obtain ⟨r, hr, hθ⟩ := hRcov θ
    have : ∀ s, qsel.sig s θ = (constS r : Scheme E K).sig s θ := fun s =>
      glueS_eval Finset.univ (fun r : {r // r ∈ B} => R r.1) hRmB hdisjB hcovB _
        (j := ⟨r, hr⟩) (Finset.mem_univ _) hθ s
    simp_rw [this]
    simp only [constS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hθ.1
  have hsumint : ∀ q' : Scheme E K, Integrable (fun θ => ∑ s, q'.sig s θ * g s θ) F := by
    intro q'
    refine integrable_finsetSum _ fun s _ => ?_
    exact (hgint s).bdd_mul (q'.measurable_sig s).aestronglyMeasurable
      (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (q'.sig_nonneg s θ)]; exact sig_le_one q' s θ)
  have hGint : Integrable Gm F := (hsumint qsel).congr (ae_of_all _ hselval)
  have hD : ∀ θ, ∑ s, q.sig s θ * g s θ ≤ Gm θ := by
    intro θ
    calc ∑ s, q.sig s θ * g s θ ≤ ∑ s, q.sig s θ * Gm θ :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle s θ) (q.sig_nonneg s θ)
      _ = Gm θ := by rw [← Finset.sum_mul, q.sum_sig, one_mul]
  have hDae : ∀ᵐ θ ∂F, Gm θ - ∑ s, q.sig s θ * g s θ = 0 := by
    have h1 := hopt qsel
    have h2 : ∫ θ, ∑ s, qsel.sig s θ * g s θ ∂F = ∫ θ, Gm θ ∂F := by simp_rw [hselval]
    have hnn : 0 ≤ᵐ[F] fun θ => Gm θ - ∑ s, q.sig s θ * g s θ :=
      ae_of_all _ fun θ => sub_nonneg.2 (hD θ)
    have hi : Integrable (fun θ => Gm θ - ∑ s, q.sig s θ * g s θ) F := hGint.sub (hsumint q)
    have h3 : ∫ θ, (Gm θ - ∑ s, q.sig s θ * g s θ) ∂F = 0 := by
      apply le_antisymm
      · rw [integral_sub hGint (hsumint q)]
        have : ∫ θ, ∑ s, qsel.sig s θ * Λ s (1, θ) ∂F = ∫ θ, ∑ s, qsel.sig s θ * g s θ ∂F := rfl
        rw [this, h2] at h1
        linarith
      · exact integral_nonneg_of_ae hnn
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h3
    exact this
  have hsupp : ∀ᵐ θ ∂F, ∀ s, q.sig s θ ≠ 0 → g s θ = Gm θ := by
    filter_upwards [hDae] with θ hθ
    intro s hs
    have heq : Gm θ - ∑ s, q.sig s θ * g s θ = ∑ s, q.sig s θ * (Gm θ - g s θ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_sig, one_mul]
    rw [heq] at hθ
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (q.sig_nonneg t θ) (sub_nonneg.2 (hle t θ)))).1 hθ s (Finset.mem_univ _)
    rcases mul_eq_zero.1 hall with h | h
    · exact absurd h hs
    · linarith
  have hnotie : ∀ᵐ θ ∂F, ∀ s t, g s θ = g t θ → g s = g t := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
    by_cases hst : g s = g t
    · exact ae_of_all _ fun θ _ => hst
    · have hex : ∃ θ, (Λ s - Λ t) (1, θ) ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hst; funext θ
        have := hc θ
        simp only [ContinuousLinearMap.sub_apply] at this
        simp only [g]; linarith
      have h0 := tie_null_F F hFac (Λ s - Λ t) hex
      rw [ae_iff]
      refine measure_mono_null (fun θ hθ => ?_) h0
      simp only [mem_ofPred_eq, _root_.not_imp] at hθ ⊢
      simp only [ContinuousLinearMap.sub_apply]
      have := hθ.1
      simp only [g] at this
      linarith
  have hzero : ∀ᵐ θ ∂F, ∀ s, s ∉ A → q.sig s θ = 0 := by
    rw [ae_all_iff]; intro s
    by_cases hs : s ∈ A
    · exact ae_of_all _ fun θ h => absurd hs h
    · have := sig_ae_zero F q s (congrArg Prod.fst (hA s hs))
      exact this.mono fun θ h _ => h
  have hgood : ∀ᵐ θ ∂F, θ ∈ Θ ∧ (∀ s, q.sig s θ ≠ 0 → s ∈ A ∧ g s θ = Gm θ) ∧
      (∀ s t, g s θ = g t θ → g s = g t) := by
    filter_upwards [ae_mem Θ F hF, hsupp, hnotie, hzero] with θ h1 h2 h3 h4
    refine ⟨h1, fun s hs => ⟨?_, h2 s hs⟩, h3⟩
    by_contra hA'
    exact hs (h4 s hA')
  have hzeroR : ∀ r ∈ B, ∀ s, ¬ (s ∈ A ∧ g s = g r) →
      ∀ᵐ θ ∂F.restrict (R r), q.sig s θ = 0 := by
    intro r hr s hc
    rw [ae_restrict_iff' (hRm r)]
    filter_upwards [hgood] with θ hθ hθR
    by_contra hne
    obtain ⟨hsA, hgs⟩ := hθ.2.1 s hne
    exact hc ⟨hsA, hθ.2.2 s r (hgs.trans (hRmax r θ hθR).symm)⟩
  -- components
  set xr : Fin K → Fin K → ℝ × E := fun r s => if s ∈ A ∧ g s = g r then x s else 0 with hxrdef
  have hmomR : ∀ r ∈ B, mom (F.restrict (R r)) q = xr r := by
    intro r hr
    funext s
    by_cases hc : s ∈ A ∧ g s = g r
    · simp only [xr, if_pos hc]
      have := congrFun (mom_partition Finset.univ (fun r : {r // r ∈ B} => R r.1) hRmB hdisjB
        hcovB q F hint) s
      rw [Finset.sum_apply] at this
      rw [hxdef, this, Finset.sum_eq_single (⟨r, hr⟩ : {r // r ∈ B})]
      · intro r' _ hne
        apply mom_zero_of_ae
        apply hzeroR r'.1 r'.2 s
        rintro ⟨_, h2⟩
        exact hne (Subtype.ext (hBinj r'.1 r'.2 r hr (h2.symm.trans hc.2)))
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [xr, if_neg hc]
      exact mom_zero_of_ae _ _ _ (hzeroR r hr s hc)
  have hxsum : ∀ s, ∑ r : {r // r ∈ B}, xr r.1 s = x s := by
    intro s
    by_cases hs : s ∈ A
    · obtain ⟨r, hr, hrs⟩ := hBrep s
      rw [Finset.sum_eq_single (⟨r, hr⟩ : {r // r ∈ B})]
      · simp only [xr, if_pos (And.intro hs hrs.symm)]
      · intro r' _ hne
        simp only [xr]
        rw [if_neg]
        rintro ⟨_, h2⟩
        exact hne (Subtype.ext (hBinj r'.1 r'.2 r hr (h2.symm.trans hrs.symm)))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hA s hs]
      exact Finset.sum_eq_zero fun r _ => by simp only [xr]; rw [if_neg]; exact fun h => hs h.1
  have hxL : x ∈ Lset μ := hx.1.2
  have hxrL : ∀ r, xr r ∈ Lset μ := by
    intro r s
    by_cases hc : s ∈ A ∧ g s = g r
    · simp only [xr, if_pos hc]; exact hxL s
    · simp only [xr, if_neg hc]; simp
  have hxr_ext : ∀ r ∈ B, xr r ∈ extremePoints ℝ (Phi (F.restrict (R r)) μ) := by
    intro r hr
    rw [← hmomR r hr]
    exact extreme_restrict F hint μ q hx (R r) (hRm r) (by rw [hmomR r hr]; exact hxrL r)
  have hcard : ∀ r, (A.filter (fun s => g s = g r)).card < A.card := by
    intro r
    apply Finset.card_lt_card
    rw [Finset.filter_ssubset]
    by_cases h0 : g s0 = g r
    · exact ⟨s1, hs1, fun h1 => hg01 (h0.trans h1.symm)⟩
    · exact ⟨s0, hs0, h0⟩
  have hrec : ∀ r : {r // r ∈ B}, ∃ π : Scheme E K, mom (F.restrict (R r.1)) π = xr r.1 ∧
      IsPooling d Θ (F.restrict (R r.1)) π := by
    intro r
    refine IH (F.restrict (R r.1)) ?_ ?_ (A.filter (fun s => g s = g r.1)) (hcard r.1) (xr r.1)
      (hxr_ext r.1 r.2) ?_
    · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hF.le) zero_le
    · exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hFac
    · intro s hs
      simp only [xr]
      rw [if_neg]
      intro h; exact hs (Finset.mem_filter.2 h)
  choose π hπmom hπpool using hrec
  simp only [IsPooling] at hπpool
  choose n P part hP1 hP2 hP3 hP4 hP5 hP6 hP7 using hπpool
  choose ρ hρB hρg using hBrep
  set pg := glueS Finset.univ (fun r : {r // r ∈ B} => R r.1) hRmB hdisjB hcovB π with hpg
  have hpg_eval : ∀ (r : {r // r ∈ B}) θ, θ ∈ R r.1 → ∀ s, pg.sig s θ = (π r).sig s θ :=
    fun r θ hθ s => glueS_eval Finset.univ (fun r : {r // r ∈ B} => R r.1) hRmB hdisjB hcovB π
      (Finset.mem_univ r) hθ s
  have hpg_mom : mom F pg = x := by
    rw [hpg, mom_glue _ _ _ _ _ _ F hint]
    funext s
    rw [Finset.sum_apply]
    simp_rw [hπmom]
    exact hxsum s
  have hpg_s : ∀ s, mom F pg s = mom (F.restrict (R (ρ s))) (π ⟨ρ s, hρB s⟩) s := by
    intro s
    have h := hπmom ⟨ρ s, hρB s⟩
    dsimp only at h
    rw [hpg_mom, h]
    simp only [xr]
    by_cases hs : s ∈ A
    · rw [if_pos ⟨hs, (hρg s).symm⟩]
    · rw [if_neg (fun h => hs h.1), hA s hs]
  set C : Fin K → Set E := fun r => Θ ∩ ⋂ t ∈ B, {θ | g t θ ≤ g r θ} with hCdef
  have hCconv : ∀ r, Convex ℝ (C r) := by
    intro r
    refine hΘc.inter (convex_iInter₂ fun t _ => ?_)
    intro a ha b hb u v hu hv huv
    simp only [mem_ofPred_eq] at ha hb ⊢
    have e : ((1 : ℝ), u • a + v • b) = u • ((1 : ℝ), a) + v • ((1 : ℝ), b) := by
      ext <;> simp [huv]
    simp only [g] at ha hb ⊢
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]
  have hCclosed : ∀ r, IsClosed (C r) := fun r =>
    hΘk.isClosed.inter (isClosed_biInter fun t _ => isClosed_le (hgc t) (hgc r))
  have hRC : ∀ r θ, θ ∈ Θ → θ ∈ R r → θ ∈ C r := fun r θ hθ hR =>
    ⟨hθ, mem_iInter₂.2 fun t _ => (hle t θ).trans_eq (hRmax r θ hR).symm⟩
  have hCC : ∀ r ∈ B, ∀ r' ∈ B, r ≠ r' → F (C r ∩ C r') = 0 := by
    intro r hr r' hr' hne
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hgood] with θ hθ hmem
    obtain ⟨h1, h2⟩ := hmem
    have a1 : g r' θ ≤ g r θ := mem_iInter₂.1 h1.2 r' hr'
    have a2 : g r θ ≤ g r' θ := mem_iInter₂.1 h2.2 r hr
    exact hne (hBinj r hr r' hr' (hθ.2.2 r r' (le_antisymm a2 a1)))
  have hCR : ∀ r ∈ B, F (C r \ R r) = 0 := by
    intro r hr
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hgood] with θ hθ hmem
    obtain ⟨h1, h2⟩ := hmem
    obtain ⟨r'', hr'', h3⟩ := hRcov θ
    have hne : r'' ≠ r := fun h => h2 (h ▸ h3)
    have a1 : g r'' θ ≤ g r θ := mem_iInter₂.1 h1.2 r'' hr''
    have a2 : g r θ ≤ g r'' θ := (hle r θ).trans_eq (hRmax r'' θ h3).symm
    exact hne (hBinj r'' hr'' r hr (hθ.2.2 r'' r (le_antisymm a1 a2)))
  have hpart_ae : ∀ p : E → Prop, (∀ r : {r // r ∈ B}, ∀ᵐ θ ∂F.restrict (R r.1), p θ) →
      ∀ᵐ θ ∂F, p θ := by
    intro p h
    have h' : ∀ r : {r // r ∈ B}, ∀ᵐ θ ∂F, θ ∈ R r.1 → p θ := fun r =>
      (ae_restrict_iff' (hRm r.1)).1 (h r)
    filter_upwards [ae_all_iff.2 h'] with θ hθ
    obtain ⟨r, hr, h3⟩ := hRcov θ
    exact hθ ⟨r, hr⟩ h3
  have hπzero : ∀ (r : {r // r ∈ B}) s, r.1 ≠ ρ s →
      ∀ᵐ θ ∂F.restrict (R r.1), (π r).sig s θ = 0 := by
    intro r s hne
    apply sig_ae_zero
    have h1 := congrArg Prod.fst (congrFun (hπmom r) s)
    have h2 : xr r.1 s = 0 := by
      simp only [xr]
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hne (hBinj r.1 r.2 (ρ s) (hρB s) (h.symm.trans (hρg s).symm))
    rw [h2] at h1
    exact h1
  refine ⟨pg, hpg_mom, ?_⟩
  refine isPooling_of_fintype (ι := Σ r : {r // r ∈ B}, Fin (n r))
    (fun i => P i.1 i.2 ∩ C i.1.1) (fun s => ⟨⟨ρ s, hρB s⟩, part ⟨ρ s, hρB s⟩ s⟩)
    (fun i => (hP1 i.1 i.2).inter (hCconv _)) (fun i => inter_subset_left.trans (hP2 i.1 i.2))
    ?_ ?_ ?_ ?_ ?_
  · intro θ hθ
    obtain ⟨r, hr, h3⟩ := hRcov θ
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hP3 ⟨r, hr⟩ hθ)
    exact mem_iUnion.2 ⟨⟨⟨r, hr⟩, j⟩, hj, hRC r θ hθ h3⟩
  · rintro ⟨r, j⟩ ⟨r', j'⟩ hne
    by_cases hrr : r = r'
    · subst hrr
      have hj : j ≠ j' := fun h => hne (by rw [h])
      have h4 := hP4 r j j' hj
      rw [Measure.restrict_apply' (hRm r.1)] at h4
      refine measure_mono_null (t := (P r j ∩ P r j' ∩ R r.1) ∪ (C r.1 \ R r.1)) ?_
        (measure_union_null h4 (hCR r.1 r.2))
      rintro θ ⟨⟨h1, h2⟩, h3, _⟩
      by_cases hθR : θ ∈ R r.1
      · exact Or.inl ⟨⟨h1, h3⟩, hθR⟩
      · exact Or.inr ⟨h2, hθR⟩
    · refine measure_mono_null ?_ (hCC r.1 r.2 r'.1 r'.2 (fun h => hrr (Subtype.ext h)))
      rintro θ ⟨⟨_, h2⟩, _, h4⟩
      exact ⟨h2, h4⟩
  · intro s
    apply hpart_ae
    intro r
    by_cases hr : r.1 = ρ s
    · have hr' : r = ⟨ρ s, hρB s⟩ := Subtype.ext hr
      subst hr'
      filter_upwards [hP5 ⟨ρ s, hρB s⟩ s, ae_restrict_mem (hRm (ρ s)),
        ae_restrict_of_ae (ae_mem Θ F hF)] with θ h5 hθR hθΘ hnot
      rw [hpg_eval ⟨ρ s, hρB s⟩ θ hθR s]
      apply h5
      intro hP
      exact hnot ⟨hP, hRC (ρ s) θ hθΘ hθR⟩
    · filter_upwards [hπzero r s hr, ae_restrict_mem (hRm r.1)] with θ h0 hθR _
      rw [hpg_eval r θ hθR s]
      exact h0
  · rintro ⟨r, j⟩
    refine le_trans (Finset.card_le_card ?_) (hP6 r j)
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨-, hs1, hs2⟩ := hs
    have hsig : sigProb F pg s = sigProb (F.restrict (R (ρ s))) (π ⟨ρ s, hρB s⟩) s :=
      congrArg Prod.fst (hpg_s s)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hs1
    subst h1
    exact ⟨Finset.mem_univ _, eq_of_heq h2, hsig ▸ hs2⟩
  · intro s hs
    have hsig : sigProb F pg s = sigProb (F.restrict (R (ρ s))) (π ⟨ρ s, hρB s⟩) s :=
      congrArg Prod.fst (hpg_s s)
    have hint2 : ∫ θ, pg.sig s θ • θ ∂F =
        ∫ θ, (π ⟨ρ s, hρB s⟩).sig s θ • θ ∂(F.restrict (R (ρ s))) :=
      congrArg Prod.snd (hpg_s s)
    have hpm : postMean F pg s = postMean (F.restrict (R (ρ s))) (π ⟨ρ s, hρB s⟩) s := by
      simp only [postMean]; rw [hsig, hint2]
    rw [hpm]
    refine ⟨hP7 ⟨ρ s, hρB s⟩ s (hsig ▸ hs), ?_⟩
    have hpos : 0 < sigProb (F.restrict (R (ρ s))) (π ⟨ρ s, hρB s⟩) s := hsig ▸ hs
    unfold postMean
    unfold sigProb at hpos ⊢
    exact mean_mem (F.restrict (R (ρ s))) hint.restrict (C (ρ s)) (hCconv _) (hCclosed _)
      (by filter_upwards [ae_restrict_mem (hRm (ρ s)), ae_restrict_of_ae (ae_mem Θ F hF)]
            with θ h1 h2 using hRC _ θ h2 h1)
      _ ((π ⟨ρ s, hρB s⟩).measurable_sig s) ((π ⟨ρ s, hρB s⟩).sig_nonneg s)
      (sig_le_one _ s) hpos

end Step

section Final

open Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {K : ℕ}

def Uset (A : Finset (Fin K)) (s0 : Fin K) : Set (Fin K → ℝ × E) :=
  {z | ∀ s ∈ A, s ≠ s0 → z s = 0}

def Spp (F : Measure E) (A : Finset (Fin K)) (s0 : Fin K) : Set (Fin K → ℝ × E) :=
  range (mom F) + Uset A s0

lemma lam_zero (Λ : (ℝ × E) →L[ℝ] ℝ) (h : ∀ θ, Λ (1, θ) = 0) : Λ = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨a, v⟩
  have e1 : (a, v) = a • ((1 : ℝ), (0 : E)) + ((1 : ℝ), v) - ((1 : ℝ), (0 : E)) := by
    ext <;> simp
  rw [e1, map_sub, map_add, map_smul, h, h v]
  simp

lemma sum_single (z : Fin K → ℝ × E) : ∑ t, Pi.single t (z t) = z := by
  funext i; simp [Finset.sum_apply, Pi.single_apply]

lemma convex_range_mom (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F) :
    Convex ℝ (range (mom F : Scheme E K → _)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  exact ⟨mixS a b ha hb hab p q, mom_mix F hint a b ha hb hab p q⟩

lemma convex_Uset (A : Finset (Fin K)) (s0 : Fin K) : Convex ℝ (Uset (E := E) A s0) := by
  intro a ha b hb u v _ _ _ s hs hne
  simp [ha s hs hne, hb s hs hne]

lemma convex_Spp (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (A : Finset (Fin K)) (s0 : Fin K) : Convex ℝ (Spp F A s0) :=
  (convex_range_mom F hint).add (convex_Uset A s0)

lemma interior_Spp_nonempty (F : Measure E) [IsFiniteMeasure F] (hFac : F ≪ volume)
    (hint : Integrable (fun θ : E => θ) F) (hF0 : F ≠ 0) (A : Finset (Fin K)) (s0 : Fin K) :
    (interior (Spp F A s0)).Nonempty := by
  classical
  have hmem0 : mom F (constS s0 : Scheme E K) ∈ Spp F A s0 :=
    Set.mem_add.2 ⟨_, ⟨_, rfl⟩, 0, fun s _ _ => rfl, add_zero _⟩
  rw [(convex_Spp F hint A s0).interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k := ℝ) (V := Fin K → ℝ × E) (hs := ⟨_, hmem0⟩)]
  set W := vectorSpan ℝ (Spp F A s0) with hW
  have hU : ∀ u ∈ Uset (E := E) A s0, u ∈ W := by
    intro u hu
    have h1 : mom F (constS s0 : Scheme E K) + u ∈ Spp F A s0 :=
      Set.mem_add.2 ⟨_, ⟨_, rfl⟩, u, hu, rfl⟩
    have := vsub_mem_vectorSpan ℝ h1 hmem0
    simpa using this
  have hsing0 : ∀ v : ℝ × E, Pi.single s0 v ∈ W := by
    intro v
    apply hU
    intro s _ hne
    simp [Pi.single_apply, hne]
  have hgen : ∀ t : Fin K, ∀ B : Set E, MeasurableSet B →
      Pi.single t ((F.restrict B).real univ, ∫ θ, θ ∂(F.restrict B)) ∈ W := by
    intro t B hB
    have h1 : mom F (glue2 B hB (constS t) (constS s0) : Scheme E K) ∈ Spp F A s0 :=
      Set.mem_add.2 ⟨_, ⟨_, rfl⟩, 0, fun s _ _ => rfl, add_zero _⟩
    have h2 := vsub_mem_vectorSpan ℝ h1 hmem0
    rw [vsub_eq_sub, mom_glue2 F hint, mom_split F hint B hB (constS s0), mom_const, mom_const,
      mom_const, add_sub_add_right_eq_sub] at h2
    have h3 := W.add_mem h2 (hsing0 ((F.restrict B).real univ, ∫ θ, θ ∂(F.restrict B)))
    simpa using h3
  have hspan := span_top F hFac hint hF0
  have hall : ∀ t (v : ℝ × E), Pi.single t v ∈ W := by
    intro t v
    have hle : Submodule.span ℝ {v : ℝ × E | ∃ B, MeasurableSet B ∧
        v = (F.real B, ∫ θ in B, θ ∂F)} ≤ W.comap (LinearMap.single ℝ (fun _ : Fin K => ℝ × E) t) := by
      rw [Submodule.span_le]
      rintro _ ⟨B, hB, rfl⟩
      have := hgen t B hB
      simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter] at this
      simpa [Measure.real] using this
    rw [hspan] at hle
    exact hle (Submodule.mem_top (x := v))
  rw [eq_top_iff]
  intro z _
  rw [← sum_single z]
  exact W.sum_mem fun t _ => hall t (z t)

lemma Spp_to_range (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (A : Finset (Fin K)) (s0 : Fin K) (hs0 : s0 ∈ A) (w : Fin K → ℝ × E) (hw : w ∈ Spp F A s0)
    (hwA : ∀ s ∉ A, w s = 0) (hwt : ∑ s, w s = (F.real univ, ∫ θ, θ ∂F)) :
    w ∈ range (mom F) := by
  classical
  obtain ⟨_, ⟨q, rfl⟩, u, hu, rfl⟩ := Set.mem_add.1 hw
  set m : Fin K → Fin K := fun t => if t ∈ A then t else s0 with hm
  refine ⟨relabelS m q, ?_⟩
  have hne : ∀ s, s ≠ s0 → mom F (relabelS m q) s = (mom F q + u) s := by
    intro s hs
    rw [mom_relabel F hint]
    by_cases hsA : s ∈ A
    · have hf : Finset.univ.filter (fun t => m t = s) = {s} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, m]
        constructor
        · intro h
          split_ifs at h with ht
          · exact h
          · exact absurd h.symm hs
        · rintro rfl; simp [hsA]
      rw [hf, Finset.sum_singleton, Pi.add_apply, hu s hsA hs, add_zero]
    · have hf : Finset.univ.filter (fun t => m t = s) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, m]
        split_ifs with ht
        · rintro rfl; exact hsA ht
        · rintro rfl; exact hsA hs0
      rw [hf, Finset.sum_empty]
      exact (hwA s hsA).symm
  funext s
  by_cases hs : s = s0
  · subst hs
    have h1 := mom_total F hint (relabelS m q)
    rw [← hwt, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h1
    have h2 : ∑ x ∈ Finset.univ.erase s, mom F (relabelS m q) x =
        ∑ x ∈ Finset.univ.erase s, (mom F q + u) x :=
      Finset.sum_congr rfl fun t ht => hne t (Finset.ne_of_mem_erase ht)
    rw [h2] at h1
    exact add_right_cancel h1
  · exact hne s hs

lemma no_interior (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (μ : Fin K → E) (A : Finset (Fin K)) (s0 : Fin K) (hs0 : s0 ∈ A) (x : Fin K → ℝ × E)
    (hx : x ∈ extremePoints ℝ (Phi F μ)) (hxA : ∀ s ∉ A, x s = 0)
    (hcount : Module.finrank ℝ E + 1 < (Finset.univ.filter (fun s => 0 < (x s).1)).card) :
    x ∉ interior (Spp F A s0) := by
  classical
  intro hxi
  set P := Finset.univ.filter (fun s => 0 < (x s).1) with hP
  have hnli : ¬ LinearIndependent ℝ (fun i : {s // s ∈ P} => ((1 : ℝ), μ i.1)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_self] at this
    omega
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  set c' : Fin K → ℝ := fun s => if h : s ∈ P then c ⟨s, h⟩ else 0 with hc'
  set y : Fin K → ℝ × E := fun s => c' s • ((1 : ℝ), μ s) with hy
  have hyL : y ∈ Lset μ := by
    intro s; simp [y]
  have hysum : ∑ s, y s = 0 := by
    have h1 : ∑ s, y s = ∑ s ∈ P, y s :=
      (Finset.sum_subset (Finset.subset_univ P) (fun s _ hs => by simp [y, c', hs])).symm
    rw [h1, ← Finset.sum_coe_sort P]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [y, c', i.2]
  have hy0 : y ≠ 0 := by
    intro h
    have := congrArg (fun z => (z i0.1).1) h
    simp [y, c', i0.2] at this
    exact hi0 this
  have hyA : ∀ s ∉ A, y s = 0 := by
    intro s hs
    have : s ∉ P := by
      intro hsP
      rw [Finset.mem_filter] at hsP
      rw [hxA s hs] at hsP
      simp at hsP
    simp [y, c', this]
  -- small perturbation stays in the interior
  have hopen : IsOpen ((fun t : ℝ => x + t • y) ⁻¹' interior (Spp F A s0)) :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hxi)
  have hin : ∀ t : ℝ, |t| < ε → x + t • y ∈ Phi F μ := by
    intro t ht
    have h1 : x + t • y ∈ Spp F A s0 :=
      interior_subset (hball (by simpa [Real.dist_eq] using ht))
    refine ⟨Spp_to_range F hint A s0 hs0 _ h1 ?_ ?_, Lset_add hx.1.2 (Lset_smul t hyL)⟩
    · intro s hs; simp [hxA s hs, hyA s hs]
    · obtain ⟨q, hq⟩ := hx.1.1
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hysum, smul_zero, add_zero, ← hq,
        mom_total F hint]
  have ht : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have ht' : |-(ε / 2)| < ε := by rw [abs_neg]; exact ht
  have hseg : x ∈ openSegment ℝ (x + (ε / 2) • y) (x + (-(ε / 2)) • y) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_add, neg_smul, smul_neg]
    rw [add_add_add_comm, add_neg_cancel, add_zero, ← add_smul]
    norm_num
  have := (mem_extremePoints_iff_left.1 hx).2 _ (hin _ ht) _ (hin _ ht') hseg
  have h2 : (ε / 2) • y = 0 := by
    have := congrArg (fun z => z - x) this
    simpa using this
  rcases smul_eq_zero.1 h2 with h | h
  · linarith
  · exact hy0 h

lemma f_mom (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (f : StrongDual ℝ (Fin K → ℝ × E)) (q : Scheme E K) :
    f (mom F q) = ∫ θ, ∑ s, q.sig s θ *
      (f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin K => ℝ × E) s)) (1, θ) ∂F := by
  classical
  rw [← ContinuousLinearMap.sum_comp_single (L := f) (v := mom F q)]
  rw [integral_finsetSum _ fun s _ => ?_]
  · refine Finset.sum_congr rfl fun s _ => ?_
    set Λ := f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin K => ℝ × E) s)
    have hpair : mom F q s = ∫ θ, q.sig s θ • ((1 : ℝ), θ) ∂F := by
      simp only [mom, sigProb, Prod.smul_mk, smul_eq_mul, mul_one]
      rw [integral_pair (sig_int F q s) (sigθ_int F hint q s)]
    rw [hpair, ← ContinuousLinearMap.integral_comp_comm Λ]
    · simp only [map_smul, smul_eq_mul]
    · exact (int_pair F hint).bdd_smul 1 (q.measurable_sig s).aestronglyMeasurable
        (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (q.sig_nonneg s θ)]; exact sig_le_one q s θ)
  · exact ((f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin K => ℝ × E) s)).integrable_comp
      (int_pair F hint)).bdd_mul (q.measurable_sig s).aestronglyMeasurable
      (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (q.sig_nonneg s θ)]; exact sig_le_one q s θ)

lemma separate (F : Measure E) [IsFiniteMeasure F] (hint : Integrable (fun θ : E => θ) F)
    (A : Finset (Fin K)) (s0 : Fin K) (hs0 : s0 ∈ A) (q : Scheme E K)
    (hni : mom F q ∉ interior (Spp F A s0)) (hne : (interior (Spp F A s0)).Nonempty) :
    ∃ Λ : Fin K → (ℝ × E) →L[ℝ] ℝ,
      (∀ q' : Scheme E K, ∫ θ, ∑ s, q'.sig s θ * Λ s (1, θ) ∂F ≤
        ∫ θ, ∑ s, q.sig s θ * Λ s (1, θ) ∂F) ∧
      (∀ s ∉ A, ∃ t ∈ A, ∀ θ, Λ s (1, θ) = Λ t (1, θ)) ∧
      (∃ s0 ∈ A, ∃ s1 ∈ A, ∃ θ, Λ s0 (1, θ) ≠ Λ s1 (1, θ)) := by
  classical
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_Spp F hint A s0).interior
    isOpen_interior hni
  have hfle : ∀ z ∈ Spp F A s0, f z ≤ f (mom F q) := by
    intro z hz
    have hcl : z ∈ closure (interior (Spp F A s0)) := by
      rw [(convex_Spp F hint A s0).closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hz
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) hcl
  have hfU : ∀ u ∈ Uset (E := E) A s0, f u = 0 := by
    intro u hu
    have h1 : ∀ c : ℝ, f (mom F q) + c * f u ≤ f (mom F q) := by
      intro c
      have hm : mom F q + c • u ∈ Spp F A s0 := Set.mem_add.2 ⟨_, ⟨q, rfl⟩, c • u,
        fun s hs hne => by simp [hu s hs hne], rfl⟩
      have := hfle _ hm
      rwa [map_add, map_smul, smul_eq_mul] at this
    have a1 := h1 1
    have a2 := h1 (-1)
    linarith
  set Λ : Fin K → (ℝ × E) →L[ℝ] ℝ := fun s =>
    f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin K => ℝ × E) s) with hΛ
  have hΛsingle : ∀ s v, Λ s v = f (Pi.single s v) := fun s v => rfl
  have hΛU : ∀ s, (s ∉ A ∨ s = s0) → Λ s = 0 := by
    intro s hs
    apply ContinuousLinearMap.ext
    intro v
    rw [hΛsingle]
    simp only [ContinuousLinearMap.zero_apply]
    apply hfU
    intro t ht hne
    have : t ≠ s := by
      rintro rfl
      rcases hs with h | h
      · exact h ht
      · exact hne h
    simp [Pi.single_apply, this]
  refine ⟨Λ, ?_, ?_, ?_⟩
  · intro q'
    rw [← f_mom F hint f q', ← f_mom F hint f q]
    exact hfle _ (Set.mem_add.2 ⟨_, ⟨q', rfl⟩, 0, fun s _ _ => rfl, add_zero _⟩)
  · intro s hs
    exact ⟨s0, hs0, fun θ => by rw [hΛU s (Or.inl hs), hΛU s0 (Or.inr rfl)]⟩
  · by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := hne
    have hf0 : f = 0 := by
      ext z
      rw [← ContinuousLinearMap.sum_comp_single (L := f) (v := z)]
      simp only [ContinuousLinearMap.zero_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      have : Λ s = 0 := by
        by_cases hsA : s ∈ A
        · apply lam_zero
          intro θ
          rw [← hc s0 hs0 s hsA θ, hΛU s0 (Or.inr rfl)]
          rfl
        · exact hΛU s (Or.inl hsA)
      exact congrFun (congrArg DFunLike.coe this) (z s)
    have := hf a ha
    rw [hf0] at this
    simp at this

theorem main_ind (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (μ : Fin K → E) (n : ℕ) :
    ∀ (F : Measure E) [IsFiniteMeasure F], F Θᶜ = 0 → F ≪ volume →
      ∀ (A : Finset (Fin K)), A.card = n →
      ∀ x ∈ extremePoints ℝ (Phi F μ), (∀ s ∉ A, x s = 0) →
      ∃ π : Scheme E K, mom F π = x ∧ IsPooling (Module.finrank ℝ E + 1) Θ F π := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ hF hFac A hAn x hx hxA
  obtain ⟨q, rfl⟩ := hx.1.1
  have hint := int_id Θ hΘk F hF
  by_cases hc : (Finset.univ.filter (fun s => 0 < sigProb F q s)).card ≤ Module.finrank ℝ E + 1
  · exact ⟨q, rfl, pooling_single Θ hΘc hΘk F hF _ q hc⟩
  · push Not at hc
    obtain ⟨s0, hs0⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hc)
    rw [Finset.mem_filter] at hs0
    have hs0A : s0 ∈ A := by
      by_contra h
      have := congrArg Prod.fst (hxA s0 h)
      simp only [mom] at this
      rw [this] at hs0
      exact lt_irrefl _ hs0.2
    have hF0 : F ≠ 0 := by
      rintro rfl
      simp [sigProb] at hs0
    have hni := no_interior F hint μ A s0 hs0A (mom F q) hx hxA hc
    have hne := interior_Spp_nonempty F hFac hint hF0 A s0
    obtain ⟨Λ, hopt, hout, hsplit⟩ := separate F hint A s0 hs0A q hni hne
    exact step Θ hΘc hΘk μ _ F hF hFac A q hx hxA Λ hopt hout hsplit
      (fun F' _ hF' hFac' A' hA' x' hx' hx'A =>
        ih A'.card (hAn ▸ hA') F' hF' hFac' A' rfl x' hx' hx'A)

end Final

end SLE
end ExplainInfoDesign

open ExplainInfoDesign in
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F]
    (hF : F Θᶜ = 0) (hFac : F ≪ volume) (K : ℕ) (μ : Fin K → E) (x : Fin K → ℝ × E)
    (hx : x ∈ Set.extremePoints ℝ ((Set.range fun π : Scheme E K => fun s : Fin K =>
        (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) ∩ {y | ∀ s, (y s).2 = (y s).1 • μ s})) :
    ∃ π : Scheme E K, (fun s : Fin K => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) = x ∧
      IsPooling (Module.finrank ℝ E + 1) Θ F π :=
  SLE.main_ind Θ hΘc hΘk μ _ F hF hFac Finset.univ rfl x hx (fun s hs => absurd (Finset.mem_univ s) hs)
