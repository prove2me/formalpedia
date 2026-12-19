-- Prove2me | solution 1 for SelDisclosure.theorem_4_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:46:01.819147+00:00
-- url     : https://prove2.me/submissions/81c94890-2252-4bff-85a4-9c6aecac8a2c

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue
open MeasureTheory ProbabilityTheory

open SelDisclosure

noncomputable section

open scoped ENNReal

variable {J : ℕ} {D : Type*} [Fintype D]
    {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}

private instance finiteTypes (G : Game J D) : IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have := isFiniteMeasure_withDensity_ofReal (G.g_integrable j).hasFiniteIntegral
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private instance finiteJoint (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    [IsMarkovKernel σ] : IsFiniteMeasure (jointLaw G σ) := by
  unfold jointLaw
  infer_instance

private theorem support (G : Game J D) : ∀ᵐ t ∂typeLaw G, t.1 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [typeLaw, ae_finsetSum_measure_iff]
  intro j _
  apply Measure.ae_smul_measure
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ × Fin J | t.1 ∈ Set.Ioc (0 : ℝ) 1}
    from measurable_fst measurableSet_Ioc)]
  rw [ae_withDensity_iff' (G.g_integrable j).aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by rw [G.g_support j x hn]; simp)
  exact ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩

private theorem upperMeas (G : Game J D) (M : Set (D → ℝ)) : MeasurableSet (upperSet G M) := by
  let S := fun j => {x : ℝ | (x,j) ∈ upperSet G M}
  have hS (j : Fin J) : Set.OrdConnected (S j) := by
    constructor
    rintro a ⟨ha,m,hm,h0,hma⟩ b hb x hx
    refine ⟨⟨ha.1.trans hx.1, hx.2.trans hb.1.2⟩, m, hm, h0, ?_⟩
    exact fun d => (hma d).trans (mul_le_mul_of_nonneg_right hx.1 (G.f_nonneg _ _))
  have e : upperSet G M = ⋃ j, S j ×ˢ ({j} : Set (Fin J)) := by
    ext ⟨x,j⟩
    simp [S]
  rw [e]
  exact MeasurableSet.iUnion fun j => (hS j).measurableSet.prod (measurableSet_singleton _)

private def shadow (G : Game J D) (M : Set (D → ℝ)) : Set (D → ℝ) :=
  ⋃ j, {m | (∑ d, m d, j) ∈ upperSet G M ∧ m = dataset G (∑ d, m d, j)}

private theorem shadowMeas (G : Game J D) (M : Set (D → ℝ)) : MeasurableSet (shadow G M) := by
  apply MeasurableSet.iUnion
  intro j
  have hm : Measurable (fun m : D → ℝ => ∑ d, m d) := by fun_prop
  apply MeasurableSet.inter ((hm.prodMk measurable_const) (upperMeas G M))
  apply measurableSet_eq_fun measurable_id
  apply measurable_pi_lambda
  intro d
  exact hm.mul (measurable_const (a := G.f j d))

private theorem intoShadow (M : Set (D → ℝ)) {t : ℝ × Fin J} (h : t ∈ upperSet G M) :
    dataset G t ∈ shadow G M := by
  have he : ∑ d, dataset G t d = t.1 := by simp [dataset, ← Finset.mul_sum, G.f_sum]
  apply Set.mem_iUnion.mpr
  refine ⟨t.2, ?_⟩
  simp only [Set.mem_ofPred_eq, he, Prod.mk.eta, h, and_self]

private theorem exitShadow (M : Set (D → ℝ)) {t : ℝ × Fin J}
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) {m : D → ℝ} (hm : CanSend (dataset G t) m)
    (ha : m ∈ shadow G M) : t ∈ upperSet G M := by
  obtain ⟨j, ⟨_, n, hn, hn0, hnm⟩, he⟩ := Set.mem_iUnion.mp ha
  exact ⟨ht, n, hn, hn0, hnm.trans (he ▸ hm.2 : dataset G (∑ d, m d, j) ≤ dataset G t)⟩

private theorem topPay (h : IsImitationEq_v2 G σ β) (v : ℝ) (t : ℝ × Fin J)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ upperSet G (frontier_v2 G β v) ↔ v ≤ outcomeAt G β (dataset G t) := by
  have := h.1.1
  have best (s : ℝ × Fin J) (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
      IsGreatest (postMean G β '' {m | CanSend (dataset G s) m}) (outcomeAt G β (dataset G s)) := by
    obtain ⟨m,hm,hmax⟩ := (show ∀ᵐ m ∂σ s, CanSend (dataset G s) m ∧
      ∀ m', CanSend (dataset G s) m' → postMean G β m' ≤ postMean G β m from h.1.2.2.2 s hs).exists
    have ha : IsGreatest (postMean G β '' {m | CanSend (dataset G s) m}) (postMean G β m) := by
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      rintro _ ⟨m',hm',rfl⟩
      exact hmax _ hm'
    unfold outcomeAt
    rw [ha.csSup_eq]
    exact ha
  constructor
  · rintro ⟨_, _, ⟨k, x, hx, hv, rfl⟩, _, hle⟩
    obtain ⟨m, hm, he⟩ := (best (x,k) hx).1
    apply hv.trans
    exact (best _ ht).2 ⟨m, ⟨hm.1,hm.2.trans hle⟩,he⟩
  · intro hv
    exact ⟨ht, _, ⟨t.2,t.1,ht,hv,rfl⟩, fun d => mul_nonneg ht.1 (G.f_nonneg _ d), le_rfl⟩

private theorem good (h : IsImitationEq_v2 G σ β) (v : ℝ) (M : Set (D → ℝ))
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ m ∂σ t, (t ∈ upperSet G (frontier_v2 G β v) ↔ v ≤ postMean G β m) ∧
      (m ∈ shadow G M → t ∈ upperSet G M) ∧
      (t ∈ upperSet G M → m ∉ shadow G M → G.θ t.2 < postMean G β m) := by
  have ht' := Set.Ioc_subset_Icc_self ht
  have opt : ∀ᵐ m ∂σ t, CanSend (dataset G t) m ∧
      ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m := h.1.2.2.2 _ ht'
  have honest : ∀ᵐ m ∂σ t, ¬ G.θ t.2 < outcomeAt G β (dataset G t) → m = dataset G t := by
    by_cases hx : G.θ t.2 < outcomeAt G β (dataset G t)
    · exact Filter.Eventually.of_forall fun _ hn => (hn hx).elim
    · rw [(h.2.2 t ht).2 hx]
      simp
  filter_upwards [opt,honest] with m hm hh
  have he : outcomeAt G β (dataset G t) = postMean G β m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, hm.1, rfl⟩, ?_⟩
    rintro _ ⟨m',hm',rfl⟩
    exact hm.2 _ hm'
  refine ⟨(topPay h v t ht').trans (by rw [he]), exitShadow M ht' hm.1, ?_⟩
  intro hu hn
  rw [← he]
  by_contra hx
  exact hn (hh hx ▸ intoShadow M hu)

private theorem stateInt {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set X) (k : X → Fin J) (hk : Measurable k) (θ : Fin J → ℝ) :
    ∫ x in s, θ (k x) ∂μ = ∑ j, θ j * (μ (s ∩ {x | k x = j})).toReal := by
  classical
  let f := fun j => {x | k x = j}.indicator (fun _ => θ j)
  have hc (j) : MeasurableSet {x | k x = j} := hk (measurableSet_singleton _)
  have hf : (fun x => θ (k x)) = fun x => ∑ j, f j x := by
    ext x
    rw [Finset.sum_eq_single (k x)]
    · simp [f]
    · intro j _ hj; simp [f, Ne.symm hj]
    · simp
  rw [hf, integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hc j))]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [setIntegral_indicator (hc j), setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private theorem stateIntegrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → Fin J) (hk : Measurable k) (θ : Fin J → ℝ) : Integrable (fun x => θ (k x)) μ := by
  apply Integrable.mono' (integrable_const (∑ j, ‖θ j‖))
  · exact ((measurable_of_finite θ).comp hk).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (f := fun j => ‖θ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (k x))

private theorem pMeas (h : IsImitationEq_v2 G σ β) : Measurable (postMean G β) := by
  unfold postMean
  exact Finset.measurable_fun_sum _ (fun j _ => (h.1.2.2.1.1 j).mul measurable_const)

private theorem pInt (h : IsImitationEq_v2 G σ β) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : X → D → ℝ) (hk : Measurable k) (j : Fin J) :
    Integrable (fun x => β (k x) j) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) ((h.1.2.2.1.1 j).comp hk).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨hn,hs⟩ := h.1.2.1 (k x)
  change ‖β (k x) j‖ ≤ 1
  rw [Real.norm_of_nonneg (hn _), ← hs]
  exact Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ _)

private theorem balance (h : IsImitationEq_v2 G σ β) (A : Set (D → ℝ)) (hA : MeasurableSet A) :
    ∫ p in Prod.snd ⁻¹' A, (G.θ p.1.2 - postMean G β p.2) ∂jointLaw G σ = 0 := by
  have := h.1.1
  have hf := stateIntegrable (jointLaw G σ) (fun p => p.1.2) (by fun_prop) G.θ
  have hp : Integrable (fun p => postMean G β p.2) (jointLaw G σ) :=
    integrable_finsetSum _ fun j _ => (pInt h _ _ measurable_snd j).mul_const _
  rw [integral_sub hf.integrableOn hp.integrableOn, sub_eq_zero,
    stateInt (jointLaw G σ) _ (fun p => p.1.2) (by fun_prop),
    ← setIntegral_map hA (pMeas h).aestronglyMeasurable measurable_snd.aemeasurable]
  change _ = ∫ m in A, (∑ j, β m j * G.θ j) ∂msgLaw G σ
  have : IsFiniteMeasure (msgLaw G σ) := by unfold msgLaw; infer_instance
  rw [integral_finsetSum _ (f := fun j m => β m j * G.θ j)
    (fun j _ => (pInt h _ _ measurable_id j).mul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Set.inter_comm, integral_mul_const, mul_comm (G.θ j),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun m => (h.1.2.1 m).1 j)
      (h.1.2.2.1.1 j).aestronglyMeasurable]
  exact congrArg (fun x : ℝ≥0∞ => x.toReal * G.θ j) (h.1.2.2.1.2 j A hA)

private theorem separation (h : IsImitationEq_v2 G σ β) (v : ℝ) (M : Set (D → ℝ))
    (upper : Bool) :
    let T := upperSet G (frontier_v2 G β v)
    let U := upperSet G M
    let S := if upper then T \ U else U \ T
    0 < typeLaw G S → if upper then v ≤ poolValue G S else poolValue G S < v := by
  classical
  intro T U S hs
  have := h.1.1
  let A := if upper then {m | v ≤ postMean G β m} \ shadow G M
           else shadow G M \ {m | v ≤ postMean G β m}
  let μ := jointLaw G σ
  let R : Set ((ℝ × Fin J) × (D → ℝ)) := Prod.fst ⁻¹' S
  let E : Set ((ℝ × Fin J) × (D → ℝ)) := Prod.snd ⁻¹' A
  let X := fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2
  let Y := fun p : (ℝ × Fin J) × (D → ℝ) => postMean G β p.2
  let Q := R.indicator (fun p => X p - v)
  let B := E.indicator (fun p => X p - Y p)
  have hA : MeasurableSet A := by
    have ha := measurableSet_le (measurable_const (a := v)) (pMeas h)
    unfold A; split
    · exact ha.diff (shadowMeas _ _)
    · exact (shadowMeas _ _).diff ha
  have hS : MeasurableSet S := by
    unfold S T U; split <;> exact (upperMeas _ _).diff (upperMeas _ _)
  have hR : MeasurableSet R := measurable_fst hS
  have hE : MeasurableSet E := measurable_snd hA
  have hm : μ.map Prod.fst = typeLaw G := Measure.fst_compProd _ _
  have mr : μ R = typeLaw G S := (Measure.map_apply measurable_fst hS).symm.trans
    (congrArg (fun ν : Measure (ℝ × Fin J) => ν S) hm)
  have mx : Measurable X := (measurable_of_finite G.θ).comp (measurable_snd.comp measurable_fst)
  have my : Measurable Y := (pMeas h).comp measurable_snd
  have mq : Measurable Q := (mx.sub measurable_const).indicator hR
  have mb : Measurable B := (mx.sub my).indicator hE
  have ix : Integrable X μ := stateIntegrable μ _ (by fun_prop) _
  have iy : Integrable Y μ := integrable_finsetSum _ fun j _ =>
    (pInt h _ _ measurable_snd j).mul_const _
  have iq : Integrable Q μ := (ix.sub (integrable_const v)).indicator hR
  have ib : Integrable B μ := (ix.sub iy).indicator hE
  have bi : ∫ p, B p ∂μ = 0 := (integral_indicator hE).trans (balance h A hA)
  have qi : ∫ p, Q p ∂μ = (∑ j, G.θ j * (typeLaw G (S ∩ {t | t.2 = j})).toReal) -
      (typeLaw G S).toReal * v := by
    have hc : Measurable (fun t : ℝ × Fin J => G.θ t.2) :=
      (measurable_of_finite G.θ).comp measurable_snd
    unfold Q
    rw [integral_indicator hR, integral_sub ix.integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul, Measure.real, mr]
    congr 1
    have hx := setIntegral_map (μ := μ) hS hc.aestronglyMeasurable measurable_fst.aemeasurable
    rw [hm, stateInt _ _ Prod.snd measurable_snd G.θ] at hx
    exact hx.symm
  have hs' := ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)
  split
  next hu =>
    have cmp : B ≤ᵐ[μ] Q := by
      apply Measure.ae_compProd_of_ae_ae (measurableSet_le mb mq)
      filter_upwards [support G] with t ht
      filter_upwards [good h v M t ht] with m hg
      have he : (t,m) ∈ E ↔ v ≤ postMean G β m ∧ m ∉ shadow G M := by simp [E,A,hu]
      have hr : (t,m) ∈ R ↔ t ∈ T ∧ t ∉ U := by simp [R,S,hu]
      change (t ∈ T ↔ _) ∧ (_ → t ∈ U) ∧ (t ∈ U → _) at hg
      simp only [B, Q, X, Y, Set.indicator, he, hr]
      split_ifs with ha hb hb
      · exact sub_le_sub_left ha.1 _
      · have hu' : t ∈ U := by by_contra hn; exact hb ⟨hg.1.mpr ha.1, hn⟩
        exact sub_nonpos.mpr (hg.2.2 hu' ha.2).le
      · exact (ha ⟨hg.1.mp hb.1, fun hx => hb.2 (hg.2.1 hx)⟩).elim
      · exact le_rfl
    have hi := integral_mono_ae ib iq cmp
    rw [bi, qi, sub_nonneg] at hi
    exact (le_div_iff₀ hs').mpr (by rw [mul_comm]; exact hi)
  next hu =>
    have cmp : ∀ᵐ p ∂μ, Q p ≤ B p ∧ (p ∈ R → Q p < B p) := by
      apply Measure.ae_compProd_of_ae_ae
      · exact (measurableSet_le mq mb).inter (by
          simp only [imp_iff_not_or]
          exact hR.compl.union (measurableSet_lt mq mb))
      filter_upwards [support G] with t ht
      filter_upwards [good h v M t ht] with m hg
      have he : (t,m) ∈ E ↔ m ∈ shadow G M ∧ ¬v ≤ postMean G β m := by simp [E,A,hu]
      have hr : (t,m) ∈ R ↔ t ∈ U ∧ t ∉ T := by simp [R,S,hu]
      change (t ∈ T ↔ _) ∧ (_ → t ∈ U) ∧ (t ∈ U → _) at hg
      simp only [B, Q, X, Y, Set.indicator, he, hr]
      split_ifs with ha hb hb
      · have hi := sub_lt_sub_left (lt_of_not_ge hb.2) (G.θ t.2)
        exact ⟨hi.le, fun _ => hi⟩
      · have hl := lt_of_not_ge (mt hg.1.mpr ha.2)
        have hn : m ∉ shadow G M := fun hn => hb ⟨hn,hl.not_ge⟩
        have hi := sub_neg.mpr ((hg.2.2 ha.1 hn).trans hl)
        exact ⟨hi.le, fun _ => hi⟩
      · exact (ha ⟨hg.2.1 hb.1, mt hg.1.mp hb.2⟩).elim
      · exact ⟨le_rfl, fun h' => (ha h').elim⟩
    have hd : 0 < ∫ p, B p - Q p ∂μ := by
      apply (integral_pos_iff_support_of_nonneg_ae
        (cmp.mono (fun p hp => sub_nonneg.mpr hp.1)) (ib.sub iq)).mpr
      refine lt_of_lt_of_le (mr.symm ▸ hs : 0 < μ R) (measure_mono_ae ?_)
      filter_upwards [cmp] with p hp hr
      exact (sub_pos.mpr (hp.2 hr)).ne'
    rw [integral_sub ib iq, bi, qi] at hd
    exact (div_lt_iff₀ hs').mpr (by rw [mul_comm]; linarith)

theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (v : ℝ) (M : Set (D → ℝ)) :
    (0 < typeLaw G (upperSet G (frontier_v2 G β v) \ upperSet G M) →
      v ≤ poolValue G (upperSet G (frontier_v2 G β v) \ upperSet G M)) ∧
    (0 < typeLaw G (upperSet G M \ upperSet G (frontier_v2 G β v)) →
      poolValue G (upperSet G M \ upperSet G (frontier_v2 G β v)) < v) := by
  exact ⟨separation hσ v M true, separation hσ v M false⟩
