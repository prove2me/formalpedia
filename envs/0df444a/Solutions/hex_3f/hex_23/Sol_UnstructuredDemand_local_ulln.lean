-- Prove2me | solution 1 for UnstructuredDemand.local_ulln
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:09.84766+00:00
-- url     : https://prove2.me/submissions/9ae6c8f7-4952-4422-b232-740f396795b6

import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology Finset
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If measurable events `T n` eventually contain almost every sample point, then
any predicate implied by `T n` holds with probability tending to one. -/
lemma wp1_of_ae_eventually [IsFiniteMeasure μ] (P : ℕ → Ω → Prop) (T : ℕ → Set Ω)
    (hT : ∀ n, MeasurableSet (T n)) (hPT : ∀ n ω, ω ∈ T n → P n ω)
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ T n) : WithProbabilityOne μ P := by
  set U : ℕ → Set Ω := fun n => ⋃ m ≥ n, (T m)ᶜ with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => (hT m).compl
  have hUanti : Antitone U := by
    intro a b hab ω hω
    simp only [hU, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, le_trans hab hm, h⟩
  have hlim : Tendsto (fun n => μ (U n)) atTop (𝓝 (μ (⋂ n, U n))) :=
    tendsto_measure_iInter_atTop (fun n => (hUm n).nullMeasurableSet) hUanti
      ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ n, U n) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun ω hω => ?_) hae
    simp only [Set.mem_iInter, hU, Set.mem_iUnion] at hω
    simp only [Set.mem_setOf_eq, eventually_atTop, not_exists, not_forall]
    intro n
    obtain ⟨m, hm, h⟩ := hω n
    exact ⟨m, hm, h⟩
  rw [hnull] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  simp only [hU, Set.mem_iUnion]
  exact ⟨n, le_rfl, fun h => hω (hPT n ω h)⟩


section ULLN
variable {X : Type*} [MeasurableSpace X] {d : ℕ}

open Classical in
/-- The modulus of continuity at `γ0`, computed over a countable set `Q`. -/
noncomputable def modulus (Q : Set (Vec d)) (N : Set (Vec d)) (Φ : Vec d → X → ℝ) (γ0 : Vec d)
    (δ : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ q : Q, if dist (q : Vec d) γ0 < δ ∧ (q : Vec d) ∈ N then
    ENNReal.ofReal |Φ q x - Φ γ0 x| else 0

lemma measurable_modulus (Q N : Set (Vec d)) (hQ : Q.Countable) (Φ : Vec d → X → ℝ)
    (γ0 : Vec d) (hγ0 : γ0 ∈ N) (hΦ : ∀ g ∈ N, Measurable (Φ g)) (δ : ℝ) :
    Measurable (modulus Q N Φ γ0 δ) := by
  haveI := hQ.to_subtype
  refine Measurable.iSup (fun q => ?_)
  split_ifs with h
  · exact (((hΦ _ h.2).sub (hΦ γ0 hγ0)).abs).ennreal_ofReal
  · exact measurable_const

lemma le_modulus (Q N : Set (Vec d)) (hQd : Dense Q) (hN : IsOpen N) (Φ : Vec d → X → ℝ)
    (γ0 : Vec d) {δ : ℝ} (hball : Metric.ball γ0 δ ⊆ N) (x : X)
    (hx : ContinuousOn (fun g => Φ g x) N) {g : Vec d} (hg : dist g γ0 < δ) :
    ENNReal.ofReal |Φ g x - Φ γ0 x| ≤ modulus Q N Φ γ0 δ x := by
  have hgB : g ∈ Metric.ball γ0 δ := hg
  have hcl : g ∈ closure (Metric.ball γ0 δ ∩ Q) :=
    hQd.open_subset_closure_inter Metric.isOpen_ball hgB
  haveI : (𝓝[Metric.ball γ0 δ ∩ Q] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hcont : ContinuousAt (fun g' => ENNReal.ofReal |Φ g' x - Φ γ0 x|) g := by
    have := hx.continuousAt (hN.mem_nhds (hball hgB))
    exact ENNReal.continuous_ofReal.continuousAt.comp
      ((this.sub continuousAt_const).abs)
  refine le_of_tendsto (x := 𝓝[Metric.ball γ0 δ ∩ Q] g) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  refine le_iSup_of_le (⟨q, hq.2⟩ : Q) ?_
  rw [if_pos ⟨hq.1, hball hq.1⟩]

lemma modulus_le_of (Q N : Set (Vec d)) (Φ : Vec d → X → ℝ) (γ0 : Vec d) (δ : ℝ) (x : X)
    (c : ℝ) (hc : ∀ q ∈ N, dist q γ0 < δ → |Φ q x - Φ γ0 x| ≤ c) :
    modulus Q N Φ γ0 δ x ≤ ENNReal.ofReal c := by
  refine iSup_le (fun q => ?_)
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (hc q h.2 h.1)
  · exact zero_le

/-- **Local uniform law of large numbers.**  Let `ξ i` be i.i.d. random elements and
`Φ g x` a family of measurable functions of `x`, continuous in `g` on an open set `N`
along almost every sample path, dominated on `N` by an integrable envelope.  Then the
sample averages of `Φ g (ξ i)` converge to `E Φ γ0 (ξ 0)` uniformly over a small ball
around `γ0`, with probability tending to one. -/
theorem local_ulln [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → X) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (N : Set (Vec d)) (hN : IsOpen N) (γ0 : Vec d) (hγ0 : γ0 ∈ N)
    (Φ : Vec d → X → ℝ) (hΦ : ∀ g ∈ N, Measurable (Φ g))
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hcont : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun g => Φ g (ξ i ω)) N)
    (hbound : ∀ᵐ ω ∂μ, ∀ g ∈ N, |Φ g (ξ 0 ω)| ≤ D ω) :
    ∀ η > 0, ∃ δ > 0, WithProbabilityOne μ (fun n ω => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ range n, Φ g (ξ i ω) - ∫ ω, Φ γ0 (ξ 0 ω) ∂μ| ≤ η) := by
  intro η hη
  obtain ⟨δ0, hδ0, hball0⟩ := Metric.isOpen_iff.1 hN γ0 hγ0
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  set m := modulus Q N Φ γ0 with hm
  have hmm : ∀ δ, Measurable (m δ) := fun δ =>
    measurable_modulus Q N hQc Φ γ0 hγ0 hΦ δ
  have hMm : ∀ δ, Measurable (fun x => (m δ x).toReal) := fun δ =>
    ENNReal.measurable_toReal.comp (hmm δ)
  -- domination of the modulus
  have hdom : ∀ δ, ∀ᵐ ω ∂μ, m δ (ξ 0 ω) ≤ ENNReal.ofReal (2 * D ω) := by
    intro δ
    filter_upwards [hbound] with ω hω
    refine modulus_le_of Q N Φ γ0 δ _ _ (fun q hq _ => ?_)
    have h1 := hω q hq
    have h2 := hω γ0 hγ0
    calc |Φ q (ξ 0 ω) - Φ γ0 (ξ 0 ω)| ≤ |Φ q (ξ 0 ω)| + |Φ γ0 (ξ 0 ω)| := abs_sub _ _
      _ ≤ 2 * D ω := by linarith
  have hDnn : ∀ᵐ ω ∂μ, 0 ≤ D ω := by
    filter_upwards [hbound] with ω hω
    exact (abs_nonneg _).trans (hω γ0 hγ0)
  have hMle : ∀ δ, ∀ᵐ ω ∂μ, ‖(m δ (ξ 0 ω)).toReal‖ ≤ 2 * D ω := by
    intro δ
    filter_upwards [hdom δ, hDnn] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    calc (m δ (ξ 0 ω)).toReal ≤ (ENNReal.ofReal (2 * D ω)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = 2 * D ω := ENNReal.toReal_ofReal (by linarith)
  have hMint : ∀ δ, Integrable (fun ω => (m δ (ξ 0 ω)).toReal) μ := fun δ =>
    Integrable.mono' (hD.const_mul 2) ((hMm δ).comp (hξ 0)).aestronglyMeasurable (hMle δ)
  -- choose δ by dominated convergence
  set δk : ℕ → ℝ := fun k => δ0 / (k + 1) with hδk
  have hδk_pos : ∀ k, 0 < δk k := fun k => by positivity
  have hδk_le : ∀ k, δk k ≤ δ0 := fun k => by
    simp only [hδk]
    exact div_le_self hδ0.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hDCT : Tendsto (fun k => ∫ ω, (m (δk k) (ξ 0 ω)).toReal ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ ω, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω => 2 * D ω)
      (fun k => ((hMm _).comp (hξ 0)).aestronglyMeasurable) (hD.const_mul 2)
      (fun k => hMle _) ?_
    filter_upwards [hcont 0] with ω hω
    have hca : ContinuousAt (fun g => Φ g (ξ 0 ω)) γ0 := hω.continuousAt (hN.mem_nhds hγ0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.1 hca (ε / 2) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (δ0 / ρ)
    refine ⟨K, fun k hk => ?_⟩
    have hδρ : δk k ≤ ρ := by
      simp only [hδk]
      rw [div_le_iff₀ (by positivity)]
      have : (K : ℝ) ≤ k := Nat.cast_le.2 hk
      have h2 := (div_lt_iff₀ hρ).1 hK
      nlinarith
    have hle : m (δk k) (ξ 0 ω) ≤ ENNReal.ofReal (ε / 2) := by
      refine modulus_le_of Q N Φ γ0 _ _ _ (fun q _ hq => ?_)
      have := hρ' (lt_of_lt_of_le hq hδρ)
      rw [Real.dist_eq] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    calc (m (δk k) (ξ 0 ω)).toReal ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
      _ < ε := by linarith
  obtain ⟨k, hk⟩ := (eventually_atTop.1 ((tendsto_order.1 hDCT).2 (η / 3) (by positivity)))
  set δ := δk k with hδdef
  have hδpos : 0 < δ := hδk_pos k
  have hball : Metric.ball γ0 δ ⊆ N :=
    (Metric.ball_subset_ball (hδk_le k)).trans hball0
  have hEY : ∫ ω, (m δ (ξ 0 ω)).toReal ∂μ < η / 3 := hk k le_rfl
  refine ⟨δ, hδpos, ?_⟩
  -- strong laws
  set Y : ℕ → Ω → ℝ := fun i ω => (m δ (ξ i ω)).toReal with hY
  set Z : ℕ → Ω → ℝ := fun i ω => Φ γ0 (ξ i ω) with hZ
  have hZint : Integrable (Z 0) μ := by
    refine Integrable.mono' hD ((hΦ γ0 hγ0).comp (hξ 0)).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs]; exact hω γ0 hγ0
  have hSY := strong_law_ae_real Y (hMint δ)
    (fun i j hij => (hind.indepFun hij).comp (hMm δ) (hMm δ)) (fun i => (hid i).comp (hMm δ))
  have hSZ := strong_law_ae_real Z hZint
    (fun i j hij => (hind.indepFun hij).comp (hΦ γ0 hγ0) (hΦ γ0 hγ0))
    (fun i => (hid i).comp (hΦ γ0 hγ0))
  -- finiteness of the modulus along every individual
  have hfin : ∀ i, ∀ᵐ ω ∂μ, m δ (ξ i ω) < ∞ := by
    intro i
    have hs : MeasurableSet (m δ ⁻¹' {∞}) := hmm δ (measurableSet_singleton _)
    have h0 : μ (ξ 0 ⁻¹' (m δ ⁻¹' {∞})) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hdom δ))
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp only [Set.mem_setOf_eq, hω, top_le_iff, ENNReal.ofReal_ne_top, not_false_eq_true]
    have hi : μ (ξ i ⁻¹' (m δ ⁻¹' {∞})) = 0 := by
      rw [(hid i).measure_mem_eq hs]; exact h0
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hi
    simp only [Set.mem_setOf_eq, not_lt, top_le_iff] at hω
    simpa using hω
  -- the good set
  set good : Ω → Prop := fun ω => (∀ i, ContinuousOn (fun g => Φ g (ξ i ω)) N) ∧
    (∀ i, m δ (ξ i ω) < ∞) with hgood
  have hgood_ae : ∀ᵐ ω ∂μ, good ω :=
    (ae_all_iff.2 hcont).and (ae_all_iff.2 hfin)
  set S : Set Ω := (toMeasurable μ {ω | ¬ good ω})ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSgood : ∀ ω ∈ S, good ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hSae : ∀ᵐ ω ∂μ, ω ∈ S := by
    rw [ae_iff]
    simp only [hS, Set.mem_compl_iff, not_not]
    rw [Set.setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hgood_ae
  set EY := μ[Y 0]
  set EZ := μ[Z 0]
  have hYm : ∀ n, Measurable (fun ω => (∑ i ∈ range n, Y i ω) / n) := fun n =>
    (Finset.measurable_sum _ (fun i _ => (hMm δ).comp (hξ i))).div_const _
  have hZm : ∀ n, Measurable (fun ω => (∑ i ∈ range n, Z i ω) / n) := fun n =>
    (Finset.measurable_sum _ (fun i _ => (hΦ γ0 hγ0).comp (hξ i))).div_const _
  refine wp1_of_ae_eventually _
    (fun n => S ∩ {ω | |(∑ i ∈ range n, Y i ω) / n - EY| ≤ η / 3} ∩
      {ω | |(∑ i ∈ range n, Z i ω) / n - EZ| ≤ η / 3})
    (fun n => (hSm.inter (measurableSet_le ((hYm n).sub_const _).abs measurable_const)).inter
      (measurableSet_le ((hZm n).sub_const _).abs measurable_const)) ?_ ?_
  · intro n ω ⟨⟨hωS, hωY⟩, hωZ⟩ g hg
    obtain ⟨hc, hf⟩ := hSgood ω hωS
    simp only [Set.mem_setOf_eq] at hωY hωZ
    have hterm : ∀ i, |Φ g (ξ i ω) - Φ γ0 (ξ i ω)| ≤ Y i ω := by
      intro i
      have h1 := le_modulus Q N hQd hN Φ γ0 hball (ξ i ω) (hc i)
        (show dist g γ0 < δ by rw [dist_eq_norm]; exact hg)
      exact (ENNReal.ofReal_le_iff_le_toReal (hf i).ne).1 h1
    have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
    have hdiff : |(n : ℝ)⁻¹ * ∑ i ∈ range n, Φ g (ξ i ω) -
        (∑ i ∈ range n, Z i ω) / n| ≤ (∑ i ∈ range n, Y i ω) / n := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)) hn
    have hYle : (∑ i ∈ range n, Y i ω) / n ≤ EY + η / 3 := by
      have := (abs_le.1 hωY).2; linarith
    calc |(n : ℝ)⁻¹ * ∑ i ∈ range n, Φ g (ξ i ω) - EZ|
        ≤ |(n : ℝ)⁻¹ * ∑ i ∈ range n, Φ g (ξ i ω) - (∑ i ∈ range n, Z i ω) / n| +
          |(∑ i ∈ range n, Z i ω) / n - EZ| := abs_sub_le _ _ _
      _ ≤ η := by
        have : EY < η / 3 := hEY
        linarith
  · filter_upwards [hSae, hSY, hSZ] with ω hωS hωY hωZ
    have h1 := (tendsto_order.1 ((tendsto_sub_nhds_zero_iff.2 hωY).abs)).2 (η / 3)
      (by rw [abs_zero]; positivity)
    have h2 := (tendsto_order.1 ((tendsto_sub_nhds_zero_iff.2 hωZ).abs)).2 (η / 3)
      (by rw [abs_zero]; positivity)
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨⟨hωS, hn1.le⟩, hn2.le⟩

end ULLN

end UnstructuredDemand.P7

open UnstructuredDemand in
theorem solution {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → X) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (N : Set (Vec d)) (hN : IsOpen N) (γ0 : Vec d) (hγ0 : γ0 ∈ N)
    (Φ : Vec d → X → ℝ) (hΦ : ∀ g ∈ N, Measurable (Φ g))
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hcont : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun g => Φ g (ξ i ω)) N)
    (hbound : ∀ᵐ ω ∂μ, ∀ g ∈ N, |Φ g (ξ 0 ω)| ≤ D ω) :
    ∀ η > 0, ∃ δ > 0, WithProbabilityOne μ (fun n ω => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ g (ξ i ω) - ∫ ω, Φ γ0 (ξ 0 ω) ∂μ| ≤ η) :=
  UnstructuredDemand.P7.local_ulln ξ hξ hind hid N hN γ0 hγ0 Φ hΦ D hD hcont hbound
