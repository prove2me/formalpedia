-- Prove2me | solution 1 for BramsonQueueing.Fluid.proposition_4_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:07.050539+00:00
-- url     : https://prove2.me/submissions/239d9eef-b24d-4be5-bbd6-34b7e4e47b24

import Theorems.hex_81.hex_4e.Thm_BramsonQueueing_Fluid_Aux_pathwise_bounds
import Theorems.hex_9f.hex_71.Thm_BramsonQueueing_Fluid_lemma_4_13
import Theorems.hex_03.hex_78.Thm_BramsonQueueing_Fluid_Aux_primitive_good_ae

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
open BramsonQueueing.Fluid

namespace BQ3_MOM

section renewal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def cnt (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞)

noncomputable def mx (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞)

lemma iSup_prop_eq (p : Prop) [Decidable p] (c : ℝ≥0∞) : (⨆ (_ : p), c) = if p then c else 0 := by
  split_ifs with h <;> simp [h]

lemma measurable_renewalSum (r : PositiveIID Ω μ) (m : ℕ) :
    Measurable (fun ω => renewalSum r m ω) := by
  unfold renewalSum
  exact Finset.measurable_sum _ (fun i _ => r.measurable i)

lemma cnt_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (cnt r t) := by
  unfold cnt
  refine Measurable.iSup (fun m => ?_)
  have : (fun ω => ⨆ (_ : renewalSum r m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞)) =
      fun ω => if renewalSum r m ω ≤ t then ((m + 1 : ℕ) : ℝ≥0∞) else 0 := by
    funext ω; exact iSup_prop_eq _ _
  rw [this]
  exact Measurable.ite (measurableSet_le (measurable_renewalSum r m) measurable_const)
    measurable_const measurable_const

lemma mx_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (mx r t) := by
  unfold mx
  refine Measurable.iSup (fun m => ?_)
  have : (fun ω => ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞)) =
      fun ω => if renewalSum r m ω ≤ t then (r.beta m ω : ℝ≥0∞) else 0 := by
    funext ω; exact iSup_prop_eq _ _
  rw [this]
  exact Measurable.ite (measurableSet_le (measurable_renewalSum r m) measurable_const)
    (measurable_coe_nnreal_ennreal.comp (r.measurable m)) measurable_const

lemma cnt_mono (r : PositiveIID Ω μ) {t t' : ℝ≥0} (h : t ≤ t') (ω : Ω) :
    cnt r t ω ≤ cnt r t' ω :=
  iSup_mono (fun m => iSup_le (fun hm => le_iSup_of_le (hm.trans h) le_rfl))

lemma mx_mono (r : PositiveIID Ω μ) {t t' : ℝ≥0} (h : t ≤ t') (ω : Ω) :
    mx r t ω ≤ mx r t' ω :=
  iSup_mono (fun m => iSup_le (fun hm => le_iSup_of_le (hm.trans h) le_rfl))

lemma cnt_eq (r : PositiveIID Ω μ) {t : ℝ≥0} (ht : t ≠ 0) (ω : Ω) :
    cnt r t ω = renewalB1 r t ω * t := by
  unfold renewalB1
  rw [ENNReal.div_mul_cancel (by exact_mod_cast ht) ENNReal.coe_ne_top]; rfl

lemma mx_eq (r : PositiveIID Ω μ) {t : ℝ≥0} (ht : t ≠ 0) (ω : Ω) :
    mx r t ω = renewalB2 r t ω * t := by
  unfold renewalB2
  rw [ENNReal.div_mul_cancel (by exact_mod_cast ht) ENNReal.coe_ne_top]; rfl

lemma B1_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (renewalB1 r t) := by
  have : renewalB1 r t = fun ω => cnt r t ω / t := rfl
  rw [this]; exact (cnt_meas r t).div_const _

lemma lint_le_of_tail [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) (hf : Measurable f)
    (M ε : ℝ≥0∞) (h : ∫⁻ ω in {ω | M ≤ f ω}, f ω ∂μ ≤ ε) : ∫⁻ ω, f ω ∂μ ≤ M + ε := by
  have hs : MeasurableSet {ω | M ≤ f ω} := measurableSet_le measurable_const hf
  rw [← lintegral_add_compl f hs]
  have h2 : ∫⁻ ω in {ω | M ≤ f ω}ᶜ, f ω ∂μ ≤ M := by
    calc ∫⁻ ω in {ω | M ≤ f ω}ᶜ, f ω ∂μ ≤ ∫⁻ ω in {ω | M ≤ f ω}ᶜ, M ∂μ :=
          setLIntegral_mono' hs.compl (fun ω hω => le_of_lt (not_le.mp hω))
      _ = M * μ {ω | M ≤ f ω}ᶜ := setLIntegral_const _ _
      _ ≤ M * 1 := by gcongr; exact prob_le_one
      _ = M := mul_one M
  calc _ ≤ ε + M := add_le_add h h2
    _ = M + ε := add_comm _ _

lemma renewal_expect [hP : IsProbabilityMeasure μ] (r : PositiveIID Ω μ) :
    ∃ C : ℝ≥0, ∀ t : ℝ≥0, ∫⁻ ω, cnt r t ω ∂μ ≤ (C : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) ∧
      ∫⁻ ω, mx r t ω ∂μ ≤ (C : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
  obtain ⟨hUT, -, hB2⟩ := lemma_4_13 μ r
  obtain ⟨M₀, hM₀⟩ := hUT 1 one_pos

  have hcnt1 : ∀ t : ℝ≥0, 1 ≤ t → ∫⁻ ω, cnt r t ω ∂μ ≤ ((M₀ : ℝ≥0∞) + 1) * t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
    have hB := lint_le_of_tail (renewalB1 r t) (B1_meas r t) M₀ 1 (by
      have := hM₀ M₀ le_rfl ⟨t, ht⟩; simpa using this)
    calc ∫⁻ ω, cnt r t ω ∂μ = ∫⁻ ω, renewalB1 r t ω * t ∂μ := by
          congr 1; funext ω; exact cnt_eq r ht0 ω
      _ = (∫⁻ ω, renewalB1 r t ω ∂μ) * t := lintegral_mul_const _ (B1_meas r t)
      _ ≤ ((M₀ : ℝ≥0∞) + 1) * t := by gcongr

  have hev : ∀ᶠ t in atTop, ∫⁻ ω, renewalB2 r t ω ∂μ < 1 :=
    (tendsto_order.1 hB2).2 1 one_pos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  set T₁ : ℝ≥0 := max T₀ 1 with hT₁
  have hmx1 : ∀ t : ℝ≥0, T₁ ≤ t → ∫⁻ ω, mx r t ω ∂μ ≤ t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)).ne'
    have hm : Measurable (renewalB2 r t) := by
      have : renewalB2 r t = fun ω => mx r t ω / t := rfl
      rw [this]; exact (mx_meas r t).div_const _
    calc ∫⁻ ω, mx r t ω ∂μ = ∫⁻ ω, renewalB2 r t ω * t ∂μ := by
          congr 1; funext ω; exact mx_eq r ht0 ω
      _ = (∫⁻ ω, renewalB2 r t ω ∂μ) * t := lintegral_mul_const _ hm
      _ ≤ 1 * t := by gcongr; exact (hT₀ t ((le_max_left _ _).trans ht)).le
      _ = t := one_mul _
  refine ⟨max (M₀ + 1) T₁, fun t => ⟨?_, ?_⟩⟩
  · rcases le_total 1 t with ht | ht
    · calc _ ≤ ((M₀ : ℝ≥0∞) + 1) * t := hcnt1 t ht
        _ ≤ ((max (M₀ + 1) T₁ : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
          gcongr
          · exact_mod_cast le_max_left _ _
          · exact le_self_add
    · calc ∫⁻ ω, cnt r t ω ∂μ ≤ ∫⁻ ω, cnt r 1 ω ∂μ := lintegral_mono (fun ω => cnt_mono r ht ω)
        _ ≤ ((M₀ : ℝ≥0∞) + 1) * ((1 : ℝ≥0) : ℝ≥0∞) := hcnt1 1 le_rfl
        _ ≤ ((max (M₀ + 1) T₁ : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
          gcongr
          · exact_mod_cast le_max_left _ _
          · simp
  · rcases le_total T₁ t with ht | ht
    · calc _ ≤ (t : ℝ≥0∞) := hmx1 t ht
        _ ≤ 1 * ((t : ℝ≥0∞) + 1) := by rw [one_mul]; exact le_self_add
        _ ≤ ((max (M₀ + 1) T₁ : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
          gcongr
          have : (1 : ℝ≥0) ≤ max (M₀ + 1) T₁ := (le_max_right _ _).trans (le_max_right _ _)
          exact_mod_cast this
    · calc ∫⁻ ω, mx r t ω ∂μ ≤ ∫⁻ ω, mx r T₁ ω ∂μ := lintegral_mono (fun ω => mx_mono r ht ω)
        _ ≤ (T₁ : ℝ≥0∞) := hmx1 T₁ le_rfl
        _ ≤ (T₁ : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
          calc (T₁ : ℝ≥0∞) = T₁ * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr; exact le_add_self
        _ ≤ ((max (M₀ + 1) T₁ : ℝ≥0) : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
          gcongr; exact_mod_cast le_max_right _ _

end renewal

section net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma X_meas (n : HLNetwork d S Ω) (x : S) (t : ℝ≥0) : Measurable (n.process.X x t) :=
  (n.process.adapted x t).mono ((n.process.filtration x).le t) le_rfl

lemma trans_eq (n : HLNetwork d S Ω) (x : S) (t : ℝ≥0) :
    n.process.transition t x = n.μ.map (n.process.X x t) := by
  ext B hB
  rw [Measure.map_apply (X_meas n x t) hB, n.process.transition_law x t B hB, n.common_law x]
  rfl

lemma lint_trans (n : HLNetwork d S Ω) (x : S) (t : ℝ≥0) (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(n.process.transition t x) = ∫⁻ ω, f (n.process.X x t ω) ∂n.μ := by
  rw [trans_eq, lintegral_map hf (X_meas n x t)]

lemma size_meas (n : HLNetwork d S Ω) : Measurable (fun y => (n.size y : ℝ≥0∞)) :=
  measurable_coe_nnreal_ennreal.comp n.states.size_continuous.measurable

lemma size_split (n : HLNetwork d S Ω) (y : S) :
    (n.size y : ℝ≥0∞) = (n.zMass y : ℝ≥0∞) + ∑ k, ((n.states.coordinates y).1.u k : ℝ≥0∞) +
      ∑ k, ((n.states.coordinates y).1.v k : ℝ≥0∞) := by
  simp only [HLNetwork.size, HLNetwork.zMass, stateSize]; push_cast; rfl

lemma sum_dite_ext {s : Finset (Fin K)} (f : s → ℝ≥0∞) :
    ∑ k, (if h : k ∈ s then f ⟨k, h⟩ else 0) = ∑ k : s, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => by simp [hk]),
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl (fun k _ => by simp [k.2])

lemma size_bound (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω)
    (x : S) (t : ℝ≥0) :
    (n.size (n.process.X x t ω) : ℝ≥0∞) ≤ (n.size x : ℝ≥0∞) +
      ((∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω +
        ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) +
        ∑ k, mx (n.primitives.gamma k) t ω) := by
  obtain ⟨hz, hu, hu0, hv⟩ := Aux.pathwise_bounds n ω hω x t
  set st := (n.states.coordinates (n.process.X x t ω)).1
  set s0 := (n.states.coordinates x).1
  have hU : ∑ k, (st.u k : ℝ≥0∞) ≤ ∑ k, (s0.u k : ℝ≥0∞) +
      ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω := by
    rw [← sum_dite_ext (fun k : {k : Fin K // k ∈ d.external} => mx (n.primitives.xi k) t ω),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    by_cases hk : k ∈ d.external
    · rw [dif_pos hk]
      refine (hu ⟨k, hk⟩).trans ?_
      gcongr
      all_goals first | exact le_rfl | exact tsub_le_self
    · have := hu0 ⟨k, hk⟩
      simp only at this
      simp [st, this]
  have hV : ∑ k, (st.v k : ℝ≥0∞) ≤ ∑ k, (s0.v k : ℝ≥0∞) + ∑ k, mx (n.primitives.gamma k) t ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => (hv k).trans ?_)
    gcongr
    all_goals first | exact le_rfl | (split_ifs <;> simp)
  rw [size_split n (n.process.X x t ω), size_split n x]
  calc (n.zMass (n.process.X x t ω) : ℝ≥0∞) + ∑ k, (st.u k : ℝ≥0∞) + ∑ k, (st.v k : ℝ≥0∞)
      ≤ ((n.zMass x : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω) +
        (∑ k, (s0.u k : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) +
        (∑ k, (s0.v k : ℝ≥0∞) + ∑ k, mx (n.primitives.gamma k) t ω) := by
        gcongr
        exact hz
    _ = _ := by ring

theorem moment_main (n : HLNetwork d S Ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal (n.size x + b * ((t : ℝ) + 1)) := by
  have := n.primitives.probability
  choose Cx hCx using fun k : {k : Fin K // k ∈ d.external} =>
    renewal_expect (μ := n.μ) (n.primitives.xi k)
  choose Cg hCg using fun k : Fin K => renewal_expect (μ := n.μ) (n.primitives.gamma k)
  set B : ℝ≥0 := (∑ k, Cx k + ∑ k, Cx k) + ∑ k, Cg k with hB
  refine ⟨B, B.2, fun x t => ?_⟩
  have hgood := Aux.primitive_good_ae n.primitives
  have e1 : ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) =
      ∫⁻ y, (n.size y : ℝ≥0∞) ∂(n.process.transition t x) := by
    simp_rw [ENNReal.ofReal_coe_nnreal]
  rw [e1, lint_trans n x t _ (size_meas n)]
  have hm1 : Measurable (fun ω => ∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω) :=
    Finset.measurable_sum _ (fun k _ => cnt_meas _ t)
  have hm2 : Measurable (fun ω => ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) :=
    Finset.measurable_sum _ (fun k _ => mx_meas _ t)
  have hint : ∫⁻ ω, ((∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω +
        ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) +
        ∑ k, mx (n.primitives.gamma k) t ω) ∂n.μ ≤ (B : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by
    have hm12 : Measurable (fun ω => ∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω +
        ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1,
      lintegral_finsetSum _ (fun k _ => cnt_meas _ t), lintegral_finsetSum _ (fun k _ => mx_meas _ t),
      lintegral_finsetSum _ (fun k _ => mx_meas _ t), hB]
    push_cast
    simp only [add_mul, Finset.sum_mul]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun k _ => (hCx k t).1)
      (Finset.sum_le_sum fun k _ => (hCx k t).2)) (Finset.sum_le_sum fun k _ => (hCg k t).2)
  calc ∫⁻ ω, (n.size (n.process.X x t ω) : ℝ≥0∞) ∂n.μ
      ≤ ∫⁻ ω, ((n.size x : ℝ≥0∞) +
        ((∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω +
        ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) +
        ∑ k, mx (n.primitives.gamma k) t ω)) ∂n.μ :=
        lintegral_mono_ae (hgood.mono fun ω hω => size_bound n ω hω x t)
    _ = (n.size x : ℝ≥0∞) + ∫⁻ ω, ((∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω +
        ∑ k : {k : Fin K // k ∈ d.external}, mx (n.primitives.xi k) t ω) +
        ∑ k, mx (n.primitives.gamma k) t ω) ∂n.μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (n.size x : ℝ≥0∞) + (B : ℝ≥0∞) * ((t : ℝ≥0∞) + 1) := by gcongr
    _ = ENNReal.ofReal ((n.size x : ℝ) + (B : ℝ) * ((t : ℝ) + 1)) := by
        rw [show ((n.size x : ℝ) + (B : ℝ) * ((t : ℝ) + 1)) = ((n.size x + B * (t + 1) : ℝ≥0) : ℝ) by
          push_cast; ring, ENNReal.ofReal_coe_nnreal]
        push_cast; rfl

end net
end BQ3_MOM

namespace BQ3_MOM

section lin
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma cnt_lin (r : PositiveIID Ω μ) (ω : Ω) (hg : RenewalGood r ω) (hm : 0 < renewalMean r)
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      cnt r t ω ≤ ENNReal.ofReal ((1 / renewalMean r + δ) * t + C) := by
  set m := renewalMean r with hmdef
  set m' := m / (1 + m * δ) with hm'def
  have hden : 0 < 1 + m * δ := by positivity
  have hm'pos : 0 < m' := div_pos hm hden
  have hm'lt : m' < m := by
    rw [hm'def, div_lt_iff₀ hden]; have := mul_pos (mul_pos hm hm) hδ; nlinarith
  have hinv : 1 / m' = 1 / m + δ := by
    rw [hm'def]; field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hg).1 m' hm'lt)
  refine ⟨(N : ℝ) + 1, by positivity, fun t => ?_⟩
  unfold cnt
  refine iSup₂_le (fun j hj => ?_)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hpos : 0 ≤ 1 / m + δ := by positivity
  by_cases hjN : N ≤ j ∧ 1 ≤ j
  · have h1 := hN j hjN.1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hjN.2
    rw [lt_div_iff₀ hjpos] at h1
    have hS : ((renewalSum r j ω : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hj
    have : (j : ℝ) ≤ (1 / m + δ) * t := by
      rw [← hinv, one_div, ← div_eq_inv_mul, le_div_iff₀ hm'pos]; linarith
    have : (0:ℝ) ≤ N := by positivity
    linarith
  · have : (j : ℝ) + 1 ≤ N + 1 := by
      have : j < N ∨ j = 0 := by omega
      rcases this with h | h
      · have : (j : ℝ) < N := by exact_mod_cast h
        linarith
      · subst h; simp
    have : 0 ≤ (1 / m + δ) * t := mul_nonneg hpos ht0
    linarith

end lin

section net2
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma ext_rate (n : HLNetwork d S Ω) (k : {k : Fin K // k ∈ d.external}) :
    1 / renewalMean (n.primitives.xi k) = d.alpha k ∧ 0 < renewalMean (n.primitives.xi k) := by
  rw [n.primitives.xi_mean k]
  have := d.alpha_pos k k.2
  exact ⟨by simp, by positivity⟩

lemma sum_ext_le_mass (d : NetworkData K J) :
    ∑ k : {k : Fin K // k ∈ d.external}, d.alpha k ≤ mass d.alpha := by
  unfold mass
  rw [Finset.sum_coe_sort d.external (fun k => d.alpha k)]
  calc ∑ k ∈ d.external, d.alpha k ≤ ∑ k ∈ d.external, |d.alpha k| :=
        Finset.sum_le_sum (fun k _ => le_abs_self _)
    _ ≤ ∑ k, |d.alpha k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => abs_nonneg _)

theorem clause1 (n : HLNetwork d S Ω) (c : ℝ≥0) (hc : 0 < c) (ω : Ω)
    (hω : PrimitiveGood n.primitives ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ x, R ≤ n.size x →
      (n.zMass (n.process.X x (c * n.size x) ω) : ℝ) / n.size x ≤ c * mass d.alpha + 1 + ε := by
  set L : ℝ := (Fintype.card {k : Fin K // k ∈ d.external} : ℝ) with hL
  have hL0 : 0 ≤ L := by positivity
  set δ : ℝ := ε / (2 * (c * L + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hcLδ : (c : ℝ) * L * δ ≤ ε / 2 := by
    rw [hδ]
    have h1 : (0:ℝ) < c * L + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hC : ∀ k : {k : Fin K // k ∈ d.external}, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      cnt (n.primitives.xi k) t ω ≤ ENNReal.ofReal ((d.alpha k + δ) * t + C) := by
    intro k
    obtain ⟨h1, h2⟩ := ext_rate n k
    obtain ⟨C, hC0, hC⟩ := cnt_lin (n.primitives.xi k) ω (hω.1 k) h2 δ hδpos
    exact ⟨C, hC0, fun t => by rw [← h1]; exact hC t⟩
  choose C hC0 hCb using hC
  set SC : ℝ := ∑ k, C k with hSC
  have hSC0 : 0 ≤ SC := Finset.sum_nonneg (fun k _ => hC0 k)
  refine ⟨(2 * SC / ε + 1).toNNReal, fun x hx => ?_⟩
  set s : ℝ≥0 := n.size x with hs
  have hsR : 2 * SC / ε + 1 ≤ (s : ℝ) := by
    have := (Real.toNNReal_le_iff_le_coe).1 hx; exact this
  have hspos : (0 : ℝ) < s := by
    have : 0 ≤ 2 * SC / ε := by positivity
    linarith
  have hSCs : SC ≤ ε / 2 * s := by
    have : 2 * SC / ε ≤ s := by linarith
    rw [div_le_iff₀ hε] at this; nlinarith
  obtain ⟨hz, -, -, -⟩ := Aux.pathwise_bounds n ω hω x (c * s)

  have hzr : (n.zMass (n.process.X x (c * s) ω) : ℝ) ≤ (n.zMass x : ℝ) +
      ∑ k : {k : Fin K // k ∈ d.external}, ((d.alpha k + δ) * ((c * s : ℝ≥0) : ℝ) + C k) := by
    have hnn : 0 ≤ (n.zMass x : ℝ) +
        ∑ k : {k : Fin K // k ∈ d.external}, ((d.alpha k + δ) * ((c * s : ℝ≥0) : ℝ) + C k) := by
      refine add_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg (fun k _ => ?_))
      have := d.alpha_pos k k.2
      have := hC0 k
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hnn, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add (NNReal.coe_nonneg _) (Finset.sum_nonneg (fun k _ => by
        have := d.alpha_pos k k.2
        have := hC0 k
        positivity)), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        have := d.alpha_pos k k.2
        have := hC0 k
        positivity)]
    refine hz.trans ?_
    gcongr with k _
    exact hCb k _
  have hzx : (n.zMass x : ℝ) ≤ s := by
    have : n.zMass x ≤ n.size x := by
      simp only [HLNetwork.zMass, HLNetwork.size, stateSize]
      exact le_add_right (le_add_right le_rfl)
    exact_mod_cast this
  have hsum : ∑ k : {k : Fin K // k ∈ d.external}, ((d.alpha k + δ) * ((c * s : ℝ≥0) : ℝ) + C k) =
      (c * s) * (∑ k : {k : Fin K // k ∈ d.external}, d.alpha k) + c * s * L * δ + SC := by
    rw [Finset.sum_add_distrib, ← hSC]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    push_cast; ring
  have hmass := sum_ext_le_mass d
  rw [div_le_iff₀ hspos]
  have hc0 : (0 : ℝ) ≤ c := c.2
  have e1 : (c : ℝ) * s * (∑ k : {k : Fin K // k ∈ d.external}, d.alpha k) ≤ c * s * mass d.alpha :=
    mul_le_mul_of_nonneg_left hmass (by positivity)
  have e2 : (c : ℝ) * s * L * δ ≤ ε / 2 * s := by
    have := mul_le_mul_of_nonneg_right hcLδ hspos.le
    nlinarith
  rw [hsum] at hzr
  nlinarith

end net2

end BQ3_MOM

namespace BQ3_MOM

theorem length_eq_sum {K : ℕ} (l : List (Fin K × ℝ≥0)) :
    l.length = ∑ k : Fin K, (l.filter (fun q => q.1 = k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : ∀ k : Fin K, ((a :: l).filter (fun q => q.1 = k)).length =
        (if a.1 = k then 1 else 0) + (l.filter (fun q => q.1 = k)).length := by
      intro k
      rw [List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, ← ih,
      Finset.sum_ite_eq]
    simp [Nat.add_comm]

lemma key_ineq (f g H a M L : ℝ≥0∞) (ha : a ≠ ⊤) (hL : L ≠ ⊤) (hM : M = 2 * (L + 1) * a)
    (hM2 : 2 ≤ M) (hf : f ≤ 1 + g) (hg : g ≤ H + L * a) (hMf : M ≤ f) :
    f ≤ 2 * (L + 1) * H := by
  by_cases hH : H = ⊤
  · rw [hH, ENNReal.mul_top (by positivity)]; exact le_top
  lift a to ℝ≥0 using ha
  lift L to ℝ≥0 using hL
  lift H to ℝ≥0 using hH
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩) hg
  lift g to ℝ≥0 using hgt
  have hft : f ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩) hf
  lift f to ℝ≥0 using hft
  subst hM
  norm_cast at hM2 hf hg hMf ⊢
  rw [← NNReal.coe_le_coe] at hM2 hf hg hMf ⊢
  push_cast at hM2 hf hg hMf ⊢
  have hL0 : (0 : ℝ) ≤ L := L.2
  have h1 : (a : ℝ) ≤ H := by nlinarith
  have hLa : (L : ℝ) * a ≤ L * H := mul_le_mul_of_nonneg_left h1 hL0
  nlinarith

section net3
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma zMass_eq (n : HLNetwork d S Ω) (y : S) :
    n.zMass y = ((∑ k, queueCount (n.states.coordinates y).1 k : ℕ) : ℝ≥0) := by
  simp only [HLNetwork.zMass, queueCount]
  rw [length_eq_sum]

lemma zMass_meas (n : HLNetwork d S Ω) : Measurable (fun y => n.zMass y) := by
  have : (fun y => n.zMass y) =
      (fun m : ℕ => (m : ℝ≥0)) ∘ (fun y => ∑ k, queueCount (n.states.coordinates y).1 k) := by
    funext y; exact zMass_eq n y
  rw [this]
  exact measurable_from_nat.comp (Finset.measurable_sum _ (fun k _ => n.states.measurable_z k))

lemma zMass_le_size (n : HLNetwork d S Ω) (x : S) : n.zMass x ≤ n.size x := by
  simp only [HLNetwork.zMass, HLNetwork.size, stateSize]
  exact le_add_right (le_add_right le_rfl)

lemma zbound_div (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω)
    (x : S) (t : ℝ≥0) (ht : 1 ≤ t) (hx : n.size x ≤ t) :
    (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t ≤
      1 + ∑ k : {k : Fin K // k ∈ d.external}, renewalB1 (n.primitives.xi k) t ω := by
  obtain ⟨hz, -, -, -⟩ := Aux.pathwise_bounds n ω hω x t
  have h1 : (n.zMass x : ℝ≥0∞) / t ≤ 1 := by
    apply ENNReal.div_le_of_le_mul
    rw [one_mul]; exact_mod_cast (zMass_le_size n x).trans hx
  calc (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t
      ≤ ((n.zMass x : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω) / t := by
        gcongr; exact hz
    _ = (n.zMass x : ℝ≥0∞) / t + ∑ k : {k : Fin K // k ∈ d.external}, renewalB1 (n.primitives.xi k) t ω := by
        rw [ENNReal.add_div]; congr 1; rw [div_eq_mul_inv, Finset.sum_mul]; rfl
    _ ≤ _ := by gcongr

theorem clause3 (n : HLNetwork d S Ω) :
    ∃ C : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∀ x, n.size x ≤ t →
      (∫⁻ ω, (n.zMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ) / t ≤ C := by
  have := n.primitives.probability
  choose Cx hCx using fun k : {k : Fin K // k ∈ d.external} =>
    renewal_expect (μ := n.μ) (n.primitives.xi k)
  refine ⟨1 + 2 * ∑ k, Cx k, fun t ht x hx => ?_⟩
  apply ENNReal.div_le_of_le_mul
  have hgood := Aux.primitive_good_ae n.primitives
  have ht2 : (t : ℝ≥0∞) + 1 ≤ 2 * t := by
    have : (1 : ℝ≥0∞) ≤ t := by exact_mod_cast ht
    calc (t : ℝ≥0∞) + 1 ≤ t + t := by gcongr
      _ = 2 * t := (two_mul _).symm
  calc ∫⁻ ω, (n.zMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ
      ≤ ∫⁻ ω, ((n.zMass x : ℝ≥0∞) +
          ∑ k : {k : Fin K // k ∈ d.external}, cnt (n.primitives.xi k) t ω) ∂n.μ :=
        lintegral_mono_ae (hgood.mono fun ω hω => (Aux.pathwise_bounds n ω hω x t).1)
    _ = (n.zMass x : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external},
          ∫⁻ ω, cnt (n.primitives.xi k) t ω ∂n.μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ (fun k _ => cnt_meas _ t)]
    _ ≤ (t : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external}, (Cx k : ℝ≥0∞) * (2 * t) := by
        gcongr with k _
        · exact_mod_cast (zMass_le_size n x).trans hx
        · exact (hCx k t).1.trans (by gcongr)
    _ = ((1 + 2 * ∑ k, Cx k : ℝ≥0) : ℝ≥0∞) * t := by
        push_cast
        simp only [add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl (fun k _ => by ring)

theorem clause2 (n : HLNetwork d S Ω) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ M₀ : ℝ≥0, ∀ M ≥ M₀, ∀ t : ℝ≥0, 1 ≤ t →
      ∀ x, n.size x ≤ t →
        (∫⁻ ω in {ω | M * t ≤ n.zMass (n.process.X x t ω)},
          (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t ∂n.μ) ≤ ε := by
  have := n.primitives.probability
  set L : ℕ := Fintype.card {k : Fin K // k ∈ d.external} with hL
  set ε' : ℝ≥0 := ε / (2 * ((L : ℝ≥0) + 1) * ((L : ℝ≥0) + 1)) with hε'
  have hε'pos : 0 < ε' := by rw [hε']; positivity
  have hT : ∀ k : {k : Fin K // k ∈ d.external}, ∃ M₀ : ℝ≥0, ∀ M ≥ M₀, ∀ t : {t : ℝ≥0 // 1 ≤ t},
      (∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ renewalB1 (n.primitives.xi k) t.1 ω},
        renewalB1 (n.primitives.xi k) t.1 ω ∂n.μ) ≤ ε' :=
    fun k => (lemma_4_13 n.μ (n.primitives.xi k)).1 ε' hε'pos
  choose M0 hM0 using hT
  refine ⟨2 + 2 * ((L : ℝ≥0) + 1) * ∑ k, M0 k, fun M hM t ht x hx => ?_⟩
  have hgood := Aux.primitive_good_ae n.primitives
  have hden : (0 : ℝ≥0) < 2 * ((L : ℝ≥0) + 1) := by positivity
  set a : ℝ≥0 := M / (2 * ((L : ℝ≥0) + 1)) with ha
  have haM : M = 2 * ((L : ℝ≥0) + 1) * a := by rw [ha, mul_div_cancel₀ _ hden.ne']
  have hM2 : (2 : ℝ≥0) ≤ M := le_trans le_self_add hM
  have haM0 : ∀ k, M0 k ≤ a := by
    intro k
    have h1 : M0 k ≤ ∑ k, M0 k := Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ k)
    have h2 : 2 * ((L : ℝ≥0) + 1) * ∑ k, M0 k ≤ M := le_trans le_add_self hM
    rw [ha, le_div_iff₀ hden]
    calc M0 k * (2 * ((L : ℝ≥0) + 1)) ≤ (∑ k, M0 k) * (2 * ((L : ℝ≥0) + 1)) := by gcongr
      _ = 2 * ((L : ℝ≥0) + 1) * ∑ k, M0 k := mul_comm _ _
      _ ≤ M := h2
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
    exact_mod_cast this.ne'
  set G : {k : Fin K // k ∈ d.external} → Ω → ℝ≥0∞ := fun k ω => renewalB1 (n.primitives.xi k) t ω
    with hG
  set H : Ω → ℝ≥0∞ := fun ω => ∑ k, Set.indicator {ω | (a : ℝ≥0∞) ≤ G k ω} (G k) ω with hH
  have hGm : ∀ k, Measurable (G k) := fun k => B1_meas _ t
  have hA : MeasurableSet {ω | M * t ≤ n.zMass (n.process.X x t ω)} :=
    measurableSet_le measurable_const ((zMass_meas n).comp (X_meas n x t))
  have hpt : ∀ᵐ ω ∂n.μ, ω ∈ {ω | M * t ≤ n.zMass (n.process.X x t ω)} →
      (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t ≤ 2 * ((L : ℝ≥0∞) + 1) * H ω := by
    filter_upwards [hgood] with ω hω hωA
    have hMf : (M : ℝ≥0∞) ≤ (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.coe_ne_top)]
      exact_mod_cast hωA
    have hg : ∑ k, G k ω ≤ H ω + (L : ℝ≥0∞) * a := by
      have : ∀ k, G k ω ≤ Set.indicator {ω | (a : ℝ≥0∞) ≤ G k ω} (G k) ω + a := by
        intro k
        by_cases hk : (a : ℝ≥0∞) ≤ G k ω
        · rw [Set.indicator_of_mem (show ω ∈ {ω | (a : ℝ≥0∞) ≤ G k ω} from hk)]; exact le_self_add
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | (a : ℝ≥0∞) ≤ G k ω} from hk), zero_add]
          exact (not_le.mp hk).le
      calc ∑ k, G k ω ≤ ∑ k, (Set.indicator {ω | (a : ℝ≥0∞) ≤ G k ω} (G k) ω + a) :=
            Finset.sum_le_sum (fun k _ => this k)
        _ = H ω + (L : ℝ≥0∞) * a := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact key_ineq _ _ _ _ _ _ ENNReal.coe_ne_top (ENNReal.natCast_ne_top L)
      (by rw [haM]; push_cast; ring) (by exact_mod_cast hM2)
      (zbound_div n ω hω x t ht hx) hg hMf
  calc (∫⁻ ω in {ω | M * t ≤ n.zMass (n.process.X x t ω)},
          (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t ∂n.μ)
      ≤ ∫⁻ ω in {ω | M * t ≤ n.zMass (n.process.X x t ω)}, 2 * ((L : ℝ≥0∞) + 1) * H ω ∂n.μ :=
        lintegral_mono_ae ((ae_restrict_iff' hA).2 hpt)
    _ ≤ ∫⁻ ω, 2 * ((L : ℝ≥0∞) + 1) * H ω ∂n.μ := setLIntegral_le_lintegral _ _
    _ = 2 * ((L : ℝ≥0∞) + 1) * ∑ k, ∫⁻ ω in {ω | (a : ℝ≥0∞) ≤ G k ω}, G k ω ∂n.μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun k _ =>
          (hGm k).indicator (measurableSet_le measurable_const (hGm k))))]
        congr 1
        rw [lintegral_finsetSum _ (fun k _ =>
          (hGm k).indicator (measurableSet_le measurable_const (hGm k)))]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact lintegral_indicator (measurableSet_le measurable_const (hGm k)) _
    _ ≤ 2 * ((L : ℝ≥0∞) + 1) * ∑ k : {k : Fin K // k ∈ d.external}, (ε' : ℝ≥0∞) := by
        gcongr with k _
        exact hM0 k a (haM0 k) ⟨t, ht⟩
    _ = ((2 * ((L : ℝ≥0) + 1) * (L * ε') : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
    _ ≤ ε := by
        have : 2 * ((L : ℝ≥0) + 1) * (L * ε') ≤ ε := by
          rw [hε', ← NNReal.coe_le_coe]
          push_cast
          have hL0 : (0 : ℝ) ≤ L := by positivity
          rw [show (2 * ((L : ℝ) + 1) * (L * ((ε : ℝ) / (2 * (L + 1) * (L + 1))))) =
            (L / (L + 1)) * ε by field_simp]
          have : (L : ℝ) / (L + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have hε0 : (0 : ℝ) ≤ ε := ε.2
          nlinarith
        exact_mod_cast this

end net3

end BQ3_MOM

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) :
    (∀ c : ℝ≥0, 0 < c → ∀ ω, PrimitiveGood n.primitives ω →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ x, R ≤ n.size x →
        (n.zMass (n.process.X x (c * n.size x) ω) : ℝ) / n.size x ≤
          c * mass d.alpha + 1 + ε) ∧
    (∀ ε : ℝ≥0, 0 < ε → ∃ M₀ : ℝ≥0, ∀ M ≥ M₀, ∀ t : ℝ≥0, 1 ≤ t →
      ∀ x, n.size x ≤ t →
        (∫⁻ ω in {ω | M * t ≤ n.zMass (n.process.X x t ω)},
          (n.zMass (n.process.X x t ω) : ℝ≥0∞) / t ∂n.μ) ≤ ε) ∧
    (∃ C : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∀ x, n.size x ≤ t →
      (∫⁻ ω, (n.zMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ) / t ≤ C) :=
  ⟨fun c hc ω hω ε hε => BQ3_MOM.clause1 n c hc ω hω ε hε,
   fun ε hε => BQ3_MOM.clause2 n ε hε, BQ3_MOM.clause3 n⟩
