-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:31.69777+00:00
-- url     : https://prove2.me/submissions/f5ce8ab1-6886-4d61-9ab5-232ab0e0998a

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

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (n.size y) ∂(n.process.transition t x) ≤
        ENNReal.ofReal (n.size x + b * ((t : ℝ) + 1)) :=
  BQ3_MOM.moment_main n
