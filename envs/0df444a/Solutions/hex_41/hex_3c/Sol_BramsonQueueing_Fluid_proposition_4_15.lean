-- Prove2me | solution 1 for BramsonQueueing.Fluid.proposition_4_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:57.612789+00:00
-- url     : https://prove2.me/submissions/c026b2eb-9840-4575-ad63-bcd03e1afb7b

import Theorems.hex_9f.hex_71.Thm_BramsonQueueing_Fluid_lemma_4_13
import Theorems.hex_81.hex_4e.Thm_BramsonQueueing_Fluid_Aux_pathwise_bounds
import Theorems.hex_03.hex_78.Thm_BramsonQueueing_Fluid_Aux_primitive_good_ae
import Theorems.hex_96.hex_d4.Thm_BramsonQueueing_Fluid_Aux_initial_service_cleared
import Theorems.hex_06.hex_64.Thm_BramsonQueueing_Fluid_Aux_subcritical_of_fluid_limits_stable

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

namespace BQ3_P15

section Ren
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def Mx (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞)

lemma Mx_mono (r : PositiveIID Ω μ) (ω : Ω) : Monotone (fun t => Mx r t ω) := by
  intro s t hst
  exact iSup_le fun m => iSup_le fun h => le_iSup₂_of_le (f := fun m (_ : renewalSum r m ω ≤ t) =>
    (r.beta m ω : ℝ≥0∞)) m (h.trans hst) le_rfl

lemma Mx_meas (r : PositiveIID Ω μ) (t : ℝ≥0) : Measurable (Mx r t) := by
  unfold Mx
  refine Measurable.iSup fun m => ?_
  have hS : Measurable (fun ω => renewalSum r m ω) := by
    unfold renewalSum; exact Finset.measurable_sum _ (fun i _ => r.measurable i)
  have : (fun ω => ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞)) =
      fun ω => if renewalSum r m ω ≤ t then (r.beta m ω : ℝ≥0∞) else 0 := by
    funext ω; split_ifs with h <;> simp [h]
  rw [this]
  exact Measurable.ite (measurableSet_le hS measurable_const)
    (r.measurable m).coe_nnreal_ennreal measurable_const

lemma Mx_eq (r : PositiveIID Ω μ) (t : ℝ≥0) (ht : 1 ≤ t) (ω : Ω) :
    Mx r t ω = renewalB2 r t ω * t := by
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht).ne'
  exact (ENNReal.div_mul_cancel ht0 ENNReal.coe_ne_top).symm

lemma L3 [IsProbabilityMeasure μ] (r : PositiveIID Ω μ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∫⁻ ω, Mx r t ω ∂μ ≤ (ε : ℝ≥0∞) * t := by
  have h3 := (lemma_4_13 μ r).2.2
  have hev : ∀ᶠ t in atTop, ∫⁻ ω, renewalB2 r t ω ∂μ < ε :=
    (tendsto_order.1 h3).2 _ (by exact_mod_cast hε)
  filter_upwards [hev, eventually_ge_atTop (1:ℝ≥0)] with t ht ht1
  rw [show (fun ω => Mx r t ω) = fun ω => renewalB2 r t ω * t from funext (Mx_eq r t ht1),
    lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  exact mul_le_mul_left ht.le _

lemma L2 [IsProbabilityMeasure μ] (r : PositiveIID Ω μ) (ω : Ω) (hω : RenewalGood r ω)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∀ᶠ t in atTop, Mx r t ω ≤ (ε : ℝ≥0∞) * t := by
  have h2 := (lemma_4_13 μ r).2.1 ω hω
  have hev : ∀ᶠ t in atTop, renewalB2 r t ω < ε :=
    (tendsto_order.1 h2).2 _ (by exact_mod_cast hε)
  filter_upwards [hev, eventually_ge_atTop (1:ℝ≥0)] with t ht ht1
  rw [Mx_eq r t ht1]
  exact mul_le_mul_left ht.le _

lemma L1 [IsProbabilityMeasure μ] (r : PositiveIID Ω μ) :
    ∃ C : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∫⁻ ω, Mx r t ω ∂μ ≤ (C : ℝ≥0∞) * t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (L3 r 1 one_pos)
  refine ⟨max T 1, fun t ht => ?_⟩
  rcases le_total (max T 1) t with h | h
  · calc _ ≤ ((1:ℝ≥0) : ℝ≥0∞) * (t:ℝ≥0∞) := hT t (le_trans (le_max_left _ _) h)
      _ ≤ _ := by gcongr; exact_mod_cast le_max_right _ _
  · calc ∫⁻ ω, Mx r t ω ∂μ ≤ ∫⁻ ω, Mx r (max T 1) ω ∂μ :=
          lintegral_mono fun ω => Mx_mono r ω h
      _ ≤ ((1:ℝ≥0) : ℝ≥0∞) * ((max T 1 : ℝ≥0) : ℝ≥0∞) := hT _ (le_max_left _ _)
      _ ≤ _ := by
        rw [ENNReal.coe_one, one_mul]
        exact le_mul_of_one_le_right' (by exact_mod_cast ht)

end Ren

section Net
variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)

noncomputable def gu (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  if h : k ∈ d.external then Mx (n.primitives.xi ⟨k, h⟩) t ω else 0

noncomputable def gv (k : Fin K) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  Mx (n.primitives.gamma k) t ω

lemma gu_meas (k : Fin K) (t : ℝ≥0) : Measurable (gu n k t) := by
  unfold gu
  by_cases h : k ∈ d.external
  · simp only [h, dite_true]; exact Mx_meas _ t
  · simp only [h, dite_false]; exact measurable_const

lemma gv_meas (k : Fin K) (t : ℝ≥0) : Measurable (gv n k t) := Mx_meas _ t

lemma u_le_size (x : S) (k : Fin K) : (n.states.coordinates x).1.u k ≤ n.size x := by
  unfold HLNetwork.size stateSize
  calc (n.states.coordinates x).1.u k ≤ ∑ i, (n.states.coordinates x).1.u i :=
        Finset.single_le_sum (fun i _ => bot_le) (Finset.mem_univ k)
    _ ≤ _ := le_add_right (le_add_left le_rfl)

lemma v_le_size (x : S) (k : Fin K) : (n.states.coordinates x).1.v k ≤ n.size x := by
  unfold HLNetwork.size stateSize
  calc (n.states.coordinates x).1.v k ≤ ∑ i, (n.states.coordinates x).1.v i :=
        Finset.single_le_sum (fun i _ => bot_le) (Finset.mem_univ k)
    _ ≤ _ := le_add_left le_rfl

lemma vMass_le_size (x : S) : n.vMass x ≤ n.size x := by
  unfold HLNetwork.size stateSize HLNetwork.vMass
  exact le_add_left le_rfl

lemma u_bound {ω : Ω} (hω : PrimitiveGood n.primitives ω) (x : S) (t : ℝ≥0)
    (hux : ∀ k, (n.states.coordinates x).1.u k ≤ t) :
    (n.uMass (n.process.X x t ω) : ℝ≥0∞) ≤ ∑ k, gu n k t ω := by
  have hp := Aux.pathwise_bounds n ω hω x t
  unfold HLNetwork.uMass
  rw [ENNReal.coe_finset_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold gu
  by_cases h : k ∈ d.external
  · simp only [h, dite_true]
    have := hp.2.1 ⟨k, h⟩
    rw [tsub_eq_zero_of_le (hux k)] at this
    simpa [Mx] using this
  · simp only [h, dite_false]
    have := hp.2.2.1 ⟨k, h⟩
    simp [this]

lemma v_bound {ω : Ω} (hω : PrimitiveGood n.primitives ω) (x : S) (t : ℝ≥0) :
    (n.vMass (n.process.X x t ω) : ℝ≥0∞) ≤ ∑ k,
      ((if (n.path x ω).D t k = 0 then ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0)
        + gv n k t ω) := by
  have hp := Aux.pathwise_bounds n ω hω x t
  unfold HLNetwork.vMass
  rw [ENNReal.coe_finset_sum]
  exact Finset.sum_le_sum fun k _ => hp.2.2.2 k

lemma gu_int [IsProbabilityMeasure n.μ] (k : Fin K) :
    ∃ C : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∫⁻ ω, gu n k t ω ∂n.μ ≤ (C : ℝ≥0∞) * t := by
  unfold gu
  by_cases h : k ∈ d.external
  · simp only [h, dite_true]; exact L1 _
  · simp only [h, dite_false]; exact ⟨0, fun t _ => by simp⟩

lemma part92 : ∃ C : ℝ≥0, ∀ t : ℝ≥0, 1 ≤ t → ∀ x, n.size x ≤ t →
    (∫⁻ ω, (n.uMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ) / t ≤ C ∧
    (∫⁻ ω, (n.vMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ) / t ≤ C := by
  have := n.primitives.probability
  have hgood := Aux.primitive_good_ae n.primitives
  choose Cu hCu using gu_int n
  choose Cv hCv using fun k : Fin K => L1 (n.primitives.gamma k)
  refine ⟨∑ k, Cu k + (1 + ∑ k, Cv k), fun t ht x hx => ⟨?_, ?_⟩⟩
  · apply ENNReal.div_le_of_le_mul
    calc ∫⁻ ω, (n.uMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ
        ≤ ∫⁻ ω, ∑ k, gu n k t ω ∂n.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with ω hω
          exact u_bound n hω x t fun k => (u_le_size n x k).trans hx
      _ = ∑ k, ∫⁻ ω, gu n k t ω ∂n.μ := lintegral_finset_sum _ fun k _ => gu_meas n k t
      _ ≤ ∑ k, (Cu k : ℝ≥0∞) * t := Finset.sum_le_sum fun k _ => hCu k t ht
      _ = ((∑ k, Cu k : ℝ≥0) : ℝ≥0∞) * t := by rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · apply ENNReal.div_le_of_le_mul
    calc ∫⁻ ω, (n.vMass (n.process.X x t ω) : ℝ≥0∞) ∂n.μ
        ≤ ∫⁻ ω, ((n.vMass x : ℝ≥0∞) + ∑ k, gv n k t ω) ∂n.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with ω hω
          refine (v_bound n hω x t).trans ?_
          rw [Finset.sum_add_distrib]
          gcongr
          unfold HLNetwork.vMass
          rw [ENNReal.coe_finset_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> simp
      _ = (n.vMass x : ℝ≥0∞) + ∑ k, ∫⁻ ω, gv n k t ω ∂n.μ := by
          rw [lintegral_add_left measurable_const,
            lintegral_finset_sum _ fun k _ => gv_meas n k t, lintegral_const, measure_univ, mul_one]
      _ ≤ (t : ℝ≥0∞) + ∑ k, (Cv k : ℝ≥0∞) * t := by
          gcongr with k
          · exact_mod_cast (vMass_le_size n x).trans hx
          · exact hCv k t ht
      _ = ((1 + ∑ k, Cv k : ℝ≥0) : ℝ≥0∞) * t := by
          rw [← Finset.sum_mul]; push_cast; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _

omit [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] in
lemma arith (K : ℕ) (ε c : ℝ≥0) :
    (K : ℝ≥0) * (ε / (K * (c + 1) + 1)) * (1 + c) ≤ ε := by
  have hD : (0 : ℝ≥0) < K * (c + 1) + 1 := by positivity
  calc (K : ℝ≥0) * (ε / (K * (c + 1) + 1)) * (1 + c)
      = ε / (K * (c + 1) + 1) * (K * (c + 1)) := by ring
    _ ≤ ε / (K * (c + 1) + 1) * (K * (c + 1) + 1) := mul_le_mul_right (le_add_right le_rfl) _
    _ = ε := div_mul_cancel₀ ε hD.ne'

omit [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] in
lemma arith2 (K : ℕ) (ε c : ℝ≥0) :
    (K : ℝ≥0) * (ε / (K * (c + 1) + 1)) * c ≤ ε :=
  (mul_le_mul_right (le_add_self : c ≤ 1 + c) _).trans (arith K ε c)

lemma pu {ω : Ω} (hω : PrimitiveGood n.primitives ω) (c : ℝ≥0) (hc : 1 ≤ c) :
    VanishesAtLargeStates n (fun x =>
      (n.uMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) / n.size x) := by
  have := n.primitives.probability
  intro ε hε
  set δ : ℝ≥0 := ε / (K * (c + 1) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev : ∀ᶠ t in atTop, ∀ k, gu n k t ω ≤ (δ : ℝ≥0∞) * t := eventually_all.2 fun k => by
    unfold gu
    by_cases h : k ∈ d.external
    · simp only [h, dite_true]; exact L2 _ ω (hω.1 ⟨k, h⟩) δ hδ
    · simp only [h, dite_false]; exact Eventually.of_forall fun t => bot_le
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨max T 1, fun x hx => ?_⟩
  have hcs : n.size x ≤ c * n.size x := le_mul_of_one_le_left bot_le hc
  apply ENNReal.div_le_of_le_mul
  calc (n.uMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞)
      ≤ ∑ k, gu n k (c * n.size x) ω :=
        u_bound n hω x _ (fun k => (u_le_size n x k).trans hcs)
    _ ≤ ∑ k : Fin K, (δ : ℝ≥0∞) * ((c * n.size x : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ => hT _ (((le_max_left _ _).trans hx).trans hcs) k
    _ = (((K : ℝ≥0) * δ * c * n.size x : ℝ≥0) : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (ε : ℝ≥0∞) * n.size x := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (mul_le_mul_left (arith2 K ε c) _)

lemma ite_vanish {ω : Ω} (hω : PrimitiveGood n.primitives ω) (c₁ c : ℝ≥0) (hc : c₁ ≤ c)
    (R₀ : ℝ≥0) (hR : ∀ R ≥ R₀, ∀ x, n.size x ≤ R → ∀ k,
      0 < queueCount (n.states.coordinates x).1 k → (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k)
    (x : S) (hx : R₀ ≤ n.size x) (k : Fin K) :
    (if (n.path x ω).D (c * n.size x) k = 0 then ((n.states.coordinates x).1.v k : ℝ≥0∞)
      else 0) = 0 := by
  by_cases hq : queueCount (n.states.coordinates x).1 k = 0
  · have := (((n.states.coordinates x).2.2.2.1 k).1 hq).1
    simp [this]
  · have h1 := hR _ hx x le_rfl k (Nat.pos_of_ne_zero hq)
    have h2 := ((n.regular x ω hω).2.2.1 k).2.1 (mul_le_mul_left hc (n.size x))
    have : (n.path x ω).D (c * n.size x) k ≠ 0 := by
      intro h0; simp only at h2; linarith
    simp [this]

lemma pv {ω : Ω} (hω : PrimitiveGood n.primitives ω) (c₁ c : ℝ≥0) (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c)
    (hidle : ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ x, n.size x ≤ R → ∀ k,
      0 < queueCount (n.states.coordinates x).1 k → (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k) :
    VanishesAtLargeStates n (fun x =>
      (n.vMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) / n.size x) := by
  have := n.primitives.probability
  obtain ⟨R₀, hR⟩ := hidle
  intro ε hε
  set δ : ℝ≥0 := ε / (K * (c + 1) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev : ∀ᶠ t in atTop, ∀ k, gv n k t ω ≤ (δ : ℝ≥0∞) * t :=
    eventually_all.2 fun k => L2 _ ω (hω.2.1 k) δ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨max T R₀, fun x hx => ?_⟩
  have hcs : n.size x ≤ c * n.size x := le_mul_of_one_le_left bot_le (hc₁.trans hc)
  apply ENNReal.div_le_of_le_mul
  calc (n.vMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞)
      ≤ ∑ k, ((if (n.path x ω).D (c * n.size x) k = 0 then
          ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) + gv n k (c * n.size x) ω) :=
        v_bound n hω x _
    _ = ∑ k, gv n k (c * n.size x) ω := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_vanish n hω c₁ c hc R₀ hR x ((le_max_right _ _).trans hx) k, zero_add]
    _ ≤ ∑ k : Fin K, (δ : ℝ≥0∞) * ((c * n.size x : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ => hT _ (((le_max_left _ _).trans hx).trans hcs) k
    _ = (((K : ℝ≥0) * δ * c * n.size x : ℝ≥0) : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (ε : ℝ≥0∞) * n.size x := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (mul_le_mul_left (arith2 K ε c) _)

lemma gu_L3 [IsProbabilityMeasure n.μ] (k : Fin K) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∫⁻ ω, gu n k t ω ∂n.μ ≤ (δ : ℝ≥0∞) * t := by
  unfold gu
  by_cases h : k ∈ d.external
  · simp only [h, dite_true]; exact L3 _ δ hδ
  · simp only [h, dite_false]; exact Eventually.of_forall fun t => by simp

lemma eu (c : ℝ≥0) (hc : 1 ≤ c) :
    VanishesAtLargeStates n (fun x =>
      (∫⁻ ω, (n.uMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) ∂n.μ) / n.size x) := by
  have := n.primitives.probability
  have hgood := Aux.primitive_good_ae n.primitives
  intro ε hε
  set δ : ℝ≥0 := ε / (K * (c + 1) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 fun k => gu_L3 n k δ hδ)
  refine ⟨T, fun x hx => ?_⟩
  have hcs : n.size x ≤ c * n.size x := le_mul_of_one_le_left bot_le hc
  apply ENNReal.div_le_of_le_mul
  calc ∫⁻ ω, (n.uMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) ∂n.μ
      ≤ ∫⁻ ω, ∑ k, gu n k (c * n.size x) ω ∂n.μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with ω hω
        exact u_bound n hω x _ fun k => (u_le_size n x k).trans hcs
    _ = ∑ k, ∫⁻ ω, gu n k (c * n.size x) ω ∂n.μ :=
        lintegral_finset_sum _ fun k _ => gu_meas n k _
    _ ≤ ∑ k : Fin K, (δ : ℝ≥0∞) * ((c * n.size x : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ => hT _ (hx.trans hcs) k
    _ = (((K : ℝ≥0) * δ * c * n.size x : ℝ≥0) : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (ε : ℝ≥0∞) * n.size x := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (mul_le_mul_left (arith2 K ε c) _)

lemma small_E (c₁ c : ℝ≥0) (hc : c₁ ≤ c)
    (hidle : ∀ ω, PrimitiveGood n.primitives ω → ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ x,
      n.size x ≤ R → ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
        (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k)
    (η : ℝ≥0) (hη : 0 < η) :
    ∃ R : ℝ≥0, ∀ x, R ≤ n.size x → ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
      n.μ {ω | (n.path x ω).D (c * n.size x) k = 0} ≤ η := by
  have := n.primitives.probability
  have hgood := Aux.primitive_good_ae n.primitives
  let A : ℕ → Set Ω := fun r => {ω | PrimitiveGood n.primitives ω ∧ ∀ x, (r : ℝ≥0) ≤ n.size x →
    ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
      (1 : ℝ) ≤ (n.path x ω).D (c₁ * n.size x) k}
  have hmono : Monotone A := fun r r' h ω hω =>
    ⟨hω.1, fun x hx k hk => hω.2 x ((Nat.cast_le.2 h).trans hx) k hk⟩
  have hcov : {ω | PrimitiveGood n.primitives ω} ⊆ ⋃ r, A r := fun ω hω => by
    obtain ⟨R₀, hR⟩ := hidle ω hω
    exact Set.mem_iUnion.2 ⟨⌈R₀⌉₊, hω, fun x hx k hk =>
      hR _ ((Nat.le_ceil R₀).trans hx) x le_rfl k hk⟩
  have h0 : n.μ (⋃ r, A r)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 hcov) (ae_iff.1 hgood)
  have hU : n.μ (⋃ r, A r) = 1 := by
    refine le_antisymm prob_le_one ?_
    have := measure_union_le (μ := n.μ) (⋃ r, A r) (⋃ r, A r)ᶜ
    rwa [Set.union_compl_self, measure_univ, h0, add_zero] at this
  have hsup : ⨆ r, n.μ (A r) = 1 := by rw [← hmono.measure_iUnion, hU]
  have hlt : (1 : ℝ≥0∞) - η < ⨆ r, n.μ (A r) := by
    rw [hsup]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by exact_mod_cast hη.ne')
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hlt
  refine ⟨r, fun x hx k hk => ?_⟩
  set E := {ω | (n.path x ω).D (c * n.size x) k = 0} with hEdef
  have hE : MeasurableSet E :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp (n.path_measurable x _).2.1)
      measurable_const
  have hdis : Disjoint E (A r) := Set.disjoint_left.2 fun ω hωE hωA => by
    have h1 := hωA.2 x hx k hk
    have h2 := ((n.regular x ω hωA.1).2.2.1 k).2.1 (mul_le_mul_left hc (n.size x))
    simp only [hEdef, Set.mem_setOf_eq] at hωE
    simp only at h2
    linarith
  have hsum : n.μ E + n.μ (A r) ≤ 1 := by
    rw [← measure_union' hdis hE]; exact prob_le_one
  by_contra hcon
  push Not at hcon
  have h3 := ENNReal.add_lt_add hcon hr
  have h1 : (1 : ℝ≥0∞) ≤ (η : ℝ≥0∞) + (1 - η) := by rw [add_comm]; exact le_tsub_add
  exact lt_irrefl _ (h1.trans_lt (h3.trans_le hsum))

lemma ite_meas (x : S) (t : ℝ≥0) (k : Fin K) (v : ℝ≥0∞) :
    (fun ω => if (n.path x ω).D t k = 0 then v else 0) =
      {ω | (n.path x ω).D t k = 0}.indicator (fun _ => v) := by
  funext ω; simp [Set.indicator_apply]

lemma ev (c₁ c : ℝ≥0) (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c)
    (hidle : ∀ ω, PrimitiveGood n.primitives ω → ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ x,
      n.size x ≤ R → ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
        (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k) :
    VanishesAtLargeStates n (fun x =>
      (∫⁻ ω, (n.vMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) ∂n.μ) / n.size x) := by
  have := n.primitives.probability
  have hgood := Aux.primitive_good_ae n.primitives
  intro ε hε
  set δ : ℝ≥0 := ε / (K * (c + 1) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 fun k => L3 (n.primitives.gamma k) δ hδ)
  obtain ⟨R, hR⟩ := small_E n c₁ c hc hidle δ hδ
  refine ⟨max T R, fun x hx => ?_⟩
  have hcs : n.size x ≤ c * n.size x := le_mul_of_one_le_left bot_le (hc₁.trans hc)
  have hEm : ∀ k, MeasurableSet {ω | (n.path x ω).D (c * n.size x) k = 0} := fun k =>
    measurableSet_eq_fun ((measurable_pi_apply k).comp (n.path_measurable x _).2.1)
      measurable_const
  apply ENNReal.div_le_of_le_mul
  calc ∫⁻ ω, (n.vMass (n.process.X x (c * n.size x) ω) : ℝ≥0∞) ∂n.μ
      ≤ ∫⁻ ω, ∑ k, ((if (n.path x ω).D (c * n.size x) k = 0 then
          ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) + gv n k (c * n.size x) ω) ∂n.μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with ω hω
        exact v_bound n hω x _
    _ = ∑ k, (((n.states.coordinates x).1.v k : ℝ≥0∞) *
          n.μ {ω | (n.path x ω).D (c * n.size x) k = 0} +
          ∫⁻ ω, gv n k (c * n.size x) ω ∂n.μ) := by
        rw [lintegral_finset_sum _ fun k _ => by
          rw [show (fun ω => (if (n.path x ω).D (c * n.size x) k = 0 then
              ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) + gv n k (c * n.size x) ω) =
              fun ω => (fun ω => if (n.path x ω).D (c * n.size x) k = 0 then
              ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) ω + gv n k (c * n.size x) ω
              from rfl, ite_meas n x _ k]
          exact (measurable_const.indicator (hEm k)).add (gv_meas n k _)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_add_right _ (gv_meas n k _), ite_meas n x _ k,
          lintegral_indicator_const (hEm k)]
    _ ≤ ∑ k : Fin K, ((δ : ℝ≥0∞) * n.size x + (δ : ℝ≥0∞) * ((c * n.size x : ℝ≥0) : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun k _ => add_le_add ?_ (hT _ (((le_max_left _ _).trans hx).trans hcs) k)
        by_cases hq : queueCount (n.states.coordinates x).1 k = 0
        · have := (((n.states.coordinates x).2.2.2.1 k).1 hq).1
          simp [this]
        · rw [mul_comm]
          exact mul_le_mul' (hR x ((le_max_right _ _).trans hx) k (Nat.pos_of_ne_zero hq))
            (ENNReal.coe_le_coe.2 (v_le_size n x k))
    _ = (((K : ℝ≥0) * δ * (1 + c) * n.size x : ℝ≥0) : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (ε : ℝ≥0∞) * n.size x := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (mul_le_mul_left (arith K ε c) _)

theorem resid (hsub : Subcritical d) : ResidualConclusions n := by
  obtain ⟨c₁, hc₁, hidle⟩ := Aux.initial_service_cleared n hsub
  exact ⟨part92 n, c₁, hc₁, fun c hc => ⟨fun ω hω => ⟨pu n hω c (hc₁.trans hc),
    pv n hω c₁ c hc₁ hc (hidle ω hω)⟩, eu n c (hc₁.trans hc), ev n c₁ c hc₁ hc hidle⟩⟩

end Net
end BQ3_P15

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) :
    (Subcritical d → ResidualConclusions n) ∧
    (FluidLimitsStable n → ResidualConclusions n) :=
  ⟨BQ3_P15.resid n, fun h => BQ3_P15.resid n (Aux.subcritical_of_fluid_limits_stable n h)⟩
