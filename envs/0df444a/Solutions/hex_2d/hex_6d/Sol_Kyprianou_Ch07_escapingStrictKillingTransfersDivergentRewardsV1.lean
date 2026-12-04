-- Prove2me | solution 1 for Kyprianou.Ch07.escapingStrictKillingTransfersDivergentRewardsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:16:17.174649+00:00
-- url     : https://prove2.me/submissions/fb8103b5-6ba1-4681-8f91-651e2fb9a125

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ m, Measurable (X m))
    (F : ℕ → Ω → ℝ) (hFm : ∀ m, Measurable (F m))
    (a L : ℝ) (hL : 0 ≤ L) (hF : ∀ m w, 0 ≤ F m w ∧ F m w ≤ L)
    (T : ℕ → ℕ → Set Ω)
    (hCut : ∀ j m : ℕ, {w | ∀ i < m+1, a-(j:ℝ) < X i w} ⊆ T j m)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1))
    (hDiv : Tendsto (fun n => ∑' m, r n ^ m * ∫ w, F m w ∂P) atTop atTop) :
    ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, C <
      ∑' m, r n ^ m * ∫ w in T j m, F m w ∂P := by
  have escapingKillingRetainsInfinitePositiveRewardV1 {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) (S : ℕ → Ω → ℝ) (hS : ∀ k, Measurable (S k))
      (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) (K : ℝ)
      (hDiv : (∑' n, ∫⁻ ω, F n ω ∂P) = ⊤) :
      Tendsto (fun m : ℕ => ∑' n,
        ∫⁻ ω in {w | ∀ i < n+1, K-(m:ℝ) < S i w}, F n ω ∂P) atTop (𝓝 ⊤) := by
    let B (m n : ℕ) : Set Ω := {w | ∀ i < n+1, K-(m:ℝ) < S i w}
    have hBm (m n : ℕ) : MeasurableSet (B m n) := by
      have he : B m n = ⋂ i : Fin (n+1), {w | K-(m:ℝ) < S i w} := by
        ext w
        simp only [B,Set.mem_setOf_eq,Set.mem_iInter]
        exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (hS i))
    have hB (n : ℕ) : Monotone (fun m => B m n) := by
      intro i j hij w hw k hk
      exact lt_of_le_of_lt (sub_le_sub_left (by exact_mod_cast hij) _) (hw k hk)
    have hMem (n : ℕ) (w : Ω) : ∃ m, w ∈ B m n := by
      have he : ∀ᶠ m : ℕ in atTop, ∀ j ∈ Finset.range (n+1), K-(m:ℝ) < S j w := by
        rw [Finset.eventually_all]
        intro j hj
        obtain ⟨m,hm⟩ := exists_nat_gt (K-S j w)
        filter_upwards [eventually_ge_atTop m] with k hk
        have hk' : (m:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      obtain ⟨m,hm⟩ := he.exists
      exact ⟨m,fun k hk => hm k (Finset.mem_range.mpr hk)⟩
    let G (m n : ℕ) := (B m n).indicator (F n)
    have hG (n : ℕ) : Monotone (fun m => G m n) :=
      fun i j hij w => Set.indicator_le_indicator_of_subset (hB n hij) (fun _ => bot_le) w
    have hSup (n : ℕ) (w : Ω) : (⨆ m, G m n w) = F n w := by
      apply le_antisymm
      · exact iSup_le (fun m => Set.indicator_le_self (B m n) (F n) w)
      · obtain ⟨m,hm⟩ := hMem n w
        exact (Set.indicator_of_mem hm (F n)).symm.le.trans (le_iSup (fun j => G j n w) m)
    have hm (m n : ℕ) : (∫⁻ w, G m n w ∂P) = ∫⁻ w in B m n, F n w ∂P :=
      lintegral_indicator (hBm m n) (F n)
    have hi (n : ℕ) : (⨆ m, ∫⁻ w in B m n, F n w ∂P) = ∫⁻ w, F n w ∂P := by
      calc
        _ = ⨆ m, ∫⁻ w, G m n w ∂P := congrArg iSup (funext fun m => (hm m n).symm)
        _ = ∫⁻ w, ⨆ m, G m n w ∂P :=
          (lintegral_iSup (fun m => (hF n).indicator (hBm m n)) (hG n)).symm
        _ = _ := lintegral_congr (hSup n)
    let Q (m n : ℕ) := ∫⁻ w in B m n, F n w ∂P
    have hQ : Monotone Q := by
      intro i j hij n
      change (∫⁻ w in B i n, F n w ∂P) ≤ ∫⁻ w in B j n, F n w ∂P
      rw [← hm i n,← hm j n]
      exact lintegral_mono (hG n hij)
    have ht : Monotone (fun m => ∑' n, Q m n) :=
      fun i j hij => ENNReal.tsum_le_tsum (hQ hij)
    have heq : (⨆ m, ∑' n, Q m n) = ⊤ := by
      have he := (lintegral_iSup (μ := Measure.count) (f := Q)
        (fun m => measurable_of_countable (Q m)) hQ).symm
      simp only [lintegral_count] at he
      rw [he]
      change (∑' n, ⨆ m, ∫⁻ w in B m n, F n w ∂P) = ⊤
      simp only [hi,hDiv]
    simpa only [heq] using tendsto_atTop_iSup ht
  have divergingDiscountedSumsForceInfinitePositiveTotalV1 (e : ℕ → ℝ) (L : ℝ)
      (he : ∀ n, 0 ≤ e n ∧ e n ≤ L)
      (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
      (hG : Tendsto (fun n => ∑' m, r n ^ m * e m) atTop atTop) :
      (∑' m, ENNReal.ofReal (e m)) = ⊤ := by
    by_contra hh
    let B := ∑' m, ENNReal.ofReal (e m)
    have hB : B ≠ ⊤ := hh
    have hLe (n : ℕ) : (∑' m, r n ^ m * e m) ≤ B.toReal := by
      have h0 (m : ℕ) : 0 ≤ r n ^ m * e m := mul_nonneg (pow_nonneg (hr n).1 _) (he _).1
      have hp (m : ℕ) : r n ^ m * e m ≤ e m :=
        mul_le_of_le_one_left (he _).1 (pow_le_one₀ (hr n).1 (hr n).2.le)
      have hSum : Summable (fun m => r n ^ m * e m) := Summable.of_nonneg_of_le h0
        (fun m => mul_le_mul_of_nonneg_left (he _).2 (pow_nonneg (hr n).1 _))
        ((hasSum_geometric_of_lt_one (hr n).1 (hr n).2).summable.mul_right L)
      rw [← ENNReal.toReal_ofReal (tsum_nonneg h0)]
      apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hB).2
      rw [ENNReal.ofReal_tsum_of_nonneg h0 hSum]
      exact ENNReal.tsum_le_tsum (fun m => ENNReal.ofReal_le_ofReal (hp m))
    obtain ⟨n,hn⟩ := (tendsto_atTop.1 hG (B.toReal+1)).exists
    linarith [hLe n]
  have growingUndiscountedRewardsForceLargeDiscountedRewardsV1
      (e : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
      (he : ∀ j m, 0 ≤ e j m ∧ e j m ≤ L)
      (hGrow : Tendsto (fun j => ∑' m, ENNReal.ofReal (e j m)) atTop (𝓝 ⊤))
      (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
      (hrt : Tendsto r atTop (𝓝 1)) :
      ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, C < ∑' m, r n ^ m * e j m := by
    intro C
    have hCL : ENNReal.ofReal C < ⊤ := ENNReal.ofReal_lt_top
    obtain ⟨j,hj⟩ := (hGrow.eventually (eventually_gt_nhds hCL)).exists
    have hfinite := ENNReal.tendsto_nat_tsum (f := fun m => ENNReal.ofReal (e j m))
    obtain ⟨N,hN⟩ := (hfinite.eventually (eventually_gt_nhds hj)).exists
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (he j m).1)] at hN
    have hNreal : C < ∑ m ∈ Finset.range N, e j m := lt_of_not_ge fun h =>
      (not_le_of_gt hN) (ENNReal.ofReal_le_ofReal h)
    have hC : Continuous (fun q : ℝ => ∑ m ∈ Finset.range N, q^m * e j m) := by fun_prop
    have hlim : Tendsto (fun n => ∑ m ∈ Finset.range N, r n ^ m * e j m) atTop
        (𝓝 (∑ m ∈ Finset.range N, e j m)) := by
      simpa only [Function.comp_def,one_pow,one_mul] using hC.continuousAt.tendsto.comp hrt
    refine ⟨j,?_⟩
    filter_upwards [hlim.eventually (eventually_gt_nhds hNreal)] with n h
    have hnon (m : ℕ) : 0 ≤ r n ^ m * e j m := mul_nonneg (pow_nonneg (hr n).1 _) (he _ _).1
    have hs : Summable (fun m => r n ^ m * e j m) := by
      apply Summable.of_nonneg_of_le hnon
        (fun m => mul_le_mul_of_nonneg_left (he j m).2 (pow_nonneg (hr n).1 _))
      exact (hasSum_geometric_of_lt_one (hr n).1 (hr n).2).summable.mul_right L
    exact h.trans_le (hs.sum_le_tsum _ (fun m _ => hnon m))

  let e (j m : ℕ) := ∫ w in T j m, F m w ∂P
  have hE (j m : ℕ) : 0 ≤ e j m ∧ e j m ≤ L := by
    have hJ : Integrable (F m) (P.restrict (T j m)) := by
      apply (integrable_const (μ := P.restrict (T j m)) L).mono' (hFm m).aestronglyMeasurable
      exact Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hF m w).1]; exact (hF m w).2
    have hMass : (P.restrict (T j m)).real univ ≤ 1 := by
      rw [Measure.real,Measure.restrict_apply_univ,← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    exact ⟨integral_nonneg fun w => (hF m w).1,
      (integral_mono hJ (integrable_const _) (fun w => (hF m w).2)).trans
        (by rw [integral_const,smul_eq_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hMass hL)⟩
  have hInt (m : ℕ) : Integrable (F m) P := by
    apply (integrable_const (μ := P) L).mono' (hFm m).aestronglyMeasurable
    exact Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hF m w).1]; exact (hF m w).2
  have heB (m : ℕ) : 0 ≤ (∫ w, F m w ∂P) ∧ (∫ w, F m w ∂P) ≤ L :=
    ⟨integral_nonneg fun w => (hF m w).1,
      (integral_mono (hInt m) (integrable_const _) (fun w => (hF m w).2)).trans_eq (by simp)⟩
  have heP (m : ℕ) : (∫⁻ w, ENNReal.ofReal (F m w) ∂P) = ENNReal.ofReal (∫ w, F m w ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt m) (Eventually.of_forall fun w => (hF m w).1)).symm
  have hTotal : (∑' m, ∫⁻ w, ENNReal.ofReal (F m w) ∂P) = ⊤ := by
    simp only [heP]
    exact divergingDiscountedSumsForceInfinitePositiveTotalV1 _ L heB r hr hDiv
  have hEscape := escapingKillingRetainsInfinitePositiveRewardV1 P X hX
    (fun m w => ENNReal.ofReal (F m w)) (fun m => ENNReal.measurable_ofReal.comp (hFm m)) a hTotal
  have hGrow : Tendsto (fun j => ∑' m, ENNReal.ofReal (e j m)) atTop (𝓝 ⊤) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hEscape tendsto_const_nhds
    · exact Eventually.of_forall fun j => ENNReal.tsum_le_tsum fun m => by
        rw [show e j m = ∫ w in T j m, F m w ∂P from rfl,
          ofReal_integral_eq_lintegral_ofReal (hInt m).integrableOn
            (Eventually.of_forall fun w => (hF m w).1)]
        exact lintegral_mono_set (hCut j m)
    · exact Eventually.of_forall fun _ => le_top
  exact growingUndiscountedRewardsForceLargeDiscountedRewardsV1 e L hL hE hGrow r hr hrt

