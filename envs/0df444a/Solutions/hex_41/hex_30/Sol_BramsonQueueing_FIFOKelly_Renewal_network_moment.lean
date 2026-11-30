-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Renewal.network_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:10.639004+00:00
-- url     : https://prove2.me/submissions/8b788cd2-71b7-448f-a2da-7aa1dcb4dccf

import Theorems.hex_f7.hex_cb.Thm_BramsonQueueing_FIFOKelly_Renewal_pathwise_bounds
import Theorems.hex_84.hex_a1.Thm_BramsonQueueing_FIFOKelly_Renewal_renewal_moments
import Theorems.hex_6a.hex_24.Thm_BramsonQueueing_FIFOKelly_Renewal_good_primitives_ae

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace BQ4_RMm

open BramsonQueueing.FIFOKelly

lemma mul_le_sq_add (a R : ℝ≥0∞) : a * R ≤ R ^ 2 + a ^ 2 := by
  rcases le_total R a with h | h
  · calc a * R ≤ a * a := mul_le_mul_right h a
      _ = a ^ 2 := (sq a).symm
      _ ≤ R ^ 2 + a ^ 2 := le_add_self
  · calc a * R ≤ R * R := mul_le_mul_left h R
      _ = R ^ 2 := (sq R).symm
      _ ≤ R ^ 2 + a ^ 2 := le_self_add

lemma first_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ≥0∞) (hf : Measurable f) (C t : ℝ) (ht : 0 ≤ t)
    (h2 : ∫⁻ ω, f ω ^ 2 ∂μ ≤ ENNReal.ofReal (C * (t + 1) ^ 2)) :
    ∫⁻ ω, f ω ∂μ ≤ ENNReal.ofReal ((max C 0 + 1) * (t + 1)) := by
  have ht1 : 0 < t + 1 := by linarith
  set a := ENNReal.ofReal (t + 1) with ha
  have ha0 : a ≠ 0 := by rw [ha]; exact (ENNReal.ofReal_pos.mpr ht1).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right ha0 hat, ← lintegral_const_mul' _ _ hat]
  calc ∫⁻ ω, a * f ω ∂μ ≤ ∫⁻ ω, (f ω ^ 2 + a ^ 2) ∂μ := lintegral_mono (fun ω => mul_le_sq_add a (f ω))
    _ = ∫⁻ ω, f ω ^ 2 ∂μ + a ^ 2 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C * (t + 1) ^ 2) + a ^ 2 := by gcongr
    _ ≤ ENNReal.ofReal (max C 0 * (t + 1) ^ 2) + a ^ 2 := by
        gcongr; exact le_max_left _ _
    _ = a * ENNReal.ofReal ((max C 0 + 1) * (t + 1)) := by
        rw [ha, ← ENNReal.ofReal_pow ht1.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul ht1.le]
        congr 1; ring

lemma size_eq {K : ℕ} (s : RawState K) :
    ENNReal.ofReal (stateSize s) = (s.jobs.length : ℝ≥0∞) + ∑ k, ENNReal.ofReal |s.u k| +
      ∑ k, ENNReal.ofReal |s.v k| := by
  unfold stateSize
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)]

end BQ4_RMm

open BramsonQueueing.FIFOKelly BQ4_RMm

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (x : S) (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x) ≤
        ENNReal.ofReal (nsize N x + b * ((t : ℝ) + 1)) := by
  obtain ⟨hP, hm, hind, hid, hlaw0, hlaw1, -, -⟩ := N.primitive_laws
  have := hP
  set μ := N.process.probability with hμ
  set U := N.primitives with hU
  have hindk : ∀ (a : Fin 3) (k : Fin K), iIndepFun (fun n => U.draw a k n) μ := by
    intro a k
    have := hind.precomp (g := fun n : ℕ => (a, k, n)) (fun n m h => by simpa using h)
    simpa using this
  have hA : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ (0 < N.parameters.data.lam k →
      (∀ t : ℝ, Measurable (fun ω => renewalCount (fun i => U.draw 0 k i ω) t)) ∧
      (∀ t : ℝ, Measurable (fun ω => renewalMax (fun i => U.draw 0 k i ω) t)) ∧
      ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => U.draw 0 k i ω) t ∂μ ≤ ENNReal.ofReal (C * (t + 1)) ∧
      ∫⁻ ω, renewalMax (fun i => U.draw 0 k i ω) t ∂μ ≤ ENNReal.ofReal (C * (t + 1))) := by
    intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · obtain ⟨hpos, hint, -⟩ := hlaw0 k hk
      obtain ⟨hmR, hmM, ⟨C1, hC1⟩, ⟨C2, hC2⟩, -⟩ := Renewal.renewal_moments μ
        (fun n => U.draw 0 k n) (fun n => hm 0 k n) (hindk 0 k) (fun n => hid 0 k n) hpos hint
      refine ⟨max (max C1 0 + 1) (max C2 0), by positivity, fun _ => ⟨hmR, hmM, fun t ht => ⟨?_, ?_⟩⟩⟩
      · refine (first_moment μ _ (hmR t) C1 t ht (hC1 t ht)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      · refine (hC2 t ht).trans ?_
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact (le_max_left C2 0).trans (le_max_right _ _)
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  have hS : ∀ k, ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, Measurable (fun ω => renewalMax (fun i => U.draw 1 k i ω) t)) ∧
      ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalMax (fun i => U.draw 1 k i ω) t ∂μ ≤ ENNReal.ofReal (C * (t + 1)) := by
    intro k
    obtain ⟨hpos, hint, -⟩ := hlaw1 k
    obtain ⟨-, hmM, -, ⟨C2, hC2⟩, -⟩ := Renewal.renewal_moments μ
      (fun n => U.draw 1 k n) (fun n => hm 1 k n) (hindk 1 k) (fun n => hid 1 k n) hpos hint
    refine ⟨max C2 0, le_max_right _ _, hmM, fun t ht => (hC2 t ht).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  choose C0 hC0nn hC0 using hA
  choose C1 hC1nn hC1m hC1 using hS
  set H : Fin K → ℝ → Ω → ℝ≥0∞ := fun k t ω =>
    (if 0 < N.parameters.data.lam k then 1 + renewalCount (fun i => U.draw 0 k i ω) t +
      renewalMax (fun i => U.draw 0 k i ω) t else 0) +
    renewalMax (fun i => U.draw 1 k i ω) t with hH
  have hHint : ∀ k (t : ℝ), 0 ≤ t → Measurable (H k t) ∧
      ∫⁻ ω, H k t ω ∂μ ≤ ENNReal.ofReal ((1 + 2 * C0 k + C1 k) * (t + 1)) := by
    intro k t ht
    have ht1 : 0 < t + 1 := by linarith
    by_cases hk : 0 < N.parameters.data.lam k
    · obtain ⟨hmR, hmM, hb⟩ := hC0 k hk
      obtain ⟨hb1, hb2⟩ := hb t ht
      have hmeasH : Measurable (H k t) := by
        simp only [hH, if_pos hk]
        exact ((measurable_const.add (hmR t)).add (hmM t)).add (hC1m k t)
      refine ⟨hmeasH, ?_⟩
      simp only [hH, if_pos hk]
      rw [lintegral_add_right _ (hC1m k t), lintegral_add_right _ (hmM t),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      calc 1 + ∫⁻ ω, renewalCount (fun i => U.draw 0 k i ω) t ∂μ +
            ∫⁻ ω, renewalMax (fun i => U.draw 0 k i ω) t ∂μ +
            ∫⁻ ω, renewalMax (fun i => U.draw 1 k i ω) t ∂μ
          ≤ ENNReal.ofReal (t + 1) + ENNReal.ofReal (C0 k * (t + 1)) +
            ENNReal.ofReal (C0 k * (t + 1)) + ENNReal.ofReal (C1 k * (t + 1)) := by
            gcongr
            · rw [ENNReal.one_le_ofReal]; linarith
            · exact hC1 k t ht
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (hC0nn k) ht1.le),
              ← ENNReal.ofReal_add (by have := mul_nonneg (hC0nn k) ht1.le; linarith)
                (mul_nonneg (hC0nn k) ht1.le),
              ← ENNReal.ofReal_add (by have := mul_nonneg (hC0nn k) ht1.le; linarith)
                (mul_nonneg (hC1nn k) ht1.le)]
            congr 1; ring
    · have hmeasH : Measurable (H k t) := by
        simp only [hH, if_neg hk, zero_add]
        exact hC1m k t
      refine ⟨hmeasH, ?_⟩
      simp only [hH, if_neg hk, zero_add]
      refine (hC1 k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ ht1.le
      linarith [hC0nn k]

  have hpath : ∀ (x : S) (t : ℝ≥0) (ω : Ω), GoodPrimitives N.parameters N.primitives ω →
      ENNReal.ofReal (nsize N (N.process.path x t ω)) ≤
        ENNReal.ofReal (nsize N x) + ∑ k, H k t ω := by
    intro x t ω hg
    obtain ⟨hJ, hu, hv⟩ := Renewal.pathwise_bounds N ω hg x (hQ ω hg x) (t : ℝ) t.2
    set st := stateAt N x ω t with hst
    set s0 := (N.coordinates x).val with hs0
    have hns : nsize N (N.process.path x t ω) = stateSize st := by
      simp only [hst, nsize, stateAt, Real.toNNReal_coe]
    have hUb : ∑ k, ENNReal.ofReal |st.u k| ≤ ∑ k, (ENNReal.ofReal |s0.u k| +
        if 0 < N.parameters.data.lam k then renewalMax (fun i => U.draw 0 k i ω) t else 0) := by
      apply Finset.sum_le_sum; intro k _
      by_cases hk : 0 < N.parameters.data.lam k
      · rw [if_pos hk]
        refine (hu k).trans ?_
        gcongr
        exact (sub_le_self _ t.2).trans (le_abs_self _)
      · have hval := (N.coordinates (N.process.path x (Real.toNNReal (t:ℝ)) ω)).property.2.2.1 k
        rw [if_neg hk] at hval
        have : st.u k = 0 := hval
        rw [this, abs_zero, ENNReal.ofReal_zero]; exact zero_le
    have hVb : ∑ k, ENNReal.ofReal |st.v k| ≤ ∑ k, (ENNReal.ofReal |s0.v k| +
        renewalMax (fun i => U.draw 1 k i ω) t) := by
      apply Finset.sum_le_sum; intro k _
      refine (hv k).trans ?_
      gcongr
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      · exact zero_le
    have hsplit : ∀ k, H k t ω = (if 0 < N.parameters.data.lam k then
        1 + renewalCount (fun i => U.draw 0 k i ω) t else 0) +
        (if 0 < N.parameters.data.lam k then renewalMax (fun i => U.draw 0 k i ω) t else 0) +
        renewalMax (fun i => U.draw 1 k i ω) t := by
      intro k; simp only [hH]; split_ifs <;> simp
    rw [hns, size_eq, show nsize N x = stateSize s0 from rfl, size_eq,
      Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    calc (st.jobs.length : ℝ≥0∞) + ∑ k, ENNReal.ofReal |st.u k| + ∑ k, ENNReal.ofReal |st.v k|
        ≤ ((s0.jobs.length : ℝ≥0∞) + ∑ k, (if 0 < N.parameters.data.lam k then
            1 + renewalCount (fun i => U.draw 0 k i ω) t else 0)) +
          ∑ k, (ENNReal.ofReal |s0.u k| + if 0 < N.parameters.data.lam k then
            renewalMax (fun i => U.draw 0 k i ω) t else 0) +
          ∑ k, (ENNReal.ofReal |s0.v k| + renewalMax (fun i => U.draw 1 k i ω) t) := by
          gcongr
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  refine ⟨∑ k, (1 + 2 * C0 k + C1 k), Finset.sum_nonneg (fun k _ => by
    linarith [hC0nn k, hC1nn k]), fun x t => ?_⟩
  have ht0 : (0:ℝ) ≤ t := t.2
  have hnx : 0 ≤ nsize N x := by unfold nsize stateSize; positivity
  calc ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(N.process.transition t x)
      = ∫⁻ y, ENNReal.ofReal (nsize N y) ∂(Measure.map (N.process.path x t) μ) := by
        rw [N.process.transition_law]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (nsize N (N.process.path x t ω)) ∂μ := lintegral_map_le _ _
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (nsize N x) + ∑ k, H k t ω) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [Renewal.good_primitives_ae N] with ω hg
        exact hpath x t ω hg
    _ = ENNReal.ofReal (nsize N x) + ∑ k, ∫⁻ ω, H k t ω ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ (fun k _ => (hHint k t ht0).1)]
    _ ≤ ENNReal.ofReal (nsize N x) +
          ∑ k, ENNReal.ofReal ((1 + 2 * C0 k + C1 k) * ((t:ℝ) + 1)) := by
        gcongr with k
        exact (hHint k t ht0).2
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by linarith [hC0nn k, hC1nn k])
          (by linarith)), ← ENNReal.ofReal_add hnx (Finset.sum_nonneg (fun k _ => mul_nonneg
          (by linarith [hC0nn k, hC1nn k]) (by linarith))), Finset.sum_mul]
