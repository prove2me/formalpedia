-- Prove2me | solution 1 for MoriSovereignty.sierpinski_nonatomic_intermediate_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:28:22.353975+00:00
-- url     : https://prove2.me/submissions/2e2fd327-35d7-4135-8e2c-c0b39a9ea28e

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

open MeasureTheory MoriSovereignty

namespace MoriSovereignty.Sierp

variable {S : Type*} [MeasurableSpace S]

theorem real_pos_iff (μ : Measure S) [IsFiniteMeasure μ] (B : Set S) :
    0 < μ.real B ↔ 0 < μ B := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, measure_lt_top μ B⟩⟩

/-- small sets of positive measure -/
theorem exists_small (μ : Measure S) [IsFiniteMeasure μ] (hμ : IsNonatomic μ) (A : Set S)
    (hA : MeasurableSet A) (hpos : 0 < μ.real A) (ε : ℝ) (hε : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ.real B ∧ μ.real B ≤ ε := by
  have step : ∀ k : ℕ, ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ.real B ∧ μ.real B ≤ μ.real A / 2 ^ k := by
    intro k
    induction k with
    | zero => exact ⟨A, subset_rfl, hA, hpos, by simp⟩
    | succ k ih =>
      obtain ⟨B, hBA, hB, hBpos, hBle⟩ := ih
      obtain ⟨C, hCB, hC, hCpos, hClt⟩ := hμ B hB ((real_pos_iff μ B).1 hBpos)
      have hCposr : 0 < μ.real C := (real_pos_iff μ C).2 hCpos
      have hCltr : μ.real C < μ.real B := by
        rw [measureReal_def, measureReal_def]
        exact (ENNReal.toReal_lt_toReal (measure_ne_top μ C) (measure_ne_top μ B)).2 hClt
      have hdiff : μ.real (B \ C) = μ.real B - μ.real C := measureReal_diff hCB hC
      have hpow : μ.real A / 2 ^ (k + 1) = (μ.real A / 2 ^ k) / 2 := by
        rw [pow_succ]; ring
      by_cases h : μ.real C ≤ μ.real B / 2
      · exact ⟨C, hCB.trans hBA, hC, hCposr, by rw [hpow]; linarith⟩
      · exact ⟨B \ C, Set.diff_subset.trans hBA, hB.diff hC, by rw [hdiff]; linarith,
          by rw [hdiff, hpow]; linarith⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨B, h1, h2, h3, h4⟩ := step k
  refine ⟨B, h1, h2, h3, h4.trans ?_⟩
  have e : μ.real A / 2 ^ k = μ.real A * (1 / 2) ^ k := by rw [one_div, inv_pow]; ring
  have := mul_lt_mul_of_pos_left hk hpos
  rw [mul_div_cancel₀ _ hpos.ne'] at this
  linarith

/-- **Sierpiński's theorem.** -/
theorem sierpinski (μ : Measure S) [IsFiniteMeasure μ] (hμ : IsNonatomic μ) (A : Set S)
    (hA : MeasurableSet A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ μ.real A) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ.real B = t := by
  classical
  -- candidates for the greedy step
  let cand : Set S → Set (Set S) := fun D =>
    {C | C ⊆ A \ D ∧ MeasurableSet C ∧ μ.real D + μ.real C ≤ t}
  have hnext : ∀ D : Set S, ∃ C : Set S, μ.real D ≤ t →
      C ∈ cand D ∧ ∀ C' ∈ cand D, μ.real C' ≤ 2 * μ.real C := by
    intro D
    by_cases hD : μ.real D ≤ t
    · have hne : (μ.real '' cand D).Nonempty :=
        ⟨_, ∅, ⟨Set.empty_subset _, MeasurableSet.empty, by simpa using hD⟩, rfl⟩
      have hbdd : BddAbove (μ.real '' cand D) :=
        ⟨μ.real Set.univ, by rintro _ ⟨C, -, rfl⟩; exact measureReal_mono (Set.subset_univ C)⟩
      set s := sSup (μ.real '' cand D)
      by_cases hs : s ≤ 0
      · refine ⟨∅, fun _ => ⟨⟨Set.empty_subset _, MeasurableSet.empty, by simpa using hD⟩, ?_⟩⟩
        intro C' hC'
        have := le_csSup hbdd ⟨C', hC', rfl⟩
        simp only [measureReal_empty, mul_zero]
        linarith
      · push Not at hs
        obtain ⟨_, ⟨C, hC, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (half_lt_self hs)
        refine ⟨C, fun _ => ⟨hC, fun C' hC' => ?_⟩⟩
        have := le_csSup hbdd ⟨C', hC', rfl⟩
        linarith
    · exact ⟨∅, fun h => (hD h).elim⟩
  choose next hnext using hnext
  let D : ℕ → Set S := fun k => Nat.rec ∅ (fun _ D => D ∪ next D) k
  have hD0 : D 0 = ∅ := rfl
  have hDs : ∀ k, D (k + 1) = D k ∪ next (D k) := fun k => rfl
  have inv : ∀ k, D k ⊆ A ∧ MeasurableSet (D k) ∧ μ.real (D k) ≤ t := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hD0], by simp [hD0], by simp [hD0, ht0]⟩
    | succ k ih =>
      obtain ⟨hC, -⟩ := hnext (D k) ih.2.2
      obtain ⟨hCA, hCm, hCt⟩ := hC
      have hdisj : Disjoint (D k) (next (D k)) :=
        Set.disjoint_left.2 fun x hx hx' => (hCA hx').2 hx
      rw [hDs]
      refine ⟨Set.union_subset ih.1 (hCA.trans Set.diff_subset), ih.2.1.union hCm, ?_⟩
      rw [measureReal_union hdisj hCm]
      exact hCt
  have hmono : Monotone D := monotone_nat_of_le_succ fun k => by
    rw [hDs]; exact Set.subset_union_left
  have hsum : ∀ k, μ.real (D (k + 1)) = μ.real (D k) + μ.real (next (D k)) := by
    intro k
    obtain ⟨hC, -⟩ := hnext (D k) (inv k).2.2
    have hdisj : Disjoint (D k) (next (D k)) :=
      Set.disjoint_left.2 fun x hx hx' => (hC.1 hx').2 hx
    rw [hDs, measureReal_union hdisj hC.2.1]
  have hpartial : ∀ k, ∑ i ∈ Finset.range k, μ.real (next (D i)) = μ.real (D k) := by
    intro k
    induction k with
    | zero => simp [hD0]
    | succ k ih => rw [Finset.sum_range_succ, ih, hsum]
  have hsumm : Summable (fun i => μ.real (next (D i))) :=
    summable_of_sum_range_le (fun i => measureReal_nonneg) (fun k => by
      rw [hpartial]; exact (inv k).2.2)
  have htend := hsumm.tendsto_atTop_zero
  -- the limit set
  let B := ⋃ k, D k
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun k => (inv k).2.1
  have hBA : B ⊆ A := Set.iUnion_subset fun k => (inv k).1
  have hlim : Filter.Tendsto (fun k => μ.real (D k)) Filter.atTop (nhds (μ.real B)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ B)).comp h
    exact h2
  have hBle : μ.real B ≤ t := le_of_tendsto' hlim fun k => (inv k).2.2
  refine ⟨B, hBA, hBm, le_antisymm hBle ?_⟩
  by_contra hlt
  push Not at hlt
  -- a small piece outside `B`
  have hrest : 0 < μ.real (A \ B) := by
    rw [measureReal_diff hBA hBm]; linarith
  obtain ⟨E, hEA, hEm, hEpos, hEle⟩ := exists_small μ hμ (A \ B) (hA.diff hBm) hrest
    (t - μ.real B) (by linarith)
  have hge : ∀ k, μ.real E ≤ 2 * μ.real (next (D k)) := by
    intro k
    refine (hnext (D k) (inv k).2.2).2 E ⟨fun x hx => ⟨(hEA hx).1, fun hx' => (hEA hx).2
      (Set.mem_iUnion.2 ⟨k, hx'⟩)⟩, hEm, ?_⟩
    have : μ.real (D k) ≤ μ.real B := measureReal_mono (Set.subset_iUnion D k)
    linarith
  have hev := (htend.eventually (gt_mem_nhds (half_pos hEpos)))
  obtain ⟨k, hk⟩ := hev.exists
  have := hge k
  linarith

end MoriSovereignty.Sierp

theorem solution {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (hμ : IsNonatomic μ) (A : Set S) (hA : MeasurableSet A) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ μ.real A) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ.real B = t :=
  MoriSovereignty.Sierp.sierpinski μ hμ A hA t ht0 ht1
