-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.coin_stopping_indep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:41.397857+00:00
-- url     : https://prove2.me/submissions/361c1787-1de6-48a0-a51b-c66d5b5c5f5d

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

namespace F2Core


instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp [fairBit, Measure.smul_apply, Measure.add_apply, ENNReal.inv_two_add_inv_two]

lemma fairBit_singleton (b : Bool) : fairBit {b} = 1 / 2 := by
  cases b <;> simp [fairBit, Measure.smul_apply, Measure.add_apply]

lemma measurable_shift (n : ℕ) : Measurable (fun ω : ℕ → Bool => fun j => ω (n + j)) := by
  fun_prop

/-- the core computation. -/
lemma cyl_shift (n : ℕ) (u : Fin n → Bool) (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    coinMeasure {ω | (∀ j : Fin n, ω j = u j) ∧ (fun j => ω (n + j)) ∈ A} =
      (1 / 2 : ℝ≥0∞) ^ n * coinMeasure A := by
  classical
  have hC : MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
    have : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = ⋂ j : Fin n, {ω | ω j = u j} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  set C := {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j}
  set ν : Measure (ℕ → Bool) := (coinMeasure.restrict C).map (fun ω j => ω (n + j))
  have hν : ∀ B, MeasurableSet B →
      ν B = coinMeasure {ω | (∀ j : Fin n, ω j = u j) ∧ (fun j => ω (n + j)) ∈ B} := by
    intro B hB
    rw [Measure.map_apply (measurable_shift n) hB, Measure.restrict_apply (measurable_shift n hB)]
    congr 1
    ext ω; simp [C, and_comm]
  have key : (2 ^ n : ℝ≥0∞) • ν = coinMeasure := by
    unfold coinMeasure
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.smul_apply, hν _ (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
    set S : Finset ℕ := Finset.range n ∪ s.map (addLeftEmbedding n)
    set T : ℕ → Set Bool := fun j => if h : j < n then {u ⟨j, h⟩} else t (j - n)
    have hset : {ω : ℕ → Bool | (∀ j : Fin n, ω j = u j) ∧
        (fun j => ω (n + j)) ∈ (s : Set ℕ).pi t} = (S : Set ℕ).pi T := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_union, Finset.coe_range,
        Finset.coe_map, Set.mem_union, Set.mem_Iio, Set.mem_image, Finset.mem_coe, S, T]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases hj with hj | ⟨i, hi, rfl⟩
        · rw [dif_pos hj]; exact h1 ⟨j, hj⟩
        · have : ¬ (addLeftEmbedding n i < n) := by simp [addLeftEmbedding]
          rw [dif_neg this]
          show ω (n + i) ∈ t (n + i - n)
          rw [Nat.add_sub_cancel_left]; exact h2 i hi
      · intro h
        refine ⟨fun j => ?_, fun i hi => ?_⟩
        · have := h j (Or.inl j.2)
          rw [dif_pos j.2] at this
          simpa using this
        · have := h (n + i) (Or.inr ⟨i, hi, by simp [addLeftEmbedding]⟩)
          rw [dif_neg (by omega), Nat.add_sub_cancel_left] at this
          exact this
    rw [hset, smul_eq_mul]
    unfold coinMeasure
    rw [Measure.infinitePi_pi]
    · have hdisj : Disjoint (Finset.range n) (s.map (addLeftEmbedding n)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp [addLeftEmbedding] at ha hb
        omega
      rw [Finset.prod_union hdisj, Finset.prod_map]
      have h1 : ∏ x ∈ Finset.range n, fairBit (T x) = (1 / 2 : ℝ≥0∞) ^ n := by
        rw [← Finset.card_range n, ← Finset.prod_const]
        refine Finset.prod_congr (by simp) fun j hj => ?_
        have hj' : j < n := Finset.mem_range.1 hj
        simp only [T, dif_pos hj', fairBit_singleton]
      have h2 : ∏ x ∈ s, fairBit (T (addLeftEmbedding n x)) = ∏ x ∈ s, fairBit (t x) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [T, addLeftEmbedding_apply, dif_neg (show ¬ (n + i < n) by omega)]
        rw [show n + i - n = i by omega]
      rw [h1, h2, ← mul_assoc, ← mul_pow, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    · intro j _
      by_cases h : j < n
      · simp only [T, dif_pos h]; exact measurableSet_singleton _
      · simp only [T, dif_neg h]; exact ht _
  have := congrArg (fun m : Measure (ℕ → Bool) => m A) key
  simp only [Measure.smul_apply, smul_eq_mul] at this
  rw [← hν A hA, ← this, ← mul_assoc, ← mul_pow]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]


lemma cyl_measure (n : ℕ) (u : Fin n → Bool) :
    coinMeasure {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have := cyl_shift n u Set.univ MeasurableSet.univ
  have hu : coinMeasure Set.univ = 1 := by unfold coinMeasure; exact measure_univ
  simp only [Set.mem_univ, and_true, hu, mul_one] at this
  exact this

lemma cyl_measurable (n : ℕ) (u : Fin n → Bool) :
    MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} := by
  have : {ω : ℕ → Bool | ∀ j : Fin n, ω j = u j} = ⋂ j : Fin n, {ω | ω j = u j} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

end F2Core

theorem solution (τ : (ℕ → Bool) → Option ℕ)
    (hτ : ∀ ω n, τ ω = some n → ∀ ω' : ℕ → Bool, (∀ j, j < n → ω' j = ω j) → τ ω' = some n)
    (E : Set (ℕ → Bool))
    (hE : ∀ ω ∈ E, ∃ n, τ ω = some n ∧
      ∀ ω' : ℕ → Bool, (∀ j, j < n → ω' j = ω j) → ω' ∈ E)
    (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    MeasurableSet E ∧
      coinMeasure {ω | ω ∈ E ∧ ∃ n, τ ω = some n ∧ (fun j => ω (n + j)) ∈ A} =
        coinMeasure E * coinMeasure A := by
  classical
  let I := {i : Σ n, (Fin n → Bool) // ∃ ω ∈ E, τ ω = some i.1 ∧ ∀ j : Fin i.1, ω j = i.2 j}
  let cyl : (Σ n, (Fin n → Bool)) → Set (ℕ → Bool) := fun i => {ω | ∀ j : Fin i.1, ω j = i.2 j}
  have hcylτ : ∀ i : I, ∀ ω ∈ cyl i.1, τ ω = some i.1.1 := by
    rintro ⟨i, ω0, h0E, h0τ, h0u⟩ ω hω
    exact hτ ω0 _ h0τ ω (fun j hj => (hω ⟨j, hj⟩).trans (h0u ⟨j, hj⟩).symm)
  have hcylE : ∀ i : I, cyl i.1 ⊆ E := by
    rintro ⟨i, ω0, h0E, h0τ, h0u⟩ ω hω
    obtain ⟨n, hn, hn'⟩ := hE ω0 h0E
    rw [h0τ] at hn
    cases hn
    exact hn' ω (fun j hj => (hω ⟨j, hj⟩).trans (h0u ⟨j, hj⟩).symm)
  have hEU : E = ⋃ i : I, cyl i.1 := by
    ext ω; constructor
    · intro hω
      obtain ⟨n, hn, -⟩ := hE ω hω
      exact Set.mem_iUnion.2 ⟨⟨⟨n, fun j => ω j⟩, ω, hω, hn, fun j => rfl⟩, fun j => rfl⟩
    · intro hω
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
      exact hcylE i hi
  have hdisj : Pairwise (Function.onFun Disjoint fun i : I => cyl i.1) := by
    intro i k hik
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hik
    have e1 := hcylτ i ω h1
    have e2 := hcylτ k ω h2
    rw [e1] at e2
    have hn : i.1.1 = k.1.1 := Option.some.inj e2
    obtain ⟨⟨n, u⟩, hi⟩ := i
    obtain ⟨⟨m, v⟩, hk⟩ := k
    simp only at hn
    subst hn
    have : u = v := funext fun j => (h1 j).symm.trans (h2 j)
    subst this
    rfl
  have hcylm : ∀ i : Σ n, (Fin n → Bool), MeasurableSet (cyl i) := fun i =>
    F2Core.cyl_measurable i.1 i.2
  have hEm : MeasurableSet E := by
    rw [hEU]; exact MeasurableSet.iUnion fun i => hcylm _
  refine ⟨hEm, ?_⟩
  have hset : {ω | ω ∈ E ∧ ∃ n, τ ω = some n ∧ (fun j => ω (n + j)) ∈ A} =
      ⋃ i : I, {ω | (∀ j : Fin i.1.1, ω j = i.1.2 j) ∧ (fun j => ω (i.1.1 + j)) ∈ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hω, n, hn, hA⟩
      exact ⟨⟨⟨n, fun j => ω j⟩, ω, hω, hn, fun j => rfl⟩, fun j => rfl, hA⟩
    · rintro ⟨i, hc, hA⟩
      exact ⟨hcylE i hc, i.1.1, hcylτ i ω hc, hA⟩
  have hE' : coinMeasure E = ∑' i : I, coinMeasure (cyl i.1) := by
    conv_lhs => rw [hEU]
    exact measure_iUnion hdisj fun i => hcylm _
  rw [hset, hE', measure_iUnion, ← ENNReal.tsum_mul_right]
  · congr 1
    funext i
    rw [F2Core.cyl_shift _ _ A hA, F2Core.cyl_measure]
  · intro i k hik
    exact (hdisj hik).mono (fun ω h => h.1) (fun ω h => h.1)
  · intro i
    exact (hcylm i.1).inter (F2Core.measurable_shift _ hA)
