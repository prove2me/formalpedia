-- Prove2me | solution 1 for DynStrings.Supplement.sequentialGeometricRetry_extra_trials_tail
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-09T18:22:46.418485+00:00
-- url     : https://prove2.me/submissions/bea91434-7be7-4f39-b59e-fc914903ddf1

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Enum

open MeasureTheory
open scoped ENNReal

namespace DynStrings.Supplement

/-- The event that each of the specified calls makes at least its
listed number of retries. The list follows the physical call order. -/
def retryThresholdEvent {Ω : Type} (retries : ℕ → Ω → ℕ) (thresholds : List ℕ) : Set Ω :=
  {ω | ∀ item ∈ thresholds.zipIdx, item.1 ≤ retries item.2 ω}

theorem retryThresholdEvent_append_singleton {Ω : Type} (retries : ℕ → Ω → ℕ)
    (thresholds : List ℕ) (last : ℕ) :
    retryThresholdEvent retries (thresholds ++ [last]) =
      retryThresholdEvent retries thresholds ∩ {ω | last ≤ retries thresholds.length ω} := by
  ext ω
  simp [retryThresholdEvent, List.zipIdx_append]
  constructor
  · intro all
    exact ⟨fun a b member => all a b (Or.inl member), all last thresholds.length (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨earlier, current⟩ a b (member | ⟨rfl, rfl⟩)
    · exact earlier a b member
    · exact current

/-- Multiplying conditional geometric tails for successive calls
gives a product bound for each fixed list of retry thresholds. -/
theorem retryThresholdEvent_mass_le {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (retries : ℕ → Ω → ℕ) (calls : ℕ) (p : ℝ≥0∞)
    (conditional : ∀ thresholds : List ℕ, thresholds.length < calls → ∀ k,
      μ (retryThresholdEvent retries thresholds ∩ {ω | k ≤ retries thresholds.length ω}) ≤
        μ (retryThresholdEvent retries thresholds) * p ^ k) :
    ∀ thresholds : List ℕ, thresholds.length ≤ calls →
      μ (retryThresholdEvent retries thresholds) ≤ p ^ thresholds.sum := by
  intro thresholds
  induction thresholds using List.reverseRecOn with
  | nil => simp [retryThresholdEvent]
  | append_singleton thresholds k ih =>
    intro within
    have previous : thresholds.length < calls := by simpa using within
    rw [retryThresholdEvent_append_singleton, List.sum_append, List.sum_singleton, pow_add]
    have earlier := ih previous.le
    apply (conditional thresholds previous k).trans
    gcongr

private def retryThresholdCode : List ℕ → List Bool
  | [] => []
  | k :: later => List.replicate k true ++ false :: retryThresholdCode later

private def decodeRetryThresholdCode : List Bool → List ℕ
  | [] => []
  | false :: later => 0 :: decodeRetryThresholdCode later
  | true :: later =>
    match decodeRetryThresholdCode later with
    | [] => []
    | k :: ks => (k + 1) :: ks

private theorem decodeRetryThresholdCode_replicate (k : ℕ) (later : List Bool) :
    decodeRetryThresholdCode (List.replicate k true ++ false :: later) =
      k :: decodeRetryThresholdCode later := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeRetryThresholdCode, ih]

private theorem retryThresholdCode_leftInverse :
    Function.LeftInverse decodeRetryThresholdCode retryThresholdCode := by
  intro thresholds
  induction thresholds with
  | nil => rfl
  | cons k later ih => rw [retryThresholdCode, decodeRetryThresholdCode_replicate, ih]

private theorem retryThresholdCode_length (thresholds : List ℕ) :
    (retryThresholdCode thresholds).length = thresholds.length + thresholds.sum := by
  induction thresholds with
  | nil => rfl
  | cons k later ih =>
    simp only [retryThresholdCode, List.length_append, List.length_replicate, List.length_cons, List.sum_cons, ih]
    omega

private theorem retryThresholdEvent_covers {Ω : Type} (retries : ℕ → Ω → ℕ) (ω : Ω) (calls total : ℕ)
    (reached : total ≤ ∑ i ∈ Finset.range calls, retries i ω) :
    ∃ thresholds : List ℕ, thresholds.length = calls ∧ thresholds.sum = total ∧
      ω ∈ retryThresholdEvent retries thresholds := by
  induction calls generalizing total with
  | zero =>
    have zero : total = 0 := by simpa using reached
    exact ⟨[], rfl, zero.symm, by simp [retryThresholdEvent]⟩
  | succ calls ih =>
    let k := min total (retries calls ω)
    have bounded : k ≤ retries calls ω := min_le_right _ _
    have enough : total - k ≤ ∑ i ∈ Finset.range calls, retries i ω := by
      rw [Finset.sum_range_succ] at reached
      dsimp only [k]
      omega
    obtain ⟨thresholds, len, sum, earlier⟩ := ih (total - k) enough
    refine ⟨thresholds ++ [k], by simp [len], ?_, ?_⟩
    · rw [List.sum_append, List.sum_singleton, sum]
      exact Nat.sub_add_cancel (min_le_left _ _)
    · rw [retryThresholdEvent_append_singleton]
      exact ⟨earlier, len.symm ▸ bounded⟩

/-- A sequential conditional geometric tail suffices for concentration
of the sum, with no independence hypothesis. The factor `2 ^ calls`
counts possible threshold allocations and `2 * p` is the resulting
geometric rate in the total retry budget. -/
theorem sequentialGeometricRetry_total_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (retries : ℕ → Ω → ℕ) (calls total : ℕ) (p : ℝ≥0∞)
    (conditional : ∀ thresholds : List ℕ, thresholds.length < calls → ∀ k,
      μ (retryThresholdEvent retries thresholds ∩ {ω | k ≤ retries thresholds.length ω}) ≤
        μ (retryThresholdEvent retries thresholds) * p ^ k) :
    μ {ω | total ≤ ∑ i ∈ Finset.range calls, retries i ω} ≤ (2 : ℝ≥0∞) ^ calls * (2 * p) ^ total := by
  classical
  let Patterns := {xs : List ℕ // xs.length = calls ∧ xs.sum = total}
  let encode (pattern : Patterns) : List.Vector Bool (calls + total) :=
    ⟨retryThresholdCode pattern.val, by rw [retryThresholdCode_length, pattern.2.1, pattern.2.2]⟩
  have injective : Function.Injective encode := fun a b same =>
    Subtype.ext (retryThresholdCode_leftInverse.injective (congrArg Subtype.val same))
  let _ : Fintype Patterns := Fintype.ofInjective encode injective
  have count : Fintype.card Patterns ≤ (2 : ℕ) ^ (calls + total) := by
    simpa using Fintype.card_le_of_injective encode injective
  let box (pattern : Patterns) := retryThresholdEvent retries pattern.val
  have covered : {ω | total ≤ ∑ i ∈ Finset.range calls, retries i ω} ⊆ ⋃ pattern : Patterns, box pattern := by
    intro ω reached
    obtain ⟨thresholds, len, sum, fits⟩ := retryThresholdEvent_covers retries ω calls total reached
    exact Set.mem_iUnion.mpr ⟨⟨thresholds, len, sum⟩, fits⟩
  have mass (pattern : Patterns) : μ (box pattern) ≤ p ^ total := by
    rw [← pattern.2.2]
    exact retryThresholdEvent_mass_le μ retries calls p conditional pattern.val pattern.2.1.le
  have countMass : (Fintype.card Patterns : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (calls + total) := by
    exact_mod_cast count
  calc
    μ {ω | total ≤ ∑ i ∈ Finset.range calls, retries i ω} ≤ μ (⋃ pattern : Patterns, box pattern) :=
      measure_mono covered
    _ ≤ ∑' pattern : Patterns, μ (box pattern) := measure_iUnion_le box
    _ ≤ ∑' _ : Patterns, p ^ total := ENNReal.tsum_le_tsum mass
    _ = (Fintype.card Patterns : ℝ≥0∞) * p ^ total := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (calls + total) * p ^ total := by gcongr
    _ = (2 : ℝ≥0∞) ^ calls * (2 * p) ^ total := by rw [pow_add, mul_pow, mul_assoc]

/-- One additional retry per call absorbs the possible allocation
patterns. Two further retries per confidence unit then give the
original geometric rate. -/
theorem sequentialGeometricRetry_extra_trials_tail_proof {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (retries : ℕ → Ω → ℕ) (calls extra : ℕ) (p : ℝ≥0∞)
    (small : 4 * p ≤ 1)
    (conditional : ∀ thresholds : List ℕ, thresholds.length < calls → ∀ k,
      μ (retryThresholdEvent retries thresholds ∩ {ω | k ≤ retries thresholds.length ω}) ≤
        μ (retryThresholdEvent retries thresholds) * p ^ k) :
    μ {ω | calls + 2 * extra ≤ ∑ i ∈ Finset.range calls, retries i ω} ≤ p ^ extra := by
  apply (sequentialGeometricRetry_total_tail μ retries calls (calls + 2 * extra) p conditional).trans
  have step : ((2 : ℝ≥0∞) * p) ^ 2 ≤ p := by
    calc
      _ = (4 * p) * p := by ring
      _ ≤ 1 * p := by gcongr
      _ = _ := one_mul _
  calc
    (2 : ℝ≥0∞) ^ calls * (2 * p) ^ (calls + 2 * extra)
        = (4 * p) ^ calls * (((2 : ℝ≥0∞) * p) ^ 2) ^ extra := by
      rw [pow_add (2 * p) calls, ← mul_assoc, ← mul_pow, pow_mul]
      rw [show (2 : ℝ≥0∞) * (2 * p) = 4 * p by ring]
    _ ≤ 1 ^ calls * p ^ extra := by gcongr
    _ = p ^ extra := by simp

end DynStrings.Supplement

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (retries : ℕ → Ω → ℕ) (calls extra : ℕ) (p : ℝ≥0∞)
    (small : 4 * p ≤ 1)
    (conditional : ∀ thresholds : List ℕ, thresholds.length < calls → ∀ k,
      let E : Set Ω := {ω | ∀ item ∈ thresholds.zipIdx, item.1 ≤ retries item.2 ω}
      μ (E ∩ {ω | k ≤ retries thresholds.length ω}) ≤ μ E * p ^ k) :
    μ {ω | calls + 2 * extra ≤ ∑ i ∈ Finset.range calls, retries i ω} ≤ p ^ extra :=
  DynStrings.Supplement.sequentialGeometricRetry_extra_trials_tail_proof μ retries calls extra p small conditional
