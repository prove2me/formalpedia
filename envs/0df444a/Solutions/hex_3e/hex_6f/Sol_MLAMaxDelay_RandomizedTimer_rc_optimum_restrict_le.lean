-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_optimum_restrict_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:22.56506+00:00
-- url     : https://prove2.me/submissions/0b6b1820-a43e-441a-b502-cbefa1de221c

import Definitions.hex_0a.hex_3f.Def_MLAMaxDelay_RandomizedTimer_Model

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false

namespace RC_TR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma traceFrom_nil (T : WeightedTree V) (I : Input V) (R : Finset ℕ) :
    traceFrom T I R [] = [] := by simp [traceFrom]

lemma traceFrom_cons (T : WeightedTree V) (I : Input V) (R : Finset ℕ) (s : Service V)
    (rest : Schedule V) :
    traceFrom T I R (s :: rest) =
      (s, cleared I R s, serviceCharge T I (cleared I R s) s) ::
        traceFrom T I (R \ cleared I R s) rest := by
  simp [traceFrom]

lemma remainingAfter_nil (I : Input V) (R : Finset ℕ) : remainingAfter I R [] = R := by
  simp [remainingAfter]

lemma remainingAfter_cons (I : Input V) (R : Finset ℕ) (s : Service V) (rest : Schedule V) :
    remainingAfter I R (s :: rest) = remainingAfter I (R \ cleared I R s) rest := by
  simp [remainingAfter]

lemma mem_cleared (I : Input V) (R : Finset ℕ) (s : Service V) (r : ℕ) :
    r ∈ cleared I R s ↔ r ∈ R ∧ I.arrival r ≤ s.1 ∧ I.location r ∈ s.2 := by
  classical
  unfold cleared
  simp

lemma cleared_subset (I : Input V) (R : Finset ℕ) (s : Service V) : cleared I R s ⊆ R := by
  intro r hr; exact ((mem_cleared I R s r).1 hr).1

lemma firstArrival_le (I : Input V) {B : Finset ℕ} {r : ℕ} (hr : r ∈ B) :
    firstArrival I B ≤ I.arrival r := by
  unfold firstArrival
  rw [dif_pos ⟨r, hr⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)

lemma exists_firstArrival (I : Input V) {B : Finset ℕ} (hB : B.Nonempty) :
    ∃ r ∈ B, firstArrival I B = I.arrival r := by
  unfold firstArrival
  rw [dif_pos hB]
  obtain ⟨r, hr, he⟩ := Finset.mem_image.1 (Finset.min'_mem (B.image I.arrival) (hB.image _))
  exact ⟨r, hr, he.symm⟩

lemma lastArrival_le (I : Input V) {B : Finset ℕ} {t : ℝ} (hB : B.Nonempty)
    (h : ∀ r ∈ B, I.arrival r ≤ t) : lastArrival I B ≤ t := by
  unfold lastArrival
  rw [dif_pos hB]
  apply Finset.max'_le
  intro y hy
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
  exact h r hr

lemma firstArrival_mono (I : Input V) {B' B : Finset ℕ} (h : B' ⊆ B) (hB' : B'.Nonempty) :
    firstArrival I B ≤ firstArrival I B' := by
  obtain ⟨r, hr, he⟩ := exists_firstArrival I hB'
  rw [he]; exact firstArrival_le I (h hr)

/-- Delay part of a charge is nonnegative for an actually cleared batch. -/
lemma delay_nonneg (I : Input V) (R : Finset ℕ) (s : Service V) :
    0 ≤ (if cleared I R s = ∅ then 0 else s.1 - firstArrival I (cleared I R s)) := by
  split_ifs with h
  · exact le_refl _
  · obtain ⟨r, hr, he⟩ := exists_firstArrival I (Finset.nonempty_iff_ne_empty.2 h)
    rw [he]; linarith [((mem_cleared I R s r).1 hr).2.1]

lemma spatialWeight_nonneg' (T : WeightedTree V) (S : Finset V) : 0 ≤ spatialWeight T S := by
  unfold spatialWeight
  exact Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma spatialWeight_mono' (T : WeightedTree V) {S S' : Finset V} (h : S ⊆ S') :
    spatialWeight T S ≤ spatialWeight T S' := by
  unfold spatialWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ h)
  intro v hv _
  exact T.nonneg v (Finset.ne_of_mem_erase hv)

lemma charge_nonneg (T : WeightedTree V) (I : Input V) (R : Finset ℕ) (s : Service V) :
    0 ≤ serviceCharge T I (cleared I R s) s := by
  unfold serviceCharge
  linarith [spatialWeight_nonneg' T s.2, delay_nonneg I R s]

lemma footprint_subset_of_rooted (T : WeightedTree V) (I : Input V) {S : Finset V}
    (hS : RootedService T.toRootedTree S) {A : Finset ℕ} (hA : ∀ r ∈ A, I.location r ∈ S) :
    footprint T I A ⊆ S := by
  classical
  intro v hv
  unfold footprint at hv
  rcases Finset.mem_union.1 hv with h | h
  · rw [Finset.mem_singleton.1 h]; exact hS.1
  · obtain ⟨r, hr, i, hi⟩ := (Finset.mem_filter.1 h).2
    rw [← hi]
    clear hi
    induction i with
    | zero => exact hA r hr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hS.2 _ ih

lemma ideal_le_charge (T : WeightedTree V) (I : Input V) (R : Finset ℕ) (s : Service V)
    (hs : RootedService T.toRootedTree s.2) (hB : (cleared I R s).Nonempty) :
    idealCost T I (cleared I R s) ≤ serviceCharge T I (cleared I R s) s := by
  unfold idealCost serviceCharge kappa
  rw [if_neg (Finset.nonempty_iff_ne_empty.1 hB)]
  have h1 : spatialWeight T (footprint T I (cleared I R s)) ≤ spatialWeight T s.2 :=
    spatialWeight_mono' T (footprint_subset_of_rooted T I hs
      (fun r hr => ((mem_cleared I R s r).1 hr).2.2))
  have h2 : lastArrival I (cleared I R s) ≤ s.1 :=
    lastArrival_le I hB (fun r hr => ((mem_cleared I R s r).1 hr).2.1)
  linarith

end RC_TR

namespace RC_TR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma cleared_restrict (I : Input V) (A R : Finset ℕ) (s : Service V) :
    cleared (restrictInput I A) R s = cleared I R s := rfl

lemma charge_restrict (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) (s : Service V) :
    serviceCharge T (restrictInput I A) B s = serviceCharge T I B s := rfl

lemma traceFrom_restrict (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    ∀ (S : Schedule V) (R : Finset ℕ),
      traceFrom T (restrictInput I A) R S = traceFrom T I R S := by
  intro S
  induction S with
  | nil => intro R; simp [traceFrom_nil]
  | cons s rest ih =>
    intro R
    rw [traceFrom_cons, traceFrom_cons, cleared_restrict, charge_restrict, ih]

lemma remainingAfter_restrict (I : Input V) (A : Finset ℕ) :
    ∀ (S : Schedule V) (R : Finset ℕ),
      remainingAfter (restrictInput I A) R S = remainingAfter I R S := by
  intro S
  induction S with
  | nil => intro R; simp [remainingAfter_nil]
  | cons s rest ih =>
    intro R
    rw [remainingAfter_cons, remainingAfter_cons, cleared_restrict, ih]

lemma sdiff_cleared_mono (I : Input V) {R' R : Finset ℕ} (h : R' ⊆ R) (s : Service V) :
    R' \ cleared I R' s ⊆ R \ cleared I R s := by
  intro r hr
  rw [Finset.mem_sdiff, mem_cleared] at hr ⊢
  refine ⟨h hr.1, fun h2 => hr.2 ⟨hr.1, h2.2⟩⟩

lemma cleared_mono (I : Input V) {R' R : Finset ℕ} (h : R' ⊆ R) (s : Service V) :
    cleared I R' s ⊆ cleared I R s := by
  intro r hr
  rw [mem_cleared] at hr ⊢
  exact ⟨h hr.1, hr.2⟩

lemma remainingAfter_mono (I : Input V) :
    ∀ (S : Schedule V) {R' R : Finset ℕ}, R' ⊆ R →
      remainingAfter I R' S ⊆ remainingAfter I R S := by
  intro S
  induction S with
  | nil => intro R' R h; simpa [remainingAfter_nil] using h
  | cons s rest ih =>
    intro R' R h
    rw [remainingAfter_cons, remainingAfter_cons]
    exact ih (sdiff_cleared_mono I h s)

lemma charge_mono (T : WeightedTree V) (I : Input V) {R' R : Finset ℕ} (h : R' ⊆ R)
    (s : Service V) :
    serviceCharge T I (cleared I R' s) s ≤ serviceCharge T I (cleared I R s) s := by
  unfold serviceCharge
  have hsub := cleared_mono I h s
  have hd := delay_nonneg I R s
  by_cases h' : cleared I R' s = ∅
  · rw [if_pos h']; linarith
  · have hne' : (cleared I R' s).Nonempty := Finset.nonempty_iff_ne_empty.2 h'
    have hne : cleared I R s ≠ ∅ := Finset.nonempty_iff_ne_empty.1 (hne'.mono hsub)
    rw [if_neg h', if_neg hne]
    linarith [firstArrival_mono I hsub hne']

lemma cost_mono (T : WeightedTree V) (I : Input V) :
    ∀ (S : Schedule V) {R' R : Finset ℕ}, R' ⊆ R →
      ((traceFrom T I R' S).map (fun e => e.2.2)).sum ≤
        ((traceFrom T I R S).map (fun e => e.2.2)).sum := by
  intro S
  induction S with
  | nil => intro R' R _; simp [traceFrom_nil]
  | cons s rest ih =>
    intro R' R h
    rw [traceFrom_cons, traceFrom_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons]
    have := ih (sdiff_cleared_mono I h s)
    linarith [charge_mono T I h s]

lemma cost_restrict_le (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (S : Schedule V) :
    cost T (restrictInput I A) S ≤ cost T I S := by
  classical
  unfold cost
  by_cases hF : Feasible T I S
  · have hF' : Feasible T (restrictInput I A) S := by
      refine ⟨hF.1, hF.2.1, ?_⟩
      rw [remainingAfter_restrict]
      apply Finset.subset_empty.1
      rw [← hF.2.2]
      exact remainingAfter_mono I S (Finset.inter_subset_left)
    rw [if_pos hF, if_pos hF']
    apply ENNReal.ofReal_le_ofReal
    unfold rawCost trace
    rw [traceFrom_restrict]
    exact cost_mono T I S (Finset.inter_subset_left)
  · rw [if_neg hF]; exact le_top

end RC_TR

open RC_TR in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    optimum T (restrictInput I A) ≤ optimum T I := by
  unfold optimum
  exact iInf_mono (fun S => cost_restrict_le T I A S)
