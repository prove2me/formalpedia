-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_schedule_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:47.623795+00:00
-- url     : https://prove2.me/submissions/dd0f5aa9-7f64-4cef-a612-1d54f0cd6f2d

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

lemma lower_aux (T : WeightedTree V) (I : Input V) :
    ∀ (S : Schedule V) (R : Finset ℕ), (∀ s ∈ S, RootedService T.toRootedTree s.2) →
      remainingAfter I R S = ∅ →
      ∃ P : Finset (Finset ℕ), (∀ B ∈ P, B.Nonempty) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧ P.biUnion id = R ∧
        ∑ B ∈ P, idealCost T I B ≤ ((traceFrom T I R S).map (fun e => e.2.2)).sum := by
  intro S
  induction S with
  | nil =>
    intro R _ hR
    rw [remainingAfter_nil] at hR
    subst hR
    exact ⟨∅, by simp, by simp, by simp, by simp [traceFrom_nil]⟩
  | cons s rest ih =>
    intro R hS hR
    rw [remainingAfter_cons] at hR
    obtain ⟨P, hne, hdis, hU, hsum⟩ :=
      ih (R \ cleared I R s) (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hR
    have hs := hS s List.mem_cons_self
    rw [traceFrom_cons, List.map_cons, List.sum_cons]
    have hsub : ∀ A ∈ P, A ⊆ R \ cleared I R s := by
      intro A hA
      rw [← hU]
      exact Finset.subset_biUnion_of_mem id hA
    by_cases hB : (cleared I R s).Nonempty
    · have hnot : cleared I R s ∉ P := by
        intro hm
        obtain ⟨r, hr⟩ := hB
        have := hsub _ hm hr
        exact (Finset.mem_sdiff.1 this).2 hr
      refine ⟨insert (cleared I R s) P, ?_, ?_, ?_, ?_⟩
      · intro B hBm
        rcases Finset.mem_insert.1 hBm with rfl | h
        · exact hB
        · exact hne B h
      · intro A hA B hB' hAB
        rcases Finset.mem_insert.1 hA with rfl | hA <;>
          rcases Finset.mem_insert.1 hB' with rfl | hB'
        · exact absurd rfl hAB
        · exact Finset.disjoint_of_subset_right (hsub B hB') Finset.disjoint_sdiff
        · exact Finset.disjoint_of_subset_left (hsub A hA) Finset.sdiff_disjoint
        · exact hdis A hA B hB' hAB
      · rw [Finset.biUnion_insert, hU]
        exact Finset.union_sdiff_of_subset (cleared_subset I R s)
      · rw [Finset.sum_insert hnot]
        have := ideal_le_charge T I R s hs hB
        linarith
    · refine ⟨P, hne, hdis, ?_, ?_⟩
      · rw [hU, Finset.not_nonempty_iff_eq_empty.1 hB, Finset.sdiff_empty]
      · have := charge_nonneg T I R s
        linarith

end RC_TR

open RC_TR in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (S : Schedule V)
    (hS : Feasible T I S) :
    ∃ P : Finset (Finset ℕ), IsPartition I P ∧ ∑ B ∈ P, idealCost T I B ≤ rawCost T I S := by
  obtain ⟨P, hne, hdis, hU, hsum⟩ :=
    lower_aux T I S I.requests (fun s hs => (hS.2.1 s hs).2) hS.2.2
  exact ⟨P, ⟨hne, hdis, hU⟩, hsum⟩
