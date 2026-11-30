-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_greedy_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:57.855709+00:00
-- url     : https://prove2.me/submissions/d76e947a-2ba2-46a2-9bae-854444de1dec

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

open MLAMaxDelay.RandomizedTimer

namespace RC_MS

lemma tw (p : ℕ → Bool) : ∀ m s : ℕ,
    ((List.range' s m).takeWhile p).length ≤ m ∧
    (∀ q < ((List.range' s m).takeWhile p).length, p (s+q) = true) ∧
    (((List.range' s m).takeWhile p).length < m →
      p (s + ((List.range' s m).takeWhile p).length) = false) := by
  intro m
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    intro s
    rw [List.range'_succ]
    by_cases hp : p s = true
    · rw [List.takeWhile_cons_of_pos hp]
      obtain ⟨h1, h2, h3⟩ := ih (s+1)
      simp only [List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro q hq
        rcases q with _ | q
        · simpa using hp
        · have := h2 q (by omega)
          rw [show s + (q+1) = s + 1 + q by omega]; exact this
      · intro hl
        have := h3 (by omega)
        rw [show s + (((List.range' (s + 1) m).takeWhile p).length + 1)
          = s + 1 + ((List.range' (s + 1) m).takeWhile p).length by omega]
        exact this
    · rw [List.takeWhile_cons_of_neg hp]
      simp only [List.length_nil, Nat.zero_le, Nat.not_lt_zero, IsEmpty.forall_iff,
        implies_true, Nat.add_zero, true_and]
      intro _; simpa using hp

variable {V : Type} [Fintype V] [DecidableEq V]

lemma conn_succ (T : WeightedTree V) (I : Input V) (θ : ℝ) (i : ℕ) :
    Connected T I θ i (i+1) := by
  intro r hr
  simp only [Finset.mem_Ioo] at hr
  omega

lemma conn_fail (T : WeightedTree V) (I : Input V) (θ : ℝ) (i k : ℕ)
    (hk : Connected T I θ i k) (hn : ¬ Connected T I θ i (k+1)) :
    i < k ∧ intervalH T I θ i k < epochTime I k - epochTime I i := by
  unfold Connected at hn
  push Not at hn
  obtain ⟨r, hr, hlt⟩ := hn
  simp only [Finset.mem_Ioo] at hr
  by_cases hrk : r < k
  · exact absurd (hk r (by simp only [Finset.mem_Ioo]; omega)) (not_le.2 hlt)
  · have : r = k := by omega
    subst this
    exact ⟨hr.1, hlt⟩

/-- The block length chosen by the greedy step. -/
noncomputable def blen (T : WeightedTree V) (I : Input V) (θ : ℝ) (i j : ℕ) : ℕ := by
  classical
  exact ((List.range (j-i)).takeWhile (fun q => decide (Connected T I θ i (i+q+1)))).length

lemma greedyFrom_succ (T : WeightedTree V) (I : Input V) (θ : ℝ) (j fuel i : ℕ) :
    greedyFrom T I θ j (fuel+1) i =
      if i < j then (i, i + blen T I θ i j) :: greedyFrom T I θ j fuel (i + blen T I θ i j)
      else [] := by
  classical
  simp only [greedyFrom, blen]

lemma blen_spec (T : WeightedTree V) (I : Input V) (θ : ℝ) (i j : ℕ) (hij : i < j) :
    1 ≤ blen T I θ i j ∧ blen T I θ i j ≤ j - i ∧
    Connected T I θ i (i + blen T I θ i j) ∧
    (i + blen T I θ i j < j →
      intervalH T I θ i (i + blen T I θ i j) <
        epochTime I (i + blen T I θ i j) - epochTime I i) := by
  classical
  have hb : blen T I θ i j = ((List.range' 0 (j-i)).takeWhile
      (fun q => decide (Connected T I θ i (i+q+1)))).length := by
    unfold blen; rw [List.range_eq_range']
  obtain ⟨h1, h2, h3⟩ := tw (fun q => decide (Connected T I θ i (i+q+1))) (j-i) 0
  rw [← hb] at h1 h2 h3
  simp only [Nat.zero_add, decide_eq_true_eq, decide_eq_false_iff_not] at h2 h3
  have hpos : 1 ≤ blen T I θ i j := by
    by_contra h
    have h0 : blen T I θ i j = 0 := by omega
    have := h3 (by omega)
    rw [h0] at this
    exact this (conn_succ T I θ i)
  have hconn : Connected T I θ i (i + blen T I θ i j) := by
    have := h2 (blen T I θ i j - 1) (by omega)
    rwa [show i + (blen T I θ i j - 1) + 1 = i + blen T I θ i j by omega] at this
  refine ⟨hpos, h1, hconn, fun hlt => ?_⟩
  exact (conn_fail T I θ i _ hconn (h3 (by omega))).2

lemma strict_weak (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    ∀ P : List EpochBlock, StrictCuts T I θ P → WeakCuts T I θ P
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | _ :: c :: rest => fun h => ⟨le_of_lt h.1, strict_weak T I θ (c :: rest) h.2⟩

lemma greedyFrom_spec (T : WeightedTree V) (I : Input V) (θ : ℝ) (j : ℕ) :
    ∀ fuel i, i ≤ j → j - i ≤ fuel →
      PartitionsInterval i j (greedyFrom T I θ j fuel i) ∧
      (∀ b ∈ greedyFrom T I θ j fuel i, Connected T I θ b.1 b.2) ∧
      StrictCuts T I θ (greedyFrom T I θ j fuel i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hij hf
    have : i = j := by omega
    subst this
    simp [greedyFrom, PartitionsInterval, StrictCuts]
  | succ fuel ih =>
    intro i hij hf
    rw [greedyFrom_succ]
    split_ifs with hlt
    · obtain ⟨hb1, hb2, hconn, hcut⟩ := blen_spec T I θ i j hlt
      set k := i + blen T I θ i j with hk
      obtain ⟨hP, hC, hS⟩ := ih k (by omega) (by omega)
      refine ⟨⟨rfl, by omega, by omega, hP⟩, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hconn
        · exact hC b hb
      · revert hP hS
        rcases greedyFrom T I θ j fuel k with _ | ⟨c, rest⟩
        · intro _ _; trivial
        · intro hP hS
          obtain ⟨hc1, hc2, hc3, -⟩ := hP
          refine ⟨?_, hS⟩
          rw [hc1]
          exact hcut (by omega)
    · have : i = j := by omega
      subst this
      simp [PartitionsInterval, StrictCuts]

end RC_MS

open RC_MS in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    WeaklyGreedy T I θ 0 (epochs I).length (greedyPartition T I θ) ∧
    StrictCuts T I θ (greedyPartition T I θ) := by
  obtain ⟨hP, hC, hS⟩ := greedyFrom_spec T I θ (epochs I).length (epochs I).length 0
    (Nat.zero_le _) (by omega)
  exact ⟨⟨hP, hC, strict_weak T I θ _ hS⟩, hS⟩
