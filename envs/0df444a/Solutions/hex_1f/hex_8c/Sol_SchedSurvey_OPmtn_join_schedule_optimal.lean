-- Prove2me | solution 1 for SchedSurvey.OPmtn.join_schedule_optimal
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:16.012497+00:00
-- url     : https://prove2.me/submissions/0542bd29-dd10-40e3-9736-cd91f0ec83d0

import Mathlib
import Definitions.hex_db.hex_34.Def_SchedSurvey_OPmtn_Model
namespace SchedSurvey.OPmtn

lemma reduce_eq {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    reduce P S δ i j = P i j - (if (i, j) ∈ S then min (P i j) δ else 0) := by
  classical
  unfold reduce
  split_ifs with h
  · rcases le_total (P i j) δ with hh | hh
    · rw [min_eq_left hh, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hh, max_eq_right (by linarith)]
  · ring

lemma row_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) :
    rowSum (reduce P S δ) i = rowSum P i - ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold rowSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma col_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) :
    colSum (reduce P S δ) j = colSum P j - ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold colSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma row_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 1) :
    ∃ x ∈ S, x.1 = i ∧ ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P i x.2) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.1 = i) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.2]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro j _ hj
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hj (by rw [← this])
  · simp

lemma row_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 0) :
    ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

lemma col_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 1) :
    ∃ x ∈ S, x.2 = j ∧ ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P x.1 j) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.2 = j) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.1]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro i _ hi
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hi (by rw [← this])
  · simp

lemma col_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 0) :
    ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

/-- each row sum of `P'` is `≤ C - δ`, with equality on tight rows -/
lemma row_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (i : Fin m) :
    rowSum (reduce P S δ) i ≤ C - δ ∧ (rowSum P i = C → rowSum (reduce P S δ) i = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [row_reduce]
  have hle := (hS.2.1 i).1
  have hrow := hC.1 i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [row_ind_zero P S δ i h0]
    have hno : ∀ x ∈ S, x.1 ≠ i := by
      intro x hx hxi
      have : x ∈ S.filter (fun x => x.1 = i) := by simp [hx, hxi]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h3 i hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.1 i).2 ht; omega
  · obtain ⟨x, hxS, hxi, hsum⟩ := row_ind_one P S δ i h1'
    rw [hsum]
    subst hxi
    by_cases ht : rowSum P x.1 = C
    · have := h1 x hxS (Or.inl ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).1 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

lemma col_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (j : Fin n) :
    colSum (reduce P S δ) j ≤ C - δ ∧ (colSum P j = C → colSum (reduce P S δ) j = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [col_reduce]
  have hle := (hS.2.2 j).1
  have hcol := hC.2.1 j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [col_ind_zero P S δ j h0]
    have hno : ∀ x ∈ S, x.2 ≠ j := by
      intro x hx hxj
      have : x ∈ S.filter (fun x => x.2 = j) := by simp [hx, hxj]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h4 j hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.2 j).2 ht; omega
  · obtain ⟨x, hxS, hxj, hsum⟩ := col_ind_one P S δ j h1'
    rw [hsum]
    subst hxj
    by_cases ht : colSum P x.2 = C
    · have := h1 x hxS (Or.inr ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).2 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

theorem delta_step_aux {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (C : ℝ) (hC : IsMaxLoad P C) (S : Finset (Fin m × Fin n))
    (hS : IsDecrementingSet P C S) (δ : ℝ) (hδ : 0 < δ) (hadm : Admissible P C S δ) :
    IsMaxLoad (reduce P S δ) (C - δ) ∧ ∀ i j, 0 ≤ reduce P S δ i j := by
  classical
  refine ⟨⟨fun i => (row_step P C hC S hS δ hadm i).1, fun j => (col_step P C hC S hS δ hadm j).1, ?_⟩, ?_⟩
  · rcases hC.2.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, (row_step P C hC S hS δ hadm i).2 hi⟩
    · exact Or.inr ⟨j, (col_step P C hC S hS δ hadm j).2 hj⟩
  · intro i j
    unfold reduce
    split_ifs
    · exact le_max_left _ _
    · exact hP i j


lemma filter_map_sum {α : Type*} (l : List α) (q : α → Bool) (g : α → ℝ) :
    ((l.filter q).map g).sum = (l.map fun x => if q x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases h : q a
    · simp [h, ih]
    · simp [h, ih]

lemma stage_sum {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ t₀ : ℝ)
    (i : Fin m) (j : Fin n) :
    (((partialSchedule P S δ t₀).filter (fun q => decide (q.mach = i ∧ q.job = j))).map
      (fun q => q.stop - q.start)).sum = if (i, j) ∈ S then min (P i j) δ else 0 := by
  classical
  unfold partialSchedule
  rw [filter_map_sum, List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply]
  by_cases h : (i, j) ∈ S
  · rw [if_pos h, Finset.sum_eq_single (i, j)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hh
      apply hb
      simp only [decide_eq_true_eq] at hh
      exact Prod.ext hh.1 hh.2
    · intro hh; exact absurd h hh
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hh
    simp only [decide_eq_true_eq] at hh
    apply h
    have : b = (i, j) := Prod.ext hh.1 hh.2
    rw [← this]; exact hb

lemma join_succ {m n : ℕ} (Ps : ℕ → Fin m → Fin n → ℝ)
    (Ss : ℕ → Finset (Fin m × Fin n)) (δs : ℕ → ℝ) (k : ℕ) :
    joinSchedule Ps Ss δs (k + 1) = joinSchedule Ps Ss δs k ++
      partialSchedule (Ps k) (Ss k) (δs k) (∑ s ∈ Finset.range k, δs s) := by
  unfold joinSchedule
  rw [List.range_succ, List.flatMap_append]
  simp

end SchedSurvey.OPmtn

open SchedSurvey.OPmtn

theorem solution {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (C : ℝ) (hC : IsMaxLoad P C) (k : ℕ) (Ps : ℕ → Fin m → Fin n → ℝ)
    (Ss : ℕ → Finset (Fin m × Fin n)) (δs : ℕ → ℝ) (h0 : Ps 0 = P)
    (hstep : ∀ t < k,
      IsDecrementingSet (Ps t) (C - ∑ s ∈ Finset.range t, δs s) (Ss t) ∧ 0 < δs t ∧
      Admissible (Ps t) (C - ∑ s ∈ Finset.range t, δs s) (Ss t) (δs t) ∧
      Ps (t + 1) = reduce (Ps t) (Ss t) (δs t))
    (hk : Ps k = 0) :
    IsFeasible P (joinSchedule Ps Ss δs k) ∧
      CompletesBy (joinSchedule Ps Ss δs k) C := by
  classical
  set τ : ℕ → ℝ := fun t => ∑ s ∈ Finset.range t, δs s with hτ
  have key : ∀ k', k' ≤ k →
      (IsMaxLoad (Ps k') (C - τ k') ∧ ∀ i j, 0 ≤ Ps k' i j) ∧
      (∀ q ∈ joinSchedule Ps Ss δs k', 0 ≤ q.start ∧ q.start ≤ q.stop ∧ q.stop ≤ τ k') ∧
      (joinSchedule Ps Ss δs k').Pairwise (fun q q' => (q.mach = q'.mach ∨ q.job = q'.job) →
        q.stop ≤ q'.start ∨ q'.stop ≤ q.start) ∧
      (∀ i j, (((joinSchedule Ps Ss δs k').filter (fun q => decide (q.mach = i ∧ q.job = j))).map
        (fun q => q.stop - q.start)).sum = P i j - Ps k' i j) := by
    intro k' hk'
    induction k' with
    | zero =>
      have hj : joinSchedule Ps Ss δs 0 = [] := by simp [joinSchedule]
      rw [hj, h0]
      refine ⟨⟨by simpa [hτ] using hC, hP⟩, by simp, by simp, by simp⟩
    | succ t ih =>
      have ht : t < k := by omega
      obtain ⟨⟨hML, hnn⟩, hA, hB, hCs⟩ := ih (by omega)
      obtain ⟨hdec, hδ, hadm, hnext⟩ := hstep t ht
      have hτs : τ (t + 1) = τ t + δs t := by simp [hτ, Finset.sum_range_succ]
      have hτt : τ t = ∑ s ∈ Finset.range t, δs s := rfl
      -- facts about the new stage
      have hnew : ∀ q ∈ partialSchedule (Ps t) (Ss t) (δs t) (τ t),
          (q.mach, q.job) ∈ Ss t ∧ q.start = τ t ∧ τ t < q.stop ∧ q.stop ≤ τ t + δs t := by
        intro q hq
        unfold partialSchedule at hq
        rw [List.mem_map] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        rw [Finset.mem_toList] at hx
        have hpos := hdec.1 x hx
        refine ⟨hx, rfl, ?_, ?_⟩
        · show τ t < τ t + min (Ps t x.1 x.2) (δs t)
          linarith [lt_min hpos hδ]
        · show τ t + min (Ps t x.1 x.2) (δs t) ≤ τ t + δs t
          linarith [min_le_right (Ps t x.1 x.2) (δs t)]
      rw [join_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnext, hτs]
        have := delta_step_aux (Ps t) hnn (C - τ t) hML (Ss t) hdec (δs t) hδ hadm
        rw [show C - (τ t + δs t) = C - τ t - δs t by ring]
        exact this
      · intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq | hq
        · obtain ⟨a, b, c⟩ := hA q hq
          refine ⟨a, b, ?_⟩
          rw [hτs]; linarith
        · obtain ⟨_, hs, hlt, hle⟩ := hnew q hq
          have h0' : 0 ≤ τ t := Finset.sum_nonneg (fun s hs => le_of_lt (hstep s (by
            simp at hs; omega)).2.1)
          refine ⟨by rw [hs]; exact h0', by rw [hs]; exact le_of_lt hlt, by rw [hτs]; exact hle⟩
      · rw [List.pairwise_append]
        refine ⟨hB, ?_, ?_⟩
        · unfold partialSchedule
          rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ (Ss t).nodup_toList
          intro x y hx hy hxy hmj
          exfalso
          rw [Finset.mem_toList] at hx hy
          rcases hmj with h | h
          · have hc := (hdec.2.1 x.1).1
            exact hxy (Finset.card_le_one.mp hc x (by simp [hx]) y
              (by simp only [Finset.mem_filter]; exact ⟨hy, h.symm⟩))
          · have hc := (hdec.2.2 x.2).1
            exact hxy (Finset.card_le_one.mp hc x (by simp [hx]) y
              (by simp only [Finset.mem_filter]; exact ⟨hy, h.symm⟩))
        · intro a ha b hb _
          left
          have := (hA a ha).2.2
          rw [(hnew b hb).2.1]
          exact this
      · intro i j
        rw [List.filter_append, List.map_append, List.sum_append, hCs i j, stage_sum,
          hnext, reduce_eq]
        ring
  obtain ⟨⟨hML, -⟩, hA, hB, hCs⟩ := key k le_rfl
  have hτk : τ k = C := by
    rcases hML.2.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [hk] at hi; simp [rowSum] at hi; linarith
    · rw [hk] at hj; simp [colSum] at hj; linarith
  refine ⟨⟨fun q hq => ⟨(hA q hq).1, (hA q hq).2.1⟩, hB, fun i j => by rw [hCs i j, hk]; simp⟩, ?_⟩
  intro q hq
  rw [← hτk]; exact (hA q hq).2.2

