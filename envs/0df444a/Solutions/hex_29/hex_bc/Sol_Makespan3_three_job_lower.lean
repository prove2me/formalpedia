-- Prove2me | solution 1 for Makespan3.three_job_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:09:51.119333+00:00
-- url     : https://prove2.me/submissions/1a25de2b-5994-4c1a-8c73-96aa227af782

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Makespan3

namespace Makespan3.ThreeJobProof

theorem pending_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).pending = s.pending.erase e.job := rfl

theorem ready_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n)
    (m : Machine) : (afterDispatch r I s e).ready m =
      if m = e.machine then finish I e else s.ready m := rfl

theorem lock_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).lockEnd =
      e.time + r n I s.count (component s e.time) e.time e.job * I.size e.job := rfl

theorem history_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).history = e :: component s e.time := rfl

theorem exec_cons {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) (hp : s.pending ≠ []) :
    ∃ e es', es = e :: es' ∧ LegalChoice I s e ∧ Execution r I (afterDispatch r I s e) es' := by
  cases h with
  | done hd => exact absurd hd hp
  | step c rest => exact ⟨_, _, rfl, c, rest⟩

theorem component_initial {n : ℕ} (t : ℝ) : component (initial n) t = [] := by
  unfold component
  split_ifs <;> rfl

theorem component_keep {n : ℕ} (s : State n) (t : ℝ) (m : Machine) (hm : t ≤ s.ready m) :
    component s t = s.history := by
  unfold component
  rw [if_neg]
  intro hall
  exact absurd (hall m) (not_lt.2 hm)

theorem twoRate_nil {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (j : Fin n) (hj : 0 < I.size j) : twoRate g A L n I k [] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨h1, -⟩
  simp at h1
  linarith

theorem twoRate_long {n : ℕ} (A L : ℝ) (I : Instance n) (k : ℕ) (h : List (Event n)) (t : ℝ)
    (e : Event n) (he : e ∈ h) (j : Fin n) (hj : 7 * I.size j / 10 < I.size e.job) :
    twoRate .history A L n I k h t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have := h2 e he (Or.inl rfl)
  linarith

/-- Three unit jobs released at time `0`. -/
def inst : Instance 3 := ⟨fun _ => 0, fun _ => 1⟩

end Makespan3.ThreeJobProof

open Makespan3.ThreeJobProof in
theorem solution (A L : ℝ) (h : Admissible A L) :
    ForcedLower (twoRate .history A L) (1 + 2*A) := by
  obtain ⟨hL, hLA, hA1⟩ := h
  have hA0 : 0 < A := lt_of_lt_of_le hL hLA
  have hvalid : Valid inst := ⟨by norm_num, fun _ => ⟨le_refl 0, one_pos⟩⟩
  intro ρ hρ
  refine ⟨3, inst, 1, hvalid, ?_, Makespan3.runs_exist _ 3 inst hvalid, ?_⟩
  · -- offline: one job per machine
    refine ⟨⟨fun _ => 0, fun j => j⟩, ⟨fun _ => le_refl _, ?_⟩, fun _ => ?_⟩
    · intro i j hij hm
      exact absurd hm hij
    · show (0:ℝ) + 1 ≤ 1
      norm_num
  · intro es hes
    have hrel : ∀ j, inst.release j = 0 := fun _ => rfl
    have hsz : ∀ j, inst.size j = 1 := fun _ => rfl
    -- dispatch 1 at time 0, lock `A`
    obtain ⟨e1, es1, rfl, c1, x1⟩ := exec_cons hes (by decide)
    have ht1 : e1.time = 0 := by
      have h1 := c1.earliest 0 (by decide) 0
      have h2 := c1.released
      simp only [initial, hrel, max_self] at h1 h2
      linarith
    set s1 := afterDispatch (twoRate .history A L) inst (initial 3) e1 with hs1
    have hlock1 : s1.lockEnd = A := by
      rw [hs1, lock_after, component_initial, twoRate_nil _ A L inst _ _ _ (by rw [hsz]; norm_num),
        ht1, hsz]
      ring
    have hready1 : ∀ m, s1.ready m = if m = e1.machine then 1 else 0 := by
      intro m
      rw [hs1, ready_after]
      simp only [finish, ht1, hsz, zero_add, initial]
    have hhist1 : s1.history = [e1] := by
      rw [hs1, history_after, component_initial]
    have hpend1 : s1.pending ≠ [] := by
      rw [hs1, pending_after]
      have hall : ∀ j : Fin 3, (List.finRange 3).erase j ≠ [] := by decide
      exact hall _
    -- dispatch 2 at time `A`, lock `A` (the first job is longer than `7/10`)
    obtain ⟨e2, es2, rfl, c2, x2⟩ := exec_cons x1 hpend1
    obtain ⟨j', hj'⟩ : ∃ j, j ∈ s1.pending := List.exists_mem_of_ne_nil _ hpend1
    obtain ⟨m', hm'⟩ : ∃ m' : Machine, m' ≠ e1.machine := by
      have hall : ∀ a : Fin 3, ∃ c : Fin 3, c ≠ a := by decide
      exact hall _
    have ht2 : e2.time = A := by
      have hlo := hlock1 ▸ c2.lockExpired
      have h1 := c2.earliest j' hj' m'
      rw [hrel, hready1, if_neg hm', hlock1, max_eq_right hA0.le, max_eq_right hA0.le] at h1
      linarith
    have hcomp2 : component s1 e2.time = [e1] := by
      rw [component_keep s1 e2.time e1.machine (by rw [hready1, if_pos rfl, ht2]; linarith),
        hhist1]
    set s2 := afterDispatch (twoRate .history A L) inst s1 e2 with hs2
    have hlock2 : s2.lockEnd = 2*A := by
      rw [hs2, lock_after, hcomp2,
        twoRate_long A L inst _ _ _ e1 (by simp) _ (by rw [hsz, hsz]; norm_num), ht2, hsz]
      ring
    have hpend2 : s2.pending ≠ [] := by
      rw [hs2, pending_after, hs1, pending_after]
      have hall : ∀ j k : Fin 3, ((List.finRange 3).erase j).erase k ≠ [] := by decide
      exact hall _ _
    -- dispatch 3 at time `≥ 2A`, finishing at `≥ 1 + 2A`
    obtain ⟨e3, es3, rfl, c3, -⟩ := exec_cons x2 hpend2
    have ht3 : 2*A ≤ e3.time := hlock2 ▸ c3.lockExpired
    refine ⟨e3, by simp, ?_⟩
    unfold finish
    rw [hsz]
    linarith
