-- Prove2me | solution 1 for Makespan3.eight_job_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:55:59.013335+00:00
-- url     : https://prove2.me/submissions/9f9dae4a-dbfd-405f-8ccc-a48ce7b04b15

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Makespan3

namespace Makespan3.EightJobProof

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

/-- With a single earlier dispatch, the timing test fails. -/
theorem twoRate_one {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (e : Event n) (j : Fin n) (hj : 0 < I.size j) : twoRate g A L n I k [e] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨-, -, e', he', -, h3, -⟩
  simp only [List.mem_singleton] at he'
  subst he'
  simp [componentStart] at h3
  linarith

/-- With two earlier dispatches `[e2, e1]`, the timing test fails when `e2` is longer than
`3x/5` (the witness can only be `e1`, which started at the component start). -/
theorem twoRate_two {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (e2 e1 : Event n) (j : Fin n) (hj : 0 < I.size j) (h2 : 3 * I.size j / 5 < I.size e2.job) :
    twoRate g A L n I k [e2, e1] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨-, -, e', he', hs, h3, -⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl
  · linarith
  · simp [componentStart] at h3
    linarith

theorem twoRate_long {n : ℕ} (A L : ℝ) (I : Instance n) (k : ℕ) (h : List (Event n)) (t : ℝ)
    (e : Event n) (he : e ∈ h) (j : Fin n) (hj : 7 * I.size j / 10 < I.size e.job) :
    twoRate .history A L n I k h t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have := h2 e he (Or.inl rfl)
  linarith

theorem twoRate_short {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ)
    (h : List (Event n)) (t : ℝ) (j : Fin n) (hg : ShortGuard g I L h t j) :
    twoRate g A L n I k h t j = L := by
  unfold twoRate
  rw [if_pos hg]

theorem fin3_succ_ne : ∀ a : Fin 3, a ≠ a + 1 := by decide +kernel

theorem fin3_third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide +kernel

theorem fin3_cover : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d = a ∨ d = b ∨ d = c := by
  decide

/-- Sizes `z` at `0`; `p1, p2, p3` at `ε`; `B, M, h, h` at `z + ε`. -/
noncomputable def inst (z p1 p2 p3 B M h ε : ℝ) : Instance 8 where
  release := ![0, ε, ε, ε, z + ε, z + ε, z + ε, z + ε]
  size := ![z, p1, p2, p3, B, M, h, h]

set_option maxHeartbeats 4000000 in
theorem trace (A L z p1 p2 p3 B M h ε : ℝ) (hA0 : 0 < A) (hA1 : A < 1) (hL0 : 0 < L)
    (hLA : L ≤ A) (hε0 : 0 < ε) (hεAz : ε ≤ A*z) (hεp3 : ε ≤ p3) (hz : 0 < z)
    (hp3 : 0 < p3) (hp32 : p3 < p2) (hp21 : p2 < p1) (hAzb : A*(z+p1) < z)
    (hu1 : A*z + p1 = A*(z+p1) + p2) (hu2 : z + p3 = A*z + p1) (hlock3 : A*(z+p1) + A*p2 = z)
    (hc3 : 3*p2/5 < p1) (hc4 : 7*p3/10 < p1) (hBM : M < B) (hMh : h < M) (hh : 0 < h)
    (g1 : 3*B/4 ≤ p3 + (p2 + (p1 + z))) (g2z : z ≤ 7*B/10) (g2p1 : p1 ≤ 7*B/10)
    (g3 : p3 ≤ 3*B/5) (g3t : B/10 ≤ z) (hBM7 : 7*M/10 < B) (hLBM : L*B + M ≤ B)
    (hAMh : A*M + h = M) :
    ∀ es, Runs (twoRate .history A L) (inst z p1 p2 p3 B M h ε) es →
      ∃ e ∈ es, A*z + p1 + L*B + M + h ≤ finish (inst z p1 p2 p3 B M h ε) e := by
  intro es hes
  set I := inst z p1 p2 p3 B M h ε with hI
  have r0 : I.release 0 = 0 := rfl
  have r1 : I.release 1 = ε := rfl
  have r2 : I.release 2 = ε := rfl
  have r3 : I.release 3 = ε := rfl
  have r4 : I.release 4 = z + ε := rfl
  have r5 : I.release 5 = z + ε := rfl
  have r6 : I.release 6 = z + ε := rfl
  have r7 : I.release 7 = z + ε := rfl
  have z0 : I.size 0 = z := rfl
  have z1 : I.size 1 = p1 := rfl
  have z2 : I.size 2 = p2 := rfl
  have z3 : I.size 3 = p3 := rfl
  have z4 : I.size 4 = B := rfl
  have z5 : I.size 5 = M := rfl
  have z6 : I.size 6 = h := rfl
  have z7 : I.size 7 = h := rfl
  have hall8 : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    decide +kernel
  have hrel_nn : ∀ j : Fin 8, 0 ≤ I.release j := by
    intro j
    rcases hall8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0]
    · rw [r1]; linarith
    · rw [r2]; linarith
    · rw [r3]; linarith
    · rw [r4]; linarith
    · rw [r5]; linarith
    · rw [r6]; linarith
    · rw [r7]; linarith
  have hp1 : 0 < p1 := by linarith
  have hp2 : 0 < p2 := by linarith
  have hB : 0 < B := by linarith
  have hAp1 : A*p1 < p1 := mul_lt_of_lt_one_left hp1 hA1
  have hAz : A*z < z := mul_lt_of_lt_one_left hz hA1
  have hAM : A*M < M := mul_lt_of_lt_one_left (by linarith) hA1
  have hLB : L*B < B := mul_lt_of_lt_one_left hB (by linarith)
  have hAp3 : A*p3 ≤ p3 := (mul_lt_of_lt_one_left hp3 hA1).le
  have hLB0 : 0 ≤ L*B := (mul_pos hL0 hB).le
  have hAM0 : 0 ≤ A*M := (mul_pos hA0 (by linarith)).le
  have hAp10 : 0 ≤ A*p1 := (mul_pos hA0 hp1).le
  have hAz0 : 0 ≤ A*z := (mul_pos hA0 hz).le
  have hAzp : A*(z+p1) = A*z + A*p1 := mul_add _ _ _
  -- u is the common completion time of the first four jobs
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = A*z + p1 := ⟨_, rfl⟩
  ------------------------------------------------------------------
  -- dispatch 1: job 0 (size z) at time 0
  obtain ⟨e1, es1, rfl, c1, x1⟩ := exec_cons hes (by decide +kernel)
  have ht1 : e1.time = 0 := by
    have h1 := c1.earliest 0 (by decide +kernel) 0
    have h2 := c1.released
    have h3 := hrel_nn e1.job
    simp only [initial, r0, max_self] at h1
    linarith
  have hj1 : e1.job = 0 := by
    have hr := c1.released
    rw [ht1] at hr
    rcases hall8 e1.job with h' | h' | h' | h' | h' | h' | h' | h'
    · exact h'
    all_goals
      first
      | (rw [h', r1] at hr; linarith)
      | (rw [h', r2] at hr; linarith)
      | (rw [h', r3] at hr; linarith)
      | (rw [h', r4] at hr; linarith)
      | (rw [h', r5] at hr; linarith)
      | (rw [h', r6] at hr; linarith)
      | (rw [h', r7] at hr; linarith)
  obtain ⟨s1, hs1⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I (initial 8) e1 := ⟨_, rfl⟩
  rw [← hs1] at x1
  have hlock1 : s1.lockEnd = A*z := by
    rw [hs1, lock_after, component_initial, twoRate_nil _ A L I _ _ _ (by rw [hj1, z0]; exact hz),
      hj1, ht1, z0]
    ring
  have hready1 : ∀ m, s1.ready m = if m = e1.machine then z else 0 := by
    intro m
    rw [hs1, ready_after]
    simp only [finish, ht1, hj1, z0, zero_add, initial]
  have hhist1 : s1.history = [e1] := by
    rw [hs1, history_after, component_initial]
  have hpend1 : s1.pending = (List.finRange 8).erase 0 := by
    rw [hs1, pending_after, hj1]; rfl
  ------------------------------------------------------------------
  -- dispatch 2: job 1 (size p1) at time Az on a second machine
  obtain ⟨e2, es2, rfl, c2, x2⟩ := exec_cons x1 (by rw [hpend1]; decide +kernel)
  obtain ⟨m', hm', -⟩ := fin3_third e1.machine (e1.machine + 1) (fin3_succ_ne _)
  have ht2 : e2.time = A*z := by
    have hlo := hlock1 ▸ c2.lockExpired
    have h1 := c2.earliest 1 (by rw [hpend1]; decide +kernel) m'
    rw [r1, hready1, if_neg hm', hlock1, max_eq_right (by linarith : (0:ℝ) ≤ A*z),
      max_eq_right hεAz] at h1
    linarith
  have hj2 : e2.job = 1 := by
    have hmem := c2.pending
    rw [hpend1] at hmem
    have hall : ∀ j : Fin 8, j ∈ (List.finRange 8).erase 0 →
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    have hl := c2.longest 1 (by rw [hpend1]; decide +kernel) (by rw [r1, ht2]; exact hεAz)
    have hr := c2.released
    rw [ht2] at hr
    rcases hall _ hmem with h' | h' | h' | h' | h' | h' | h'
    · exact h'
    · rw [h', z2, z1] at hl; linarith
    · rw [h', z3, z1] at hl; linarith
    all_goals
      first
      | (rw [h', r4] at hr; linarith)
      | (rw [h', r5] at hr; linarith)
      | (rw [h', r6] at hr; linarith)
      | (rw [h', r7] at hr; linarith)
  have hm12 : e2.machine ≠ e1.machine := by
    intro hm
    have := c2.machineReady
    rw [hready1, if_pos hm, ht2] at this
    linarith
  have hcomp2 : component s1 e2.time = [e1] := by
    rw [component_keep s1 e2.time e1.machine (by rw [hready1, if_pos rfl, ht2]; linarith),
      hhist1]
  obtain ⟨s2, hs2⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s1 e2 := ⟨_, rfl⟩
  rw [← hs2] at x2
  have hlock2 : s2.lockEnd = A*(z+p1) := by
    rw [hs2, lock_after, hcomp2, twoRate_one _ A L I _ _ e1 _ (by rw [hj2, z1]; exact hp1), ht2,
      hj2, z1]
    ring
  have hready2 : ∀ m, s2.ready m = if m = e2.machine then u else s1.ready m := by
    intro m
    rw [hs2, ready_after]
    simp only [finish, ht2, hj2, z1, hu]
  have hhist2 : s2.history = [e2, e1] := by
    rw [hs2, history_after, hcomp2]
  have hpend2 : s2.pending = ((List.finRange 8).erase 0).erase 1 := by
    rw [hs2, pending_after, hpend1, hj2]
  ------------------------------------------------------------------
  -- dispatch 3: job 2 (size p2) at time A(z+p1) on the third machine
  obtain ⟨e3, es3, rfl, c3, x3⟩ := exec_cons x2 (by rw [hpend2]; decide +kernel)
  obtain ⟨m3, hm31, hm32⟩ := fin3_third e1.machine e2.machine (Ne.symm hm12)
  have hlo3 := hlock2 ▸ c3.lockExpired
  have ht3 : e3.time = A*(z+p1) := by
    have h1 := c3.earliest 2 (by rw [hpend2]; decide +kernel) m3
    rw [r2, hready2, if_neg hm32, hready1, if_neg hm31, hlock2,
      max_eq_right (by linarith : (0:ℝ) ≤ A*(z+p1)),
      max_eq_right (by linarith : ε ≤ A*(z+p1))] at h1
    linarith
  have hj3 : e3.job = 2 := by
    have hmem := c3.pending
    rw [hpend2] at hmem
    have hall : ∀ j : Fin 8, j ∈ ((List.finRange 8).erase 0).erase 1 →
        j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    have hl := c3.longest 2 (by rw [hpend2]; decide +kernel) (by rw [r2, ht3]; linarith)
    have hr := c3.released
    rw [ht3] at hr
    rcases hall _ hmem with h' | h' | h' | h' | h' | h'
    · exact h'
    · rw [h', z3, z2] at hl; linarith
    all_goals
      first
      | (rw [h', r4] at hr; linarith)
      | (rw [h', r5] at hr; linarith)
      | (rw [h', r6] at hr; linarith)
      | (rw [h', r7] at hr; linarith)
  have hm3 : e3.machine ≠ e1.machine ∧ e3.machine ≠ e2.machine := by
    have hr := c3.machineReady
    constructor
    · intro hm
      rw [hready2, if_neg (hm ▸ Ne.symm hm12), hm, hready1, if_pos rfl, ht3] at hr
      linarith
    · intro hm
      rw [hready2, if_pos hm, ht3, hu] at hr
      linarith
  have hcomp3 : component s2 e3.time = [e2, e1] := by
    rw [component_keep s2 e3.time e1.machine
      (by rw [hready2, if_neg (Ne.symm hm12), hready1, if_pos rfl, ht3]; linarith), hhist2]
  obtain ⟨s3, hs3⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s2 e3 := ⟨_, rfl⟩
  rw [← hs3] at x3
  have hlock3' : s3.lockEnd = z := by
    rw [hs3, lock_after, hcomp3,
      twoRate_two _ A L I _ _ e2 e1 _ (by rw [hj3, z2]; exact hp2) (by rw [hj2, hj3, z1, z2]; exact hc3),
      ht3, hj3, z2]
    linarith
  have hready3 : ∀ m, s3.ready m = if m = e3.machine then u else s2.ready m := by
    intro m
    rw [hs3, ready_after]
    simp only [finish, ht3, hj3, z2]
    rw [hu, hu1]
  have hhist3 : s3.history = [e3, e2, e1] := by
    rw [hs3, history_after, hcomp3]
  have hpend3 : s3.pending = (((List.finRange 8).erase 0).erase 1).erase 2 := by
    rw [hs3, pending_after, hpend2, hj3]
  have hr3_1 : s3.ready e1.machine = z := by
    rw [hready3, if_neg (Ne.symm hm3.1), hready2, if_neg (Ne.symm hm12), hready1, if_pos rfl]
  have hr3_2 : s3.ready e2.machine = u := by
    rw [hready3, if_neg (Ne.symm hm3.2), hready2, if_pos rfl]
  have hr3_3 : s3.ready e3.machine = u := by
    rw [hready3, if_pos rfl]
  have hzu : z < u := by rw [hu, ← hu2]; linarith
  ------------------------------------------------------------------
  -- dispatch 4: job 3 (size p3) at time z on the first machine
  obtain ⟨e4, es4, rfl, c4, x4⟩ := exec_cons x3 (by rw [hpend3]; decide +kernel)
  have hup4 : e4.time ≤ z := by
    have h1 := c4.earliest 3 (by rw [hpend3]; decide +kernel) e1.machine
    rw [r3, hr3_1, hlock3', max_self, max_eq_right (by linarith : ε ≤ z)] at h1
    exact h1
  have hm4 : e4.machine = e1.machine := by
    have hr := c4.machineReady
    rcases fin3_cover _ _ _ e4.machine (Ne.symm hm12) hm3.1 hm3.2 with h' | h' | h'
    · exact h'
    · rw [h', hr3_2] at hr; linarith
    · rw [h', hr3_3] at hr; linarith
  have ht4 : e4.time = z := by
    have hr := c4.machineReady
    rw [hm4, hr3_1] at hr
    linarith
  have hj4 : e4.job = 3 := by
    have hmem := c4.pending
    rw [hpend3] at hmem
    have hall : ∀ j : Fin 8, j ∈ (((List.finRange 8).erase 0).erase 1).erase 2 →
        j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    have hr := c4.released
    rw [ht4] at hr
    rcases hall _ hmem with h' | h' | h' | h' | h'
    · exact h'
    all_goals
      first
      | (rw [h', r4] at hr; linarith)
      | (rw [h', r5] at hr; linarith)
      | (rw [h', r6] at hr; linarith)
      | (rw [h', r7] at hr; linarith)
  have hcomp4 : component s3 e4.time = [e3, e2, e1] := by
    rw [component_keep s3 e4.time e1.machine (by rw [hr3_1, ht4]), hhist3]
  obtain ⟨s4, hs4⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s3 e4 := ⟨_, rfl⟩
  rw [← hs4] at x4
  have hlock4 : s4.lockEnd = z + A*p3 := by
    rw [hs4, lock_after, hcomp4,
      twoRate_long A L I _ _ _ e2 (by simp) _ (by rw [hj2, hj4, z1, z3]; exact hc4), ht4, hj4, z3]
  have hready4 : ∀ m, s4.ready m = u := by
    intro m
    rw [hs4, ready_after]
    have hf : finish I e4 = u := by
      simp only [finish, ht4, hj4, z3]; rw [hu, hu2]
    rcases fin3_cover _ _ _ m (Ne.symm hm12) hm3.1 hm3.2 with h' | h' | h'
    · rw [if_pos (h'.trans hm4.symm), hf]
    · rw [if_neg (by rw [h', hm4]; exact hm12), h', hr3_2]
    · rw [if_neg (by rw [h', hm4]; exact hm3.1), h', hr3_3]
  have hhist4 : s4.history = [e4, e3, e2, e1] := by
    rw [hs4, history_after, hcomp4]
  have hpend4 : s4.pending = ((((List.finRange 8).erase 0).erase 1).erase 2).erase 3 := by
    rw [hs4, pending_after, hpend3, hj4]
  ------------------------------------------------------------------
  -- dispatch 5: job 4 (size B) at time u, with a short lock
  obtain ⟨e5, es5, rfl, c5, x5⟩ := exec_cons x4 (by rw [hpend4]; decide +kernel)
  have ht5 : e5.time = u := by
    have hup : e5.time ≤ u := by
      have h1 := c5.earliest 4 (by rw [hpend4]; decide +kernel) 0
      rw [r4, hready4, hlock4, max_eq_left (by linarith : z + A*p3 ≤ u),
        max_eq_right (by rw [hu, ← hu2]; linarith : z + ε ≤ u)] at h1
      exact h1
    have hr := c5.machineReady
    rw [hready4] at hr
    linarith
  have hrelu : ∀ j : Fin 8, I.release j ≤ u := by
    intro j
    rcases hall8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (rw [r0]; linarith)
      | (rw [r1]; linarith)
      | (rw [r2]; linarith)
      | (rw [r3]; linarith)
      | (rw [r4]; rw [hu, ← hu2]; linarith)
      | (rw [r5]; rw [hu, ← hu2]; linarith)
      | (rw [r6]; rw [hu, ← hu2]; linarith)
      | (rw [r7]; rw [hu, ← hu2]; linarith)
  have hj5 : e5.job = 4 := by
    have hmem := c5.pending
    rw [hpend4] at hmem
    have hall : ∀ j : Fin 8, j ∈ ((((List.finRange 8).erase 0).erase 1).erase 2).erase 3 →
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    have hl := c5.longest 4 (by rw [hpend4]; decide +kernel) (by rw [ht5]; exact hrelu 4)
    rcases hall _ hmem with h' | h' | h' | h'
    · exact h'
    · rw [h', z5, z4] at hl; linarith
    · rw [h', z6, z4] at hl; linarith
    · rw [h', z7, z4] at hl; linarith
  have hcomp5 : component s4 e5.time = [e4, e3, e2, e1] := by
    rw [component_keep s4 e5.time 0 (by rw [hready4, ht5]), hhist4]
  have hguard : ShortGuard .history I L [e4, e3, e2, e1] e5.time e5.job := by
    rw [hj5, ht5]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hj1, hj2, hj3, hj4,
        z0, z1, z2, z3, z4, add_zero]
      exact g1
    · intro e he _
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rw [z4]
      rcases he with rfl | rfl | rfl | rfl
      · rw [hj4, z3]; linarith
      · rw [hj3, z2]; linarith
      · rw [hj2, z1]; exact g2p1
      · rw [hj1, z0]; exact g2z
    · refine ⟨e4, by simp, by rw [hj4, z3, z4]; exact g3, ?_, by rw [ht4]; exact hzu⟩
      simp only [componentStart, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.map_some, Option.getD_some, ht1, ht4, z4]
      linarith
  obtain ⟨s5, hs5⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s4 e5 := ⟨_, rfl⟩
  rw [← hs5] at x5
  have hlock5 : s5.lockEnd = u + L*B := by
    rw [hs5, lock_after, hcomp5, twoRate_short _ A L I _ _ _ _ hguard, ht5, hj5, z4]
  have hready5 : ∀ m, s5.ready m = if m = e5.machine then u + B else u := by
    intro m
    rw [hs5, ready_after, hready4]
    simp only [finish, ht5, hj5, z4]
  have hhist5 : s5.history = [e5, e4, e3, e2, e1] := by
    rw [hs5, history_after, hcomp5]
  have hpend5 : s5.pending = (((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4 := by
    rw [hs5, pending_after, hpend4, hj5]
  ------------------------------------------------------------------
  -- dispatch 6: job 5 (size M) at time u + LB, with a long lock
  obtain ⟨e6, es6, rfl, c6, x6⟩ := exec_cons x5 (by rw [hpend5]; decide +kernel)
  obtain ⟨m6, hm6, -⟩ := fin3_third e5.machine (e5.machine + 1) (fin3_succ_ne _)
  have ht6 : e6.time = u + L*B := by
    have hlo := hlock5 ▸ c6.lockExpired
    have h1 := c6.earliest 5 (by rw [hpend5]; decide +kernel) m6
    rw [hready5, if_neg hm6, hlock5, max_eq_right (by linarith : u ≤ u + L*B),
      max_eq_right (le_trans (hrelu 5) (by linarith : u ≤ u + L*B))] at h1
    linarith
  have hj6 : e6.job = 5 := by
    have hmem := c6.pending
    rw [hpend5] at hmem
    have hall : ∀ j : Fin 8, j ∈ (((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4 →
        j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    have hl := c6.longest 5 (by rw [hpend5]; decide +kernel)
      (by rw [ht6]; linarith [hrelu 5, (by linarith : (0:ℝ) ≤ L*B)])
    rcases hall _ hmem with h' | h' | h'
    · exact h'
    · rw [h', z6, z5] at hl; linarith
    · rw [h', z7, z5] at hl; linarith
  have hm65 : e6.machine ≠ e5.machine := by
    intro hm
    have hr := c6.machineReady
    rw [hready5, if_pos hm, ht6] at hr
    linarith
  have hcomp6 : component s5 e6.time = [e5, e4, e3, e2, e1] := by
    rw [component_keep s5 e6.time e5.machine (by rw [hready5, if_pos rfl, ht6]; linarith),
      hhist5]
  obtain ⟨s6, hs6⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s5 e6 := ⟨_, rfl⟩
  rw [← hs6] at x6
  have hlock6 : s6.lockEnd = u + L*B + A*M := by
    rw [hs6, lock_after, hcomp6,
      twoRate_long A L I _ _ _ e5 (by simp) _ (by rw [hj5, hj6, z4, z5]; exact hBM7), ht6, hj6, z5]
  have hready6 : ∀ m, s6.ready m = if m = e6.machine then u + L*B + M else s5.ready m := by
    intro m
    rw [hs6, ready_after]
    simp only [finish, ht6, hj6, z5]
  have hpend6 : s6.pending =
      ((((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5 := by
    rw [hs6, pending_after, hpend5, hj6]
  ------------------------------------------------------------------
  -- dispatch 7: a job of size h at time u + LB + AM on the remaining machine
  obtain ⟨e7, es7, rfl, c7, x7⟩ := exec_cons x6 (by rw [hpend6]; decide +kernel)
  obtain ⟨m7, hm75, hm76⟩ := fin3_third e5.machine e6.machine (Ne.symm hm65)
  have ht7 : e7.time = u + L*B + A*M := by
    have hlo := hlock6 ▸ c7.lockExpired
    have h1 := c7.earliest 6 (by rw [hpend6]; decide +kernel) m7
    have hpos : u ≤ u + L*B + A*M := by linarith
    rw [hready6, if_neg hm76, hready5, if_neg hm75, hlock6, max_eq_right hpos,
      max_eq_right (le_trans (hrelu 6) hpos)] at h1
    linarith
  have hlate : ∀ j : Fin 8,
      j ∈ ((((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5 →
      I.size j = h := by
    have hall : ∀ j : Fin 8,
        j ∈ ((((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5 →
        j = 6 ∨ j = 7 := by decide +kernel
    intro j hj
    rcases hall j hj with h' | h'
    · rw [h', z6]
    · rw [h', z7]
  have hz7 : I.size e7.job = h := hlate _ (hpend6 ▸ c7.pending)
  have hm7 : e7.machine ≠ e5.machine ∧ e7.machine ≠ e6.machine := by
    have hr := c7.machineReady
    constructor
    · intro hm
      rw [hready6, if_neg (by rw [hm]; exact Ne.symm hm65), hready5, if_pos hm, ht7] at hr
      linarith
    · intro hm
      rw [hready6, if_pos hm, ht7] at hr
      linarith
  obtain ⟨s7, hs7⟩ : ∃ s, s = afterDispatch (twoRate .history A L) I s6 e7 := ⟨_, rfl⟩
  rw [← hs7] at x7
  have hready7 : ∀ m, u + L*B + M ≤ s7.ready m := by
    intro m
    rw [hs7, ready_after]
    rcases fin3_cover _ _ _ m (Ne.symm hm65) hm7.1 hm7.2 with h' | h' | h'
    · rw [if_neg (by rw [h']; exact Ne.symm hm7.1), hready6, if_neg (by rw [h']; exact Ne.symm hm65),
        hready5, if_pos h']
      linarith
    · rw [if_neg (by rw [h']; exact Ne.symm hm7.2), hready6, if_pos h']
    · rw [if_pos h']
      simp only [finish, ht7, hz7]
      linarith
  have hpend7 : s7.pending ≠ [] := by
    rw [hs7, pending_after, hpend6]
    have hall : ∀ j : Fin 8,
        j ∈ ((((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5 →
        (((((((List.finRange 8).erase 0).erase 1).erase 2).erase 3).erase 4).erase 5).erase j
          ≠ [] := by decide +kernel
    exact hall _ (hpend6 ▸ c7.pending)
  ------------------------------------------------------------------
  -- dispatch 8: the other job of size h, after some machine frees at u + LB + M
  obtain ⟨e8, es8, rfl, c8, -⟩ := exec_cons x7 hpend7
  have hz8 : I.size e8.job = h := by
    have hmem := c8.pending
    rw [hs7, pending_after] at hmem
    exact hlate _ (hpend6 ▸ List.mem_of_mem_erase hmem)
  have ht8 : u + L*B + M ≤ e8.time := le_trans (hready7 _) c8.machineReady
  refine ⟨e8, by simp, ?_⟩
  unfold finish
  rw [hz8]
  linarith

/-- Interval bounds for `b = c(2c-1)/D(c)` and `z = (1-c^2) b / c` when `0.801 < c < 0.802`. -/
theorem bounds (c b z : ℝ) (hc1 : 801/1000 < c) (hc2 : c < 802/1000)
    (hbD : b*(2*c^4+2*c^3+c^2-1) = c*(2*c-1)) (hcz : c*z = (1-c^2)*b) :
    3209/10000 < b ∧ b < 3246/10000 ∧ 1427/10000 < z ∧ z < 1453/10000 := by
  have h2 : (801/1000:ℝ)^2 < c^2 := pow_lt_pow_left₀ hc1 (by norm_num) (by norm_num)
  have h3 : (801/1000:ℝ)^3 < c^3 := pow_lt_pow_left₀ hc1 (by norm_num) (by norm_num)
  have h4 : (801/1000:ℝ)^4 < c^4 := pow_lt_pow_left₀ hc1 (by norm_num) (by norm_num)
  have h2' : c^2 < (802/1000:ℝ)^2 := pow_lt_pow_left₀ hc2 (by linarith) (by norm_num)
  have h3' : c^3 < (802/1000:ℝ)^3 := pow_lt_pow_left₀ hc2 (by linarith) (by norm_num)
  have h4' : c^4 < (802/1000:ℝ)^4 := pow_lt_pow_left₀ hc2 (by linarith) (by norm_num)
  have hD1 : 149274/100000 < 2*c^4+2*c^3+c^2-1 := by norm_num at h2 h3 h4 ⊢; linarith
  have hD2 : 2*c^4+2*c^3+c^2-1 < 150233/100000 := by norm_num at h2' h3' h4' ⊢; linarith
  have hN1 : 482202/1000000 ≤ c*(2*c-1) := by nlinarith
  have hN2 : c*(2*c-1) ≤ 484408/1000000 := by nlinarith
  have hb0 : 0 < b := by
    by_contra hneg
    push Not at hneg
    have : b*(2*c^4+2*c^3+c^2-1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  have hb1 : 3209/10000 < b := by nlinarith
  have hb2 : b < 3246/10000 := by nlinarith
  have hc0 : 0 < c := by linarith
  have hz1 : 1427/10000 < z := by nlinarith
  have hz2 : z < 1453/10000 := by nlinarith
  exact ⟨hb1, hb2, hz1, hz2⟩

/-- At `L = L_*` the eight-job makespan equals `1 + v` exactly. -/
theorem ident (v c b z : ℝ) (hc : c = 1 - v^2) (hf : v^3 - v^2 - 2*v + 1 = 0)
    (hbD : b*(2*c^4+2*c^3+c^2-1) = c*(2*c-1)) (hcz : c*z = (1-c^2)*b) :
    (2*c^4+2*c^3+c^2-1) * c *
      (v^2*z + b + Lstar v*(1-b) + (1 - c*b - c*(c*b)) + (1-z)/2 - 1 - v) = 0 := by
  subst hc
  unfold Lstar
  linear_combination (2*v^10 - 11*v^8 + 24*v^6 - 51*v^4/2 + 12*v^2 - 2) * hcz +
    (-139*v^4/82 + 17*v^3/41 + 133*v^2/41 - 17*v/41 - 43/41) * hbD +
    (16*v^9/41 + 64*v^8/41 - 45*v^7/41 - 221*v^6/41 - 12*v^5/41 + 321*v^4/41 + 60*v^3/41
      - 211*v^2/41 - 19*v/41 + 47/41) * hf

/-- The offline queues `(p1, B), (p2, p3, M), (z, h, h)` meet the deadline `1 + ε`. -/
theorem offline (z p1 p2 p3 B M h ε : ℝ) (hz : 0 ≤ z) (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hzp1 : z ≤ p1) (hzp23 : z ≤ p2 + p3) (hB : B = 1 - p1) (hM : M = 1 - p2 - p3)
    (hh2 : h = (1 - z)/2) :
    OfflineBy (inst z p1 p2 p3 B M h ε) (1 + ε) := by
  have hall8 : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    decide +kernel
  let st : Fin 8 → ℝ := ![0, ε, ε, ε + p2, ε + p1, ε + p2 + p3, z + ε, z + ε + h]
  let mc : Fin 8 → Machine := ![2, 0, 1, 1, 0, 1, 2, 2]
  have r0 : (inst z p1 p2 p3 B M h ε).release 0 = 0 := rfl
  have r1 : (inst z p1 p2 p3 B M h ε).release 1 = ε := rfl
  have r2 : (inst z p1 p2 p3 B M h ε).release 2 = ε := rfl
  have r3 : (inst z p1 p2 p3 B M h ε).release 3 = ε := rfl
  have r4 : (inst z p1 p2 p3 B M h ε).release 4 = z + ε := rfl
  have r5 : (inst z p1 p2 p3 B M h ε).release 5 = z + ε := rfl
  have r6 : (inst z p1 p2 p3 B M h ε).release 6 = z + ε := rfl
  have r7 : (inst z p1 p2 p3 B M h ε).release 7 = z + ε := rfl
  have z0 : (inst z p1 p2 p3 B M h ε).size 0 = z := rfl
  have z1 : (inst z p1 p2 p3 B M h ε).size 1 = p1 := rfl
  have z2 : (inst z p1 p2 p3 B M h ε).size 2 = p2 := rfl
  have z3 : (inst z p1 p2 p3 B M h ε).size 3 = p3 := rfl
  have z4 : (inst z p1 p2 p3 B M h ε).size 4 = B := rfl
  have z5 : (inst z p1 p2 p3 B M h ε).size 5 = M := rfl
  have z6 : (inst z p1 p2 p3 B M h ε).size 6 = h := rfl
  have z7 : (inst z p1 p2 p3 B M h ε).size 7 = h := rfl
  have s0 : st 0 = 0 := rfl
  have s1 : st 1 = ε := rfl
  have s2 : st 2 = ε := rfl
  have s3 : st 3 = ε + p2 := rfl
  have s4 : st 4 = ε + p1 := rfl
  have s5 : st 5 = ε + p2 + p3 := rfl
  have s6 : st 6 = z + ε := rfl
  have s7 : st 7 = z + ε + h := rfl
  refine ⟨⟨st, mc⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    show (inst z p1 p2 p3 B M h ε).release i ≤ st i
    rcases hall8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0, s0]
    · rw [r1, s1]
    · rw [r2, s2]
    · rw [r3, s3]; linarith
    · rw [r4, s4]; linarith
    · rw [r5, s5]; linarith
    · rw [r6, s6]
    · rw [r7, s7]; linarith
  · intro i j hij hm
    change mc i = mc j at hm
    show st i + (inst z p1 p2 p3 B M h ε).size i ≤ st j ∨
      st j + (inst z p1 p2 p3 B M h ε).size j ≤ st i
    rcases hall8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hall8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd hm (by decide +kernel)
      | skip
    -- (0,6) (0,7) (1,4) (2,3) (2,5) (3,5) (6,7) and symmetric
    · left; rw [s0, z0, s6]; linarith
    · left; rw [s0, z0, s7]; linarith
    · left; rw [s1, z1, s4]
    · left; rw [s2, z2, s3]
    · left; rw [s2, z2, s5]; linarith
    · right; rw [s2, z2, s3]
    · left; rw [s3, z3, s5]
    · right; rw [s1, z1, s4]
    · right; rw [s2, z2, s5]; linarith
    · right; rw [s3, z3, s5]
    · right; rw [s0, z0, s6]; linarith
    · left; rw [s6, z6, s7]
    · right; rw [s0, z0, s7]; linarith
    · right; rw [s6, z6, s7]
  · intro i
    show st i + (inst z p1 p2 p3 B M h ε).size i ≤ 1 + ε
    rcases hall8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s0, z0]; linarith
    · rw [s1, z1]; linarith
    · rw [s2, z2]; linarith
    · rw [s3, z3]; linarith
    · rw [s4, z4, hB]; linarith
    · rw [s5, z5, hM]; linarith
    · rw [s6, z6, hh2]; linarith
    · rw [s7, z7, hh2]; linarith

end Makespan3.EightJobProof

set_option maxHeartbeats 1000000 in
open Makespan3.EightJobProof in
theorem solution (v L : ℝ) (hv : RootV v) (hL1 : Lstar v < L) (hL2 : L ≤ v^2) :
    ∃ q, 1 + v < q ∧ ForcedLower (twoRate .history (v^2) L) q := by
  obtain ⟨hv1, hv2, hf⟩ := hv
  have hLs : 194/1000 < Lstar v := by
    unfold Lstar
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hL0 : 0 < L := by linarith
  have hA0 : 0 < v^2 := by positivity
  have hA1 : v^2 < 1 := by nlinarith
  have hAlo : 198/1000 < v^2 := by nlinarith
  have hAhi : v^2 < 199/1000 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - v^2 := ⟨_, rfl⟩
  have hc1 : 801/1000 < c := by rw [hc]; linarith
  have hc2 : c < 802/1000 := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hDpos : 0 < 2*c^4+2*c^3+c^2-1 := by nlinarith [sq_nonneg c, mul_pos hc0 hc0]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = c*(2*c-1)/(2*c^4+2*c^3+c^2-1) := ⟨_, rfl⟩
  have hbD : b*(2*c^4+2*c^3+c^2-1) = c*(2*c-1) := by
    rw [hb, div_mul_cancel₀ _ hDpos.ne']
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1-c^2)*b/c := ⟨_, rfl⟩
  have hcz : c*z = (1-c^2)*b := by rw [hz, mul_div_cancel₀ _ hc0.ne']
  obtain ⟨hb1, hb2, hz1, hz2⟩ := bounds c b z hc1 hc2 hbD hcz
  have hAc : v^2 = 1 - c := by rw [hc]; ring
  -- the limiting makespan
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = v^2*z + b + L*(1-b) + (1 - c*b - c*(c*b)) + (1-z)/2 :=
    ⟨_, rfl⟩
  have hR : v^2*z + b + Lstar v*(1-b) + (1 - c*b - c*(c*b)) + (1-z)/2 - 1 - v = 0 := by
    have h0 := ident v c b z hc hf hbD hcz
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · linarith
    · exact h1
  have hqv : 1 + v < q := by
    have : q - (1 + v) = (L - Lstar v)*(1-b) := by rw [hq]; linarith
    have : 0 < (L - Lstar v)*(1-b) := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨q, hqv, ?_⟩
  intro ρ hρ
  -- numerical facts about the sizes
  have hcb1 : 2570/10000 < c*b := by
    have := mul_lt_mul'' hc1 hb1 (by norm_num) (by norm_num)
    linarith
  have hcb2 : c*b < 2604/10000 := by
    have := mul_lt_mul'' hc2 hb2 hc0.le (by linarith)
    linarith
  have hc2b1 : 2058/10000 < c*(c*b) := by
    have := mul_lt_mul'' hc1 hcb1 (by norm_num) (by norm_num)
    linarith
  have hc2b2 : c*(c*b) < 2089/10000 := by
    have := mul_lt_mul'' hc2 hcb2 hc0.le (by linarith)
    linarith
  have hAz1 : 0 < v^2*z := by positivity
  have hden : 0 < 2*(1 + |ρ|) := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (v^2*z) (c*(c*b))) ((q - ρ)/(2*(1 + |ρ|))) :=
    ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]; exact lt_min (lt_min hAz1 (by linarith)) (div_pos (by linarith) hden)
  have hεAz : ε ≤ v^2*z := by rw [hε]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hεp3 : ε ≤ c*(c*b) := by rw [hε]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hερ : ε ≤ (q - ρ)/(2*(1 + |ρ|)) := by rw [hε]; exact min_le_right _ _
  have hvalid : Valid (inst z b (c*b) (c*(c*b)) (1-b) (1 - c*b - c*(c*b)) ((1-z)/2) ε) := by
    have hall8 : ∀ j : Fin 8,
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel
    refine ⟨by norm_num, fun j => ?_⟩
    rcases hall8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_refl 0, by show (0:ℝ) < z; linarith⟩
    · exact ⟨by show (0:ℝ) ≤ ε; linarith, by show (0:ℝ) < b; linarith⟩
    · exact ⟨by show (0:ℝ) ≤ ε; linarith, by show (0:ℝ) < c*b; linarith⟩
    · exact ⟨by show (0:ℝ) ≤ ε; linarith, by show (0:ℝ) < c*(c*b); linarith⟩
    · exact ⟨by show (0:ℝ) ≤ z + ε; linarith, by show (0:ℝ) < 1 - b; linarith⟩
    · exact ⟨by show (0:ℝ) ≤ z + ε; linarith,
        by show (0:ℝ) < 1 - c*b - c*(c*b); linarith⟩
    · exact ⟨by show (0:ℝ) ≤ z + ε; linarith, by show (0:ℝ) < (1-z)/2; linarith⟩
    · exact ⟨by show (0:ℝ) ≤ z + ε; linarith, by show (0:ℝ) < (1-z)/2; linarith⟩
  refine ⟨8, _, 1 + ε, hvalid,
    offline z b (c*b) (c*(c*b)) (1-b) (1 - c*b - c*(c*b)) ((1-z)/2) ε (by linarith)
      hε0.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) rfl (by ring) rfl,
    Makespan3.runs_exist _ 8 _ hvalid, ?_⟩
  intro es hes
  -- the trace hypotheses
  have hAzb : v^2*(z+b) < z := by
    have := mul_lt_mul'' hAhi (by linarith : z + b < 4699/10000) hA0.le (by linarith)
    linarith
  have hu1 : v^2*z + b = v^2*(z+b) + c*b := by rw [hAc]; ring
  have hu2 : z + c*(c*b) = v^2*z + b := by rw [hAc]; linear_combination hcz
  have hlock3 : v^2*(z+b) + v^2*(c*b) = z := by rw [hAc]; linear_combination -hcz
  have hAMh : v^2*(1 - c*b - c*(c*b)) + (1-z)/2 = 1 - c*b - c*(c*b) := by
    have h1 : c * (v^2*(1 - c*b - c*(c*b)) + (1-z)/2 - (1 - c*b - c*(c*b))) = 0 := by
      rw [hAc]; linear_combination (1/2) * hbD - (1/2) * hcz
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith
  have hLBM : L*(1-b) + (1 - c*b - c*(c*b)) ≤ 1 - b := by
    have : L*(1-b) ≤ v^2*(1-b) := mul_le_mul_of_nonneg_right hL2 (by linarith)
    have : v^2*(1-b) + (1 - c*b - c*(c*b)) - (1 - b) = (1 - c) - c*(c*b) := by rw [hAc]; ring
    linarith
  obtain ⟨e, he, hfe⟩ := trace (v^2) L z b (c*b) (c*(c*b)) (1-b) (1 - c*b - c*(c*b)) ((1-z)/2) ε
    hA0 hA1 hL0 hL2 hε0 hεAz hεp3 (by linarith) (by linarith) (by linarith) (by linarith)
    hAzb hu1 hu2 hlock3 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hLBM hAMh es hes
  have hqf : q ≤ finish (inst z b (c*b) (c*(c*b)) (1-b) (1 - c*b - c*(c*b)) ((1-z)/2) ε) e := by
    rw [hq]; exact hfe
  refine ⟨e, he, lt_of_lt_of_le ?_ hqf⟩
  · have hkey : ε * (1 + |ρ|) ≤ (q - ρ)/2 := by
      have := mul_le_mul_of_nonneg_right hερ (by positivity : (0:ℝ) ≤ 2*(1 + |ρ|))
      rw [div_mul_cancel₀ _ (ne_of_gt hden)] at this
      linarith
    have h3 : ρ * ε ≤ |ρ| * ε := mul_le_mul_of_nonneg_right (le_abs_self ρ) hε0.le
    have : ρ * (1 + ε) = ρ + ρ * ε := by ring
    have : ε * (1 + |ρ|) = ε + |ρ| * ε := by ring
    have : 0 ≤ ε := hε0.le
    linarith
