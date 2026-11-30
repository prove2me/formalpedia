-- Prove2me | solution 1 for Makespan3.four_job_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:09:57.055371+00:00
-- url     : https://prove2.me/submissions/456a2d50-4837-4e40-84b9-8c3e1819fa07

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open Makespan3

namespace Makespan3.FourJobProof

theorem pending_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).pending = s.pending.erase e.job := rfl

theorem ready_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n)
    (m : Machine) : (afterDispatch r I s e).ready m =
      if m = e.machine then finish I e else s.ready m := rfl

theorem lock_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).lockEnd =
      e.time + r n I s.count (component s e.time) e.time e.job * I.size e.job := rfl

/-- An execution from a state with a pending job begins with a legal dispatch. -/
theorem exec_cons {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) (hp : s.pending ≠ []) :
    ∃ e es', es = e :: es' ∧ LegalChoice I s e ∧ Execution r I (afterDispatch r I s e) es' := by
  cases h with
  | done hd => exact absurd hd hp
  | step c rest => exact ⟨_, _, rfl, c, rest⟩

theorem component_initial {n : ℕ} (t : ℝ) : component (initial n) t = [] := by
  unfold component
  split_ifs <;> rfl

/-- With an empty history the short-lock guard fails, so the lock fraction is `A`. -/
theorem twoRate_nil {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (j : Fin n) (hj : 0 < I.size j) : twoRate g A L n I k [] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨h1, -⟩
  simp at h1
  linarith

theorem fin3_pigeon : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ c → d = a ∨ d = b := by
  decide

/-- The four-job instance: sizes `b, g` at time `0`, two jobs of size `2g - ε` at `Ab + ε`. -/
noncomputable def inst (A ε : ℝ) : Instance 4 where
  release := ![0, 0, A * (1/(2-A)) + ε, A * (1/(2-A)) + ε]
  size := ![1/(2-A), (1-A)/(2-A), 2*((1-A)/(2-A)) - ε, 2*((1-A)/(2-A)) - ε]

end Makespan3.FourJobProof

open Makespan3.FourJobProof in
theorem solution (g : Guard) (A L : ℝ) (h : Admissible A L) :
    ForcedLower (twoRate g A L) (1 + (1-A)/(2-A)) := by
  obtain ⟨hL, hLA, hA1⟩ := h
  have hA0 : 0 < A := lt_of_lt_of_le hL hLA
  have h2A : 0 < 2 - A := by linarith
  set b := 1/(2-A) with hb
  set gg := (1-A)/(2-A) with hgg
  have hbg : b + gg = 1 := by rw [hb, hgg]; field_simp; ring
  have hAbg : A*b + gg = b := by rw [hb, hgg]; field_simp; ring
  have hAb2g : A*b + 2*gg = 1 := by rw [hb, hgg]; field_simp; ring
  have hgpos : 0 < gg := by rw [hgg]; apply div_pos <;> linarith
  have hglb : gg < b := by rw [hb, hgg]; apply div_lt_div_of_pos_right _ h2A; linarith
  have hbpos : 0 < b := by linarith
  have hAbb : A*b < b := by nlinarith
  have hAb0 : 0 < A*b := mul_pos hA0 hbpos
  intro ρ hρ
  set ε := min ((1 + gg - ρ)/2) gg with hε
  have hε0 : 0 < ε := lt_min (by linarith) hgpos
  have hεg : ε ≤ gg := min_le_right _ _
  have hερ : ε ≤ (1 + gg - ρ)/2 := min_le_left _ _
  set I := inst A ε with hI
  have rel0 : I.release 0 = 0 := rfl
  have rel1 : I.release 1 = 0 := rfl
  have rel2 : I.release 2 = A*b + ε := rfl
  have rel3 : I.release 3 = A*b + ε := rfl
  have sz0 : I.size 0 = b := rfl
  have sz1 : I.size 1 = gg := rfl
  have sz2 : I.size 2 = 2*gg - ε := rfl
  have sz3 : I.size 3 = 2*gg - ε := rfl
  have hall4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hvalid : Valid I := by
    refine ⟨by norm_num, fun j => ?_⟩
    rcases hall4 j with rfl | rfl | rfl | rfl
    · rw [rel0, sz0]; exact ⟨le_refl 0, hbpos⟩
    · rw [rel1, sz1]; exact ⟨le_refl 0, hgpos⟩
    · rw [rel2, sz2]; constructor <;> linarith
    · rw [rel3, sz3]; constructor <;> linarith
  refine ⟨4, I, 1, hvalid, ?_, Makespan3.runs_exist _ 4 I hvalid, ?_⟩
  · -- offline: `(b, g)` on machine 0, the two late jobs on machines 1 and 2
    let st : Fin 4 → ℝ := ![0, b, A*b + ε, A*b + ε]
    let mc : Fin 4 → Machine := ![0, 0, 1, 2]
    have st0 : st 0 = 0 := rfl
    have st1 : st 1 = b := rfl
    have st2 : st 2 = A*b + ε := rfl
    have st3 : st 3 = A*b + ε := rfl
    refine ⟨⟨st, mc⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i
      show I.release i ≤ st i
      rcases hall4 i with rfl | rfl | rfl | rfl
      · rw [rel0, st0]
      · rw [rel1, st1]; linarith
      · rw [rel2, st2]
      · rw [rel3, st3]
    · intro i j hij hm
      change mc i = mc j at hm
      show st i + I.size i ≤ st j ∨ st j + I.size j ≤ st i
      rcases hall4 i with rfl | rfl | rfl | rfl <;> rcases hall4 j with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij
        | exact absurd hm (by decide)
        | skip
      · left; rw [st0, sz0, st1]; linarith
      · right; rw [st0, sz0, st1]; linarith
    · intro i
      show st i + I.size i ≤ 1
      rcases hall4 i with rfl | rfl | rfl | rfl
      · rw [st0, sz0]; linarith
      · rw [st1, sz1]; linarith
      · rw [st2, sz2]; linarith
      · rw [st3, sz3]; linarith
  · intro es hes
    have hrel_nn : ∀ j : Fin 4, 0 ≤ I.release j := fun j => (hvalid.2 j).1
    have hsz_pos : ∀ j : Fin 4, 0 < I.size j := fun j => (hvalid.2 j).2
    -- first dispatch: job 0 at time 0
    obtain ⟨e1, es1, rfl, c1, x1⟩ := exec_cons hes (by decide)
    have ht1 : e1.time = 0 := by
      have h1 := c1.earliest 0 (by decide) 0
      have h2 := c1.released
      have h3 := hrel_nn e1.job
      simp only [initial, rel0, max_self] at h1
      linarith
    have hj1 : e1.job = 0 := by
      have hall : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases hall e1.job with h | h | h | h
      · exact h
      · have := c1.longest 0 (by decide) (by rw [rel0, ht1])
        rw [h, sz0, sz1] at this
        linarith
      · have := c1.released
        rw [h, rel2, ht1] at this
        linarith
      · have := c1.released
        rw [h, rel3, ht1] at this
        linarith
    set s1 := afterDispatch (twoRate g A L) I (initial 4) e1 with hs1
    have hlock1 : s1.lockEnd = A*b := by
      rw [hs1, lock_after, component_initial, twoRate_nil g A L I _ _ _ (hsz_pos _), hj1,
        ht1, sz0]
      ring
    have hready1 : ∀ m, s1.ready m = if m = e1.machine then b else 0 := by
      intro m
      rw [hs1, ready_after]
      simp only [finish, ht1, hj1, sz0, zero_add, initial]
    have hpend1 : s1.pending = (List.finRange 4).erase 0 := by
      rw [hs1, pending_after, hj1]; rfl
    -- second dispatch: job 1 at time `Ab` on another machine
    obtain ⟨e2, es2, rfl, c2, x2⟩ := exec_cons x1 (by rw [hpend1]; decide)
    have hlow2 : A*b ≤ e2.time := hlock1 ▸ c2.lockExpired
    obtain ⟨m', hm'⟩ : ∃ m' : Machine, m' ≠ e1.machine := by
      by_cases h0 : e1.machine = 0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, fun h => h0 h.symm⟩
    have ht2 : e2.time = A*b := by
      have h1 := c2.earliest 1 (by rw [hpend1]; decide) m'
      rw [rel1, hready1, if_neg hm', hlock1] at h1
      have : max (0:ℝ) (max 0 (A*b)) = A*b := by
        rw [max_eq_right (le_of_lt hAb0), max_eq_right (le_of_lt hAb0)]
      rw [this] at h1
      linarith
    have hj2 : e2.job = 1 := by
      have hmem := c2.pending
      rw [hpend1] at hmem
      have hall : ∀ j : Fin 4, j ∈ (List.finRange 4).erase 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
        decide
      rcases hall _ hmem with h | h | h
      · exact h
      · have := c2.released
        rw [h, rel2, ht2] at this
        linarith
      · have := c2.released
        rw [h, rel3, ht2] at this
        linarith
    have hm12 : e2.machine ≠ e1.machine := by
      intro hm
      have := c2.machineReady
      rw [hready1, if_pos hm, ht2] at this
      linarith
    set s2 := afterDispatch (twoRate g A L) I s1 e2 with hs2
    have hready2a : s2.ready e1.machine = b := by
      rw [hs2, ready_after, if_neg (Ne.symm hm12), hready1, if_pos rfl]
    have hready2b : s2.ready e2.machine = b := by
      rw [hs2, ready_after, if_pos rfl]
      simp only [finish, ht2, hj2, sz1]
      linarith
    have hpend2 : s2.pending = ((List.finRange 4).erase 0).erase 1 := by
      rw [hs2, pending_after, hpend1, hj2]
    have hlate : ∀ j : Fin 4, j ∈ ((List.finRange 4).erase 0).erase 1 →
        I.release j = A*b + ε ∧ I.size j = 2*gg - ε := by
      have hall : ∀ j : Fin 4, j ∈ ((List.finRange 4).erase 0).erase 1 → j = 2 ∨ j = 3 := by
        decide
      intro j hj
      rcases hall j hj with h | h
      · rw [h]; exact ⟨rel2, sz2⟩
      · rw [h]; exact ⟨rel3, sz3⟩
    -- third dispatch
    obtain ⟨e3, es3, rfl, c3, x3⟩ := exec_cons x2 (by rw [hpend2]; decide)
    have hl3 := hlate e3.job (hpend2 ▸ c3.pending)
    have hgoal : ∀ e : Event 4, I.size e.job = 2*gg - ε → b ≤ e.time → ρ * 1 < finish I e := by
      intro e hs ht
      unfold finish
      rw [hs]
      linarith
    by_cases h3 : e3.machine = e1.machine ∨ e3.machine = e2.machine
    · refine ⟨e3, by simp, hgoal e3 hl3.2 ?_⟩
      have := c3.machineReady
      rcases h3 with h | h
      · rw [h, hready2a] at this; exact this
      · rw [h, hready2b] at this; exact this
    · replace h3 := not_or.1 h3
      set s3 := afterDispatch (twoRate g A L) I s2 e3 with hs3
      have hpend3 : s3.pending ≠ [] := by
        rw [hs3, pending_after, hpend2]
        have hall : ∀ j : Fin 4, j ∈ ((List.finRange 4).erase 0).erase 1 →
            (((List.finRange 4).erase 0).erase 1).erase j ≠ [] := by decide
        exact hall _ (hpend2 ▸ c3.pending)
      obtain ⟨e4, es4, rfl, c4, -⟩ := exec_cons x3 hpend3
      have hl4 : I.release e4.job = A*b + ε ∧ I.size e4.job = 2*gg - ε := by
        have hmem := c4.pending
        rw [hs3, pending_after] at hmem
        exact hlate _ (hpend2 ▸ List.mem_of_mem_erase hmem)
      by_cases h4 : e4.machine = e3.machine
      · refine ⟨e4, by simp, ?_⟩
        have hr := c4.machineReady
        rw [hs3, ready_after, if_pos h4] at hr
        have hr3 := c3.released
        rw [hl3.1] at hr3
        unfold finish at hr ⊢
        rw [hl3.2] at hr
        rw [hl4.2]
        linarith
      · rcases fin3_pigeon _ _ _ _ (Ne.symm hm12) h3.1 h3.2 h4 with h | h
        · refine ⟨e4, by simp, hgoal e4 hl4.2 ?_⟩
          have hr := c4.machineReady
          rw [hs3, ready_after, if_neg h4, h, hready2a] at hr
          exact hr
        · refine ⟨e4, by simp, hgoal e4 hl4.2 ?_⟩
          have hr := c4.machineReady
          rw [hs3, ready_after, if_neg h4, h, hready2b] at hr
          exact hr
