-- Prove2me | solution 1 for Makespan3.residual_online
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T15:29:12.589412+00:00
-- url     : https://prove2.me/submissions/548b1784-3a9f-4349-82fd-9e069c8003cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_99.hex_d4.Thm_Makespan3_upper
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Makespan3

namespace Makespan3.ResidualOnlineProof

/-! ### Deterministic dispatches exist and are unique -/

theorem event_ext {n : ℕ} {e1 e2 : Event n} (h1 : e1.job = e2.job) (h2 : e1.time = e2.time)
    (h3 : e1.machine = e2.machine) : e1 = e2 := by
  cases e1; cases e2; simp_all

theorem exists_det {n : ℕ} (I : Instance n) (s : State n) (hs : s.pending ≠ []) :
    ∃ e : Event n, LegalChoice I s e ∧ LeastMachine s e := by
  classical
  let f : Fin n × Machine → ℝ := fun p => max (I.release p.1) (max (s.ready p.2) s.lockEnd)
  have hne : (s.pending.toFinset ×ˢ (Finset.univ : Finset Machine)).Nonempty := by
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s.pending hs
    exact ⟨(j, 0), Finset.mem_product.2 ⟨List.mem_toFinset.2 hj, Finset.mem_univ _⟩⟩
  obtain ⟨⟨j0, m0⟩, hmem, hmin⟩ := Finset.exists_min_image _ f hne
  have hj0 : j0 ∈ s.pending := List.mem_toFinset.1 (Finset.mem_product.1 hmem).1
  let Q := s.pending.toFinset.filter (fun j => I.release j ≤ f (j0, m0))
  have hQ : Q.Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj0, le_max_left _ _⟩⟩
  obtain ⟨j1, hj1Q, hj1max⟩ := Finset.exists_max_image Q I.size hQ
  let Q' := Q.filter (fun j => I.size j = I.size j1)
  have hQ' : Q'.Nonempty := ⟨j1, Finset.mem_filter.2 ⟨hj1Q, rfl⟩⟩
  have hjsQ' : Q'.min' hQ' ∈ Q' := Finset.min'_mem _ _
  have hjsQ : Q'.min' hQ' ∈ Q := (Finset.mem_filter.1 hjsQ').1
  have hjs_size : I.size (Q'.min' hQ') = I.size j1 := (Finset.mem_filter.1 hjsQ').2
  have hjsP : Q'.min' hQ' ∈ s.pending := List.mem_toFinset.1 (Finset.mem_filter.1 hjsQ).1
  have hjsrel : I.release (Q'.min' hQ') ≤ f (j0, m0) := (Finset.mem_filter.1 hjsQ).2
  have hm0 : s.ready m0 ≤ f (j0, m0) := le_trans (le_max_left _ _) (le_max_right _ _)
  let M := (Finset.univ : Finset Machine).filter (fun m => s.ready m ≤ f (j0, m0))
  have hM : M.Nonempty := ⟨m0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0⟩⟩
  have hm1 : M.min' hM ∈ M := Finset.min'_mem _ _
  refine ⟨⟨Q'.min' hQ', f (j0, m0), M.min' hM⟩, ?_, ?_⟩
  · refine
      { pending := hjsP
        released := hjsrel
        machineReady := (Finset.mem_filter.1 hm1).2
        lockExpired := ?_
        earliest := ?_
        longest := ?_
        tieOrder := ?_ }
    · show s.lockEnd ≤ max (I.release j0) (max (s.ready m0) s.lockEnd)
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    · intro j hj m
      exact hmin (j, m) (Finset.mem_product.2 ⟨List.mem_toFinset.2 hj, Finset.mem_univ _⟩)
    · intro j hj hrel
      show I.size j ≤ I.size (Q'.min' hQ')
      rw [hjs_size]
      exact hj1max j (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj, hrel⟩)
    · intro j hj hrel hsz
      show Q'.min' hQ' ≤ j
      apply Finset.min'_le
      exact Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hj, hrel⟩, hsz.trans hjs_size⟩
  · intro m hm
    exact Finset.min'_le M m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)

theorem det_unique {n : ℕ} {I : Instance n} {s : State n} {e1 e2 : Event n}
    (c1 : LegalChoice I s e1) (l1 : LeastMachine s e1)
    (c2 : LegalChoice I s e2) (l2 : LeastMachine s e2) : e1 = e2 := by
  have ht1 := c1.earliest e2.job c2.pending e2.machine
  have ht2 := c2.earliest e1.job c1.pending e1.machine
  have ht : e1.time = e2.time := by
    apply le_antisymm
    · exact ht1.trans (max_le c2.released (max_le c2.machineReady c2.lockExpired))
    · exact ht2.trans (max_le c1.released (max_le c1.machineReady c1.lockExpired))
  have hs1 := c1.longest e2.job c2.pending (by rw [ht]; exact c2.released)
  have hs2 := c2.longest e1.job c1.pending (by rw [← ht]; exact c1.released)
  have hj : e1.job = e2.job := le_antisymm
    (c1.tieOrder e2.job c2.pending (by rw [ht]; exact c2.released) (le_antisymm hs1 hs2))
    (c2.tieOrder e1.job c1.pending (by rw [← ht]; exact c1.released) (le_antisymm hs2 hs1))
  have hm : e1.machine = e2.machine := le_antisymm
    (l1 e2.machine (by rw [ht]; exact c2.machineReady))
    (l2 e1.machine (by rw [← ht]; exact c1.machineReady))
  exact event_ext hj ht hm

theorem lmt_cons {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n)
    (es : List (Event n)) :
    LeastMachineTrace r I s (e :: es) ↔
      LeastMachine s e ∧ LeastMachineTrace r I (afterDispatch r I s e) es := by
  simp [LeastMachineTrace]

theorem det_exec_exists {n : ℕ} (r : LockRule) (I : Instance n) :
    ∀ (k : ℕ) (s : State n), s.pending.length = k →
      ∃ es, Execution r I s es ∧ LeastMachineTrace r I s es := by
  intro k
  induction k with
  | zero =>
    intro s hs
    exact ⟨[], Execution.done (List.eq_nil_of_length_eq_zero hs), by simp [LeastMachineTrace]⟩
  | succ k ih =>
    intro s hs
    have hne : s.pending ≠ [] := by
      intro h; rw [h] at hs; simp at hs
    obtain ⟨e, he, hl⟩ := exists_det I s hne
    have hlen : (afterDispatch r I s e).pending.length = k := by
      show (s.pending.erase e.job).length = k
      rw [List.length_erase_of_mem he.pending, hs]
      omega
    obtain ⟨es, hes, hles⟩ := ih _ hlen
    exact ⟨e :: es, Execution.step he hes, (lmt_cons r I s e es).2 ⟨hl, hles⟩⟩

/-! ### Structure of executions -/

theorem exec_perm {n : ℕ} {r : LockRule} {I : Instance n} {s : State n} {es : List (Event n)}
    (h : Execution r I s es) : (es.map Event.job).Perm s.pending := by
  induction h with
  | done hd => rw [hd]; rfl
  | @step s e es c _ ih =>
    simp only [List.map_cons]
    exact ((List.Perm.cons e.job ih).trans (List.perm_cons_erase c.pending).symm)

theorem exec_legal {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) :
    ∀ e ∈ es, I.release e.job ≤ e.time := by
  induction h with
  | done _ => simp
  | step c _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact c.released
    · exact ih e he

/-- A machine's ready time never exceeds a later dispatch time on it. -/
theorem exec_ready {n : ℕ} {r : LockRule} {I : Instance n} (hsz : ∀ j, 0 ≤ I.size j)
    {s : State n} {es : List (Event n)} (h : Execution r I s es) :
    ∀ e ∈ es, s.ready e.machine ≤ e.time := by
  induction h with
  | done _ => simp
  | @step s e0 es c _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact c.machineReady
    · have := ih e he
      refine le_trans ?_ this
      show s.ready e.machine ≤
        (if e.machine = e0.machine then finish I e0 else s.ready e.machine)
      split_ifs with hm
      · rw [hm]; unfold finish; linarith [c.machineReady, hsz e0.job]
      · exact le_rfl

theorem exec_pairwise {n : ℕ} {r : LockRule} {I : Instance n} (hsz : ∀ j, 0 ≤ I.size j)
    {s : State n} {es : List (Event n)} (h : Execution r I s es) :
    es.Pairwise (fun e1 e2 => e1.machine = e2.machine → finish I e1 ≤ e2.time) := by
  induction h with
  | done _ => exact List.Pairwise.nil
  | @step s e0 es c rest ih =>
    refine List.Pairwise.cons ?_ ih
    intro e he hm
    have := exec_ready hsz rest e he
    have h2 : (afterDispatch r I s e0).ready e.machine = finish I e0 := by
      show (if e.machine = e0.machine then finish I e0 else s.ready e.machine) = _
      rw [if_pos hm.symm]
    rw [h2] at this; exact this

/-- The lock never ends before its dispatch, so later dispatch times are no earlier. -/
theorem exec_lock {n : ℕ} {r : LockRule} {I : Instance n} (hsz : ∀ j, 0 ≤ I.size j)
    (hr : ∀ k h t j, 0 ≤ r n I k h t j) {s : State n} {es : List (Event n)}
    (h : Execution r I s es) : ∀ e ∈ es, s.lockEnd ≤ e.time := by
  induction h with
  | done _ => simp
  | @step s e0 es c _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact c.lockExpired
    · have h1 := ih e he
      have h2 : e0.time ≤ (afterDispatch r I s e0).lockEnd := by
        show e0.time ≤ e0.time + r n I s.count (component s e0.time) e0.time e0.job *
          I.size e0.job
        have := mul_nonneg (hr s.count (component s e0.time) e0.time e0.job) (hsz e0.job)
        linarith
      linarith [c.lockExpired]

theorem exec_mono {n : ℕ} {r : LockRule} {I : Instance n} (hsz : ∀ j, 0 ≤ I.size j)
    (hr : ∀ k h t j, 0 ≤ r n I k h t j) {s : State n} {e0 : Event n} {es : List (Event n)}
    (h : Execution r I s (e0 :: es)) : ∀ e ∈ es, e0.time ≤ e.time := by
  cases h with
  | step c rest =>
    intro e he
    have h1 := exec_lock hsz hr rest e he
    have h2 : e0.time ≤ (afterDispatch r I s e0).lockEnd := by
      show e0.time ≤ e0.time + r n I s.count (component s e0.time) e0.time e0.job *
        I.size e0.job
      have := mul_nonneg (hr s.count (component s e0.time) e0.time e0.job) (hsz e0.job)
      linarith
    linarith

theorem det_exec_unique {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es1 es2 : List (Event n)} (h1 : Execution r I s es1) (m1 : LeastMachineTrace r I s es1)
    (h2 : Execution r I s es2) (m2 : LeastMachineTrace r I s es2) : es1 = es2 := by
  induction h1 generalizing es2 with
  | done hd =>
    cases h2 with
    | done _ => rfl
    | step c _ => exact absurd (hd ▸ c.pending) (by simp)
  | @step s e es c rest ih =>
    cases h2 with
    | done hd => exact absurd (hd ▸ c.pending) (by simp)
    | @step _ e' es' c' rest' =>
      rw [lmt_cons] at m1 m2
      have := det_unique c m1.1 c' m2.1
      subst this
      rw [ih m1.2 rest' m2.2]


/-! ### The residual two-rate lock depends only on the visible past -/

/-- Times and sizes of the dispatches in a history. -/
def gview {n : ℕ} (I : Instance n) (h : List (Event n)) : List (ℝ × ℝ) :=
  h.map fun e => (e.time, I.size e.job)

def G (g : Guard) (L : ℝ) (P : List (ℝ × ℝ)) (t x : ℝ) : Prop :=
  3*x/4 ≤ (P.map Prod.snd).sum ∧
  (∀ p ∈ P, (g = .history ∨ L*x ≤ p.1 + p.2 - t) → p.2 ≤ 7*x/10) ∧
  ∃ p ∈ P, p.2 ≤ 3*x/5 ∧ (P.getLast?.map Prod.fst).getD t + x/10 ≤ p.1 ∧ p.1 < t

theorem guard_view {n : ℕ} (g : Guard) (I : Instance n) (L : ℝ) (h : List (Event n)) (t : ℝ)
    (j : Fin n) : ShortGuard g I L h t j ↔ G g L (gview I h) t (I.size j) := by
  unfold ShortGuard G gview finish componentStart
  simp [List.map_map, List.getLast?_map, Function.comp_def]

theorem twoRate_transfer {n n' : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (I' : Instance n')
    (k k' : ℕ) (h : List (Event n)) (h' : List (Event n')) (t : ℝ) (j : Fin n) (j' : Fin n')
    (hv : gview I h = gview I' h') (hj : I.size j = I'.size j') :
    twoRate g A L n I k h t j = twoRate g A L n' I' k' h' t j' := by
  have hiff : ShortGuard g I L h t j ↔ ShortGuard g I' L h' t j' := by
    rw [guard_view, guard_view, hv, hj]
  unfold twoRate
  by_cases hg : ShortGuard g I L h t j
  · simp only [hg, hiff.1 hg, if_true]
  · simp only [hg, (not_congr hiff).1 hg, if_false]


/-! ### Simulation of two runs that share their past up to time `t` -/

section Sim

variable {n n' : ℕ} (I : Instance n) (I' : Instance n') (t : ℝ)
  (e : {j // I.release j ≤ t} ≃ {j // I'.release j ≤ t})

/-- Corresponding dispatches: same time and machine, and matched jobs. -/
def Rel (ev : Event n) (ev' : Event n') : Prop :=
  ev.time = ev'.time ∧ ev.machine = ev'.machine ∧
    ∃ h : I.release ev.job ≤ t, (e ⟨ev.job, h⟩).1 = ev'.job

/-- Corresponding states. -/
def Corr (s : State n) (s' : State n') : Prop :=
  s.ready = s'.ready ∧ s.lockEnd = s'.lockEnd ∧
    List.Forall₂ (Rel I I' t e) s.history s'.history ∧ s.pending.Nodup ∧ s'.pending.Nodup ∧
    ∀ j (h : I.release j ≤ t), j ∈ s.pending ↔ (e ⟨j, h⟩).1 ∈ s'.pending

variable {I I' t e}

theorem forall2_gview (hsp : SamePast I I' t e) {h : List (Event n)} {h' : List (Event n')}
    (hf : List.Forall₂ (Rel I I' t e) h h') : gview I h = gview I' h' := by
  induction hf with
  | nil => rfl
  | @cons a b l l' hab _ ih =>
    obtain ⟨ht, -, hj, hjob⟩ := hab
    simp only [gview, List.map_cons] at ih ⊢
    rw [ih, ht, ← hjob, (hsp.2 ⟨a.job, hj⟩).2]

theorem comp_forall2 {s : State n} {s' : State n'} (hc : Corr I I' t e s s') (τ : ℝ) :
    List.Forall₂ (Rel I I' t e) (component s τ) (component s' τ) := by
  unfold component
  rw [hc.1]
  split_ifs
  · exact List.Forall₂.nil
  · exact hc.2.2.1

/-- Matching a job of `I'` released by `t` back to `I`. -/
theorem back (hsp : SamePast I I' t e) (j' : Fin n') (h : I'.release j' ≤ t) :
    ∃ j : Fin n, ∃ hj : I.release j ≤ t, (e ⟨j, hj⟩).1 = j' ∧
      I.release j = I'.release j' ∧ I.size j = I'.size j' := by
  refine ⟨(e.symm ⟨j', h⟩).1, (e.symm ⟨j', h⟩).2, ?_, ?_, ?_⟩
  · show (e (e.symm ⟨j', h⟩)).1 = j'
    rw [e.apply_symm_apply]
  · have := (hsp.2 (e.symm ⟨j', h⟩)).1
    rw [e.apply_symm_apply] at this
    exact this.symm
  · have := (hsp.2 (e.symm ⟨j', h⟩)).2
    rw [e.apply_symm_apply] at this
    exact this.symm

theorem sim_step (g : Guard) (A L : ℝ) (hsp : SamePast I I' t e) {s : State n}
    {s' : State n'} (hc : Corr I I' t e s s') {ev : Event n} (c : LegalChoice I s ev)
    (lm : LeastMachine s ev) (ht : ev.time ≤ t) :
    ∃ ev' : Event n', Rel I I' t e ev ev' ∧ LegalChoice I' s' ev' ∧ LeastMachine s' ev' ∧
      Corr I I' t e (afterDispatch (twoRate g A L) I s ev)
        (afterDispatch (twoRate g A L) I' s' ev') := by
  obtain ⟨hready, hlock, hhist, hnd, hnd', hpend⟩ := hc
  have hj : I.release ev.job ≤ t := c.released.trans ht
  have hrel := (hsp.2 ⟨ev.job, hj⟩).1
  have hsz := (hsp.2 ⟨ev.job, hj⟩).2
  let ev' : Event n' := ⟨(e ⟨ev.job, hj⟩).1, ev.time, ev.machine⟩
  have hR : Rel I I' t e ev ev' := ⟨rfl, rfl, hj, rfl⟩
  refine ⟨ev', hR, ?_, ?_, ?_⟩
  · refine
      { pending := (hpend ev.job hj).1 c.pending
        released := ?_
        machineReady := ?_
        lockExpired := ?_
        earliest := ?_
        longest := ?_
        tieOrder := ?_ }
    · show I'.release (e ⟨ev.job, hj⟩).1 ≤ ev.time
      rw [hrel]; exact c.released
    · show s'.ready ev.machine ≤ ev.time
      rw [← hready]; exact c.machineReady
    · show s'.lockEnd ≤ ev.time
      rw [← hlock]; exact c.lockExpired
    · intro j' hj' m
      show ev.time ≤ max (I'.release j') (max (s'.ready m) s'.lockEnd)
      by_cases hr : I'.release j' ≤ t
      · obtain ⟨j, hjt, hje, hjr, -⟩ := back hsp j' hr
        have hjp : j ∈ s.pending := (hpend j hjt).2 (hje ▸ hj')
        have := c.earliest j hjp m
        rw [← hjr, ← hready, ← hlock]; exact this
      · push Not at hr
        exact le_trans (by linarith) (le_max_left _ _)
    · intro j' hj' hr'
      have hr : I'.release j' ≤ t := hr'.trans ht
      obtain ⟨j, hjt, hje, hjr, hjs⟩ := back hsp j' hr
      have hjp : j ∈ s.pending := (hpend j hjt).2 (hje ▸ hj')
      show I'.size j' ≤ I'.size (e ⟨ev.job, hj⟩).1
      rw [hsz, ← hjs]
      exact c.longest j hjp (by rw [hjr]; exact hr')
    · intro j' hj' hr' hs'
      have hr : I'.release j' ≤ t := hr'.trans ht
      obtain ⟨j, hjt, hje, hjr, hjs⟩ := back hsp j' hr
      have hjp : j ∈ s.pending := (hpend j hjt).2 (hje ▸ hj')
      have hle : ev.job ≤ j := c.tieOrder j hjp (by rw [hjr]; exact hr')
        (by rw [hjs, hs']; exact hsz)
      have : e ⟨ev.job, hj⟩ ≤ e ⟨j, hjt⟩ := hsp.1.monotone (show ev.job ≤ j from hle)
      show (e ⟨ev.job, hj⟩).1 ≤ j'
      rw [← hje]; exact this
  · intro m hm
    exact lm m (by rw [hready]; exact hm)
  · refine ⟨?_, ?_, ?_, hnd.erase _, hnd'.erase _, ?_⟩
    · funext m
      show (if m = ev.machine then finish I ev else s.ready m) =
        (if m = ev.machine then finish I' ev' else s'.ready m)
      have hfin : finish I ev = finish I' ev' := by
        show ev.time + I.size ev.job = ev.time + I'.size (e ⟨ev.job, hj⟩).1
        rw [hsz]
      rw [hfin, hready]
    · show ev.time + twoRate g A L n I s.count (component s ev.time) ev.time ev.job *
          I.size ev.job =
        ev.time + twoRate g A L n' I' s'.count (component s' ev.time) ev.time
          (e ⟨ev.job, hj⟩).1 * I'.size (e ⟨ev.job, hj⟩).1
      have hcf := comp_forall2 ⟨hready, hlock, hhist, hnd, hnd', hpend⟩ ev.time
      rw [twoRate_transfer g A L I I' s.count s'.count _ _ ev.time ev.job
        (e ⟨ev.job, hj⟩).1 (forall2_gview hsp hcf) hsz.symm, hsz]
    · exact List.Forall₂.cons hR (comp_forall2 ⟨hready, hlock, hhist, hnd, hnd', hpend⟩ _)
    · intro j h
      show j ∈ s.pending.erase ev.job ↔ (e ⟨j, h⟩).1 ∈ s'.pending.erase (e ⟨ev.job, hj⟩).1
      rw [hnd.mem_erase_iff, hnd'.mem_erase_iff, hpend j h]
      have : (e ⟨j, h⟩).1 = (e ⟨ev.job, hj⟩).1 ↔ j = ev.job := by
        constructor
        · intro hh
          have := e.injective (Subtype.ext hh)
          exact congrArg Subtype.val this
        · intro hh; subst hh; rfl
      rw [ne_eq, ne_eq, this]

theorem sim_run (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hsp : SamePast I I' t e)
    (hsz : ∀ j, 0 ≤ I.size j) {s : State n} {es : List (Event n)}
    (h : Execution (twoRate .residual A L) I s es)
    (m : LeastMachineTrace (twoRate .residual A L) I s es) :
    ∀ {s' : State n'} {es' : List (Event n')},
      Execution (twoRate .residual A L) I' s' es' →
      LeastMachineTrace (twoRate .residual A L) I' s' es' → Corr I I' t e s s' →
      ∀ ev ∈ es, ev.time ≤ t → ∃ ev' ∈ es', Rel I I' t e ev ev' := by
  have hr : ∀ k h t j, 0 ≤ twoRate .residual A L n I k h t j := by
    intro k h t j; unfold twoRate; split_ifs <;> assumption
  induction h with
  | done _ => intro _ _ _ _ _ ev hev; simp at hev
  | @step s ev0 es c rest ih =>
    intro s' es' h' m' hc ev hev ht
    rw [lmt_cons] at m
    have ht0 : ev0.time ≤ t := by
      rcases List.mem_cons.1 hev with rfl | hev
      · exact ht
      · exact (exec_mono hsz hr (Execution.step c rest) ev hev).trans ht
    obtain ⟨ev0', hR, c', lm', hc'⟩ := sim_step .residual A L hsp hc c m.1 ht0
    cases h' with
    | done hd => exact absurd (hd ▸ c'.pending) (by simp)
    | @step _ ev1 es1 c1 rest1 =>
      rw [lmt_cons] at m'
      have := det_unique c1 m'.1 c' lm'
      subst this
      rcases List.mem_cons.1 hev with rfl | hev
      · exact ⟨_, List.mem_cons_self .., hR⟩
      · obtain ⟨ev', hmem, hR'⟩ := ih m.2 rest1 m'.2 hc' ev hev ht
        exact ⟨ev', List.mem_cons_of_mem _ hmem, hR'⟩

end Sim


/-! ### The scheduler -/

noncomputable abbrev RR : LockRule := twoRate .residual (1981/10000) (973/5000)

theorem det_spec {n : ℕ} (I : Instance n) :
    ∃ es, Execution RR I (initial n) es ∧ LeastMachineTrace RR I (initial n) es :=
  det_exec_exists RR I _ (initial n) rfl

noncomputable def detRun {n : ℕ} (I : Instance n) : List (Event n) := (det_spec I).choose

theorem detRun_spec {n : ℕ} (I : Instance n) :
    Execution RR I (initial n) (detRun I) ∧ LeastMachineTrace RR I (initial n) (detRun I) :=
  (det_spec I).choose_spec

noncomputable def sched {n : ℕ} (I : Instance n) : Schedule n where
  start j := (((detRun I).find? (fun ev => decide (ev.job = j))).map Event.time).getD 0
  machine j := (((detRun I).find? (fun ev => decide (ev.job = j))).map Event.machine).getD 0

theorem detRun_nodup {n : ℕ} (I : Instance n) : ((detRun I).map Event.job).Nodup :=
  (exec_perm (detRun_spec I).1).nodup_iff.2 (List.nodup_finRange n)

theorem detRun_cover {n : ℕ} (I : Instance n) (j : Fin n) : ∃ ev ∈ detRun I, ev.job = j := by
  have : j ∈ (detRun I).map Event.job :=
    (exec_perm (detRun_spec I).1).mem_iff.2 (List.mem_finRange j)
  exact List.mem_map.1 this

theorem find_job {n : ℕ} {es : List (Event n)} (hnd : (es.map Event.job).Nodup) {ev : Event n}
    (hev : ev ∈ es) : es.find? (fun x => decide (x.job = ev.job)) = some ev := by
  cases hf : es.find? (fun x => decide (x.job = ev.job)) with
  | none =>
    have := List.find?_eq_none.1 hf ev hev
    simp at this
  | some x =>
    have hx : x ∈ es := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    rw [List.inj_on_of_nodup_map hnd hx hev hp]

theorem sched_realizes {n : ℕ} (I : Instance n) : Realizes (detRun I) (sched I) := by
  intro ev hev
  have := find_job (detRun_nodup I) hev
  refine ⟨?_, ?_⟩ <;> simp [sched, this]

theorem pairwise_two {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · subst h1; exact Or.inl (h.1 b h2)
    · subst h2; exact Or.inr (h.1 a h1)
    · exact pairwise_two h.2 h1 h2 hab

theorem sched_feasible {n : ℕ} (I : Instance n) (hv : Valid I) : Feasible I (sched I) := by
  have hsz : ∀ j, 0 ≤ I.size j := fun j => (hv.2 j).2.le
  have hR := sched_realizes I
  refine ⟨fun i => ?_, fun i j hij hm => ?_⟩
  · obtain ⟨ev, hev, rfl⟩ := detRun_cover I i
    rw [(hR ev hev).1]
    exact exec_legal (detRun_spec I).1 ev hev
  · obtain ⟨ei, hei, rfl⟩ := detRun_cover I i
    obtain ⟨ej, hej, rfl⟩ := detRun_cover I j
    rw [(hR ei hei).2, (hR ej hej).2] at hm
    rw [(hR ei hei).1, (hR ej hej).1]
    have hne : ei ≠ ej := fun h => hij (h ▸ rfl)
    rcases pairwise_two (exec_pairwise hsz (detRun_spec I).1) hei hej hne with h | h
    · exact Or.inl (h hm)
    · exact Or.inr (h hm.symm)

theorem corr_initial {n n' : ℕ} (I : Instance n) (I' : Instance n') (t : ℝ)
    (e : {j // I.release j ≤ t} ≃ {j // I'.release j ≤ t}) :
    Corr I I' t e (initial n) (initial n') := by
  refine ⟨rfl, rfl, List.Forall₂.nil, List.nodup_finRange n, List.nodup_finRange n', ?_⟩
  intro j h
  show j ∈ List.finRange n ↔ (e ⟨j, h⟩).1 ∈ List.finRange n'
  simp

theorem sched_online {n n' : ℕ} (I : Instance n) (I' : Instance n') (t : ℝ)
    (e : {j // I.release j ≤ t} ≃ {j // I'.release j ≤ t}) (hv : Valid I) (_hv' : Valid I')
    (hsp : SamePast I I' t e) (j : {j // I.release j ≤ t}) (hj : (sched I).start j.1 ≤ t) :
    (sched I').start (e j).1 = (sched I).start j.1 ∧
      (sched I').machine (e j).1 = (sched I).machine j.1 := by
  have hsz : ∀ j, 0 ≤ I.size j := fun j => (hv.2 j).2.le
  obtain ⟨ev, hev, hevj⟩ := detRun_cover I j.1
  have hR := sched_realizes I
  have hR' := sched_realizes I'
  rw [← hevj, (hR ev hev).1] at hj ⊢
  rw [(hR ev hev).2]
  obtain ⟨ev', hev', ht, hm, hh, hje⟩ := sim_run (1981/10000) (973/5000) (by norm_num)
    (by norm_num) hsp hsz (detRun_spec I).1 (detRun_spec I).2 (detRun_spec I').1
    (detRun_spec I').2 (corr_initial I I' t e) ev hev hj
  have : e j = e ⟨ev.job, hh⟩ := by congr 1; exact Subtype.ext hevj.symm
  rw [this, hje, (hR' ev' hev').1, (hR' ev' hev').2]
  exact ⟨ht.symm, hm.symm⟩

noncomputable def S : OnlineScheduler where
  run := sched
  feasible := sched_feasible
  online := sched_online

end Makespan3.ResidualOnlineProof

open Makespan3.ResidualOnlineProof in
theorem solution : Makespan3.ResidualOnline := by
  refine ⟨S, ?_, ?_⟩
  · intro n I hv T hoff i
    obtain ⟨ev, hev, rfl⟩ := detRun_cover I i
    have hR := sched_realizes I
    show (sched I).start ev.job + I.size ev.job ≤ 26038/18019 * T
    rw [(hR ev hev).1]
    exact Makespan3.upper.2.2 n I hv T hoff (detRun I) (detRun_spec I).1 ev hev
  · intro n I _
    exact ⟨detRun I, ⟨(detRun_spec I).1, (detRun_spec I).2⟩, sched_realizes I⟩
