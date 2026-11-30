-- Prove2me | solution 1 for EWILI2018.publishedThreadModel_languages_and_reachability
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:07:23.110056+00:00
-- url     : https://prove2.me/submissions/ecad8383-3e9e-49e4-8335-c11e85650adc

import Definitions.hex_df.hex_5f.Def_EWILI2018_SchedulerSpec

set_option autoImplicit false


namespace CassandrasLafortune

open RamadgeWonham.Shared

variable {α A B C : Type}

private theorem fold_none (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Execute the first event, then continue from its successor if it exists. -/
theorem runFrom_cons (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind (fun r ↦ G.runFrom r w) := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases h : G.δ a q with
  | none => exact fold_none G w
  | some r => rfl

end CassandrasLafortune


namespace EWILI2018
open CassandrasLafortune RamadgeWonham.Shared

private theorem local_cons {α : Type} (H : Generator α) (f : KernelEvent → Option α)
    (q : H.Q) (e : KernelEvent) (w : List KernelEvent) :
    H.runFrom q ((e :: w).filterMap f) =
      (localStep H q (f e)).bind (fun u ↦ H.runFrom u (w.filterMap f)) := by
  cases hf : f e <;> simp [hf, localStep, runFrom_cons]

private theorem publishedThreadModel_runFrom_iff (w : List KernelEvent) (p q : ThreadModelState) :
    publishedThreadModel.runFrom p w = some q ↔
      needReschedGen.runFrom p.1 (w.filterMap needReschedView) = some q.1 ∧
      sleepRunGen.runFrom p.2.1 (w.filterMap sleepRunView) = some q.2.1 ∧
      schedContextGen.runFrom p.2.2.1 (w.filterMap schedContextView) = some q.2.2.1 ∧
      schedulerSpec.runFrom p.2.2.2 (w.filterMap schedulerSpecView) = some q.2.2.2 := by
  induction w generalizing p with
  | nil =>
    rcases p with ⟨p1, p2, p3, p4⟩
    rcases q with ⟨q1, q2, q3, q4⟩
    change some (p1, p2, p3, p4) = some (q1, q2, q3, q4) ↔
      some p1 = some q1 ∧ some p2 = some q2 ∧ some p3 = some q3 ∧ some p4 = some q4
    simp
  | cons e rest ih =>
    erw [runFrom_cons publishedThreadModel p e rest,
      local_cons needReschedGen needReschedView p.1 e rest,
      local_cons sleepRunGen sleepRunView p.2.1 e rest,
      local_cons schedContextGen schedContextView p.2.2.1 e rest,
      local_cons schedulerSpec schedulerSpecView p.2.2.2 e rest]
    change ((do
      let n ← localStep needReschedGen p.1 (needReschedView e)
      let sr ← localStep sleepRunGen p.2.1 (sleepRunView e)
      let sc ← localStep schedContextGen p.2.2.1 (schedContextView e)
      let sp ← localStep schedulerSpec p.2.2.2 (schedulerSpecView e)
      pure (n, sr, sc, sp)) : Option ThreadModelState).bind _ = _ ↔ _
    cases localStep needReschedGen p.1 (needReschedView e) <;>
      cases localStep sleepRunGen p.2.1 (sleepRunView e) <;>
      cases localStep schedContextGen p.2.2.1 (schedContextView e) <;>
      cases localStep schedulerSpec p.2.2.2 (schedulerSpecView e) <;>
      first | exact ih _ | simp [Option.bind]

private def reachInvBool (q : ThreadModelState) : Bool :=
  match q.2.1, q.2.2.2 with
  | .runnable, .sleepable => false
  | .runnable, .preemptionSleepable => false
  | .runnable, .suspending => false
  | .sleepable, .preemptionToRunnable => false
  | _, _ => true

private theorem reachInvBool_iff (q : ThreadModelState) :
    reachInvBool q = true ↔
      (q.2.1 = .runnable →
        q.2.2.2 ≠ .sleepable ∧ q.2.2.2 ≠ .preemptionSleepable ∧ q.2.2.2 ≠ .suspending) ∧
      (q.2.1 = .sleepable → q.2.2.2 ≠ .preemptionToRunnable) := by
  rcases q with ⟨⟨⟩, qs, qc, qp⟩
  cases qs <;> cases qc <;> cases qp <;> decide

private theorem reachInv_step_bool :
    ∀ (e : KernelEvent) (p : ThreadModelState),
      (!reachInvBool p || ((publishedThreadModel.δ e p).map reachInvBool).getD true) = true := by
  intro e ⟨⟨⟩, ps, pc, pp⟩
  cases e <;> cases ps <;> cases pc <;> cases pp <;> rfl

private theorem reachInv_step (e : KernelEvent) (p q : ThreadModelState)
    (hp : reachInvBool p = true) (hstep : publishedThreadModel.δ e p = some q) :
    reachInvBool q = true := by
  have h := reachInv_step_bool e p
  rw [hp, hstep] at h
  exact h

private theorem reachInv_runFrom (w : List KernelEvent) (p q : ThreadModelState)
    (hp : reachInvBool p = true) (hrun : publishedThreadModel.runFrom p w = some q) :
    reachInvBool q = true := by
  induction w generalizing p with
  | nil =>
    have hpq : p = q := Option.some.inj hrun
    exact hpq ▸ hp
  | cons e rest ih =>
    erw [runFrom_cons publishedThreadModel p e rest] at hrun
    obtain ⟨u, hstep, htail⟩ := Option.bind_eq_some_iff.mp hrun
    exact ih u (reachInv_step e p u hp hstep) htail

private theorem reach_witness (q : ThreadModelState) (hq : reachInvBool q = true) :
    ∃ w : List KernelEvent, publishedThreadModel.run w = some q := by
  rcases q with ⟨⟨⟩, qs, qc, qp⟩
  cases qs <;> cases qc <;> cases qp
  · exact ⟨[], rfl⟩
  · exact ⟨[.schedSwitchIn], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable], rfl⟩
  · exact ⟨[.schedSwitchIn, .schedNeedResched], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit], rfl⟩
  · exact ⟨[.scheduleEntry], rfl⟩
  · exact ⟨[.scheduleEntry, .schedSwitchIn], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable], rfl⟩
  · exact ⟨[.scheduleEntry, .schedSwitchIn, .schedNeedResched], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry], rfl⟩
  · exact ⟨[.schedWaking], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
  · cases hq

/-- Sections 3 and 4.2: component-wise run projection, reachability of every state in Figure 4,
and exact characterization of the 20 reachable states in the 4-automaton product. -/
theorem _root_.solution :
    (∀ (w : List KernelEvent) (q : ThreadModelState),
      publishedThreadModel.run w = some q ↔
        needReschedGen.run (w.filterMap needReschedView) = some q.1 ∧
        sleepRunGen.run (w.filterMap sleepRunView) = some q.2.1 ∧
        schedContextGen.run (w.filterMap schedContextView) = some q.2.2.1 ∧
        schedulerSpec.run (w.filterMap schedulerSpecView) = some q.2.2.2) ∧
    (∀ qp : SchedulerSpecState, ∃ u : List SchedulerSpecEvent, schedulerSpec.run u = some qp) ∧
    (∀ q : ThreadModelState,
      (∃ w : List KernelEvent, publishedThreadModel.run w = some q) ↔
        (q.2.1 = .runnable →
          q.2.2.2 ≠ .sleepable ∧ q.2.2.2 ≠ .preemptionSleepable ∧ q.2.2.2 ≠ .suspending) ∧
        (q.2.1 = .sleepable → q.2.2.2 ≠ .preemptionToRunnable)) := by
  refine ⟨fun w q ↦ publishedThreadModel_runFrom_iff w publishedThreadModel.q0 q, ?_, ?_⟩
  · intro qp
    cases qp
    · exact ⟨[], rfl⟩
    · exact ⟨[.schedSwitchIn], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedNeedResched], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .scheduleEntry], rfl⟩
  · intro q
    rw [← reachInvBool_iff q]
    constructor
    · rintro ⟨w, hw⟩
      exact reachInv_runFrom w publishedThreadModel.q0 q rfl hw
    · exact reach_witness q

end EWILI2018
