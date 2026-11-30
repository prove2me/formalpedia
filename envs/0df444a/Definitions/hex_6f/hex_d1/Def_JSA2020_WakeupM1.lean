-- Prove2me | Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
-- name    : JSA2020_WakeupM1
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-28T12:12:45.177669+00:00
-- url     : https://prove2.me/theorems/6fd1b282-7b16-500e-8031-b34a7571bc1f
-- title:
--   Wakeup/need-resched consistency invariant, lift/proj, guard, 9-state reachable list, and reduced products without S17 / G06
-- statement:
--   Shared interfaces for the six Milestone 1 sub-milestones of the ISORC 2019 / JSA 2020 wakeup synchronization formalization. Defines the consistency invariant $s = \phi(p,i)$ (the $S_{02}$ phase equals the number of disabled wakeup controls), the lift/proj state mappings between the nine control pairs and the 27 product states, the notification guard $p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ}$, the reachable-state and executable-trace predicates, the explicit list of the nine reachable product states, and the two reduced products $G_{06} \parallel S_{02}$ and $S_{17} \parallel S_{02}$ over the same 10-event alphabet, used for the component-necessity counterexamples.
-- source:
--   ISORC 2019 Figs. 10-12 / JSA 2020 Figs. 17-19 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/Definitions/Def_JSA2020_SyncModel.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel

/-! Shared wakeup/need-resched interfaces for Milestone 1 of the ISORC 2019 / JSA 2020
thread-synchronization formalization:
- disabled-control count, consistency invariant (`wakeupConsistent`), lift/proj state
  mappings, the notification guard, reachability and executable-trace predicates,
- the explicit list of the nine reachable product states,
- the two reduced products `G06 || S02` and `S17 || S02` over the same 10-event alphabet,
  used for the component-necessity counterexamples (ISORC Figs. 10-12 / JSA Figs. 17-19). -/

namespace JSA2020

open RamadgeWonham.Shared CassandrasLafortune

/-- Number of disabled wakeup controls: preemption off and/or IRQs masked/handling. -/
def wakeupDisabledCount (q : WakeupControls) : Nat :=
  (if q.1 ≠ .enabled then 1 else 0) + (if q.2 ≠ .noIRQ then 1 else 0)

theorem wakeupPhaseOf_eq_disabledCount (q : WakeupControls) :
    wakeupPhaseOf q = match wakeupDisabledCount q with
      | 0 => .enabled
      | 1 => .oneDisabled
      | _ => .disabled := by
  rcases q with ⟨p, i⟩
  cases p <;> cases i <;> rfl
/-- Consistency invariant: the S02 phase equals the number of disabled controls. -/
def wakeupConsistent (q : WakeupControls × Phase) : Prop :=
  q.2 = wakeupPhaseOf q.1

def wakeupLift (q : WakeupControls) : WakeupControls × Phase := withWakeupPhase q

def wakeupProj (q : WakeupControls × Phase) : WakeupControls := q.1

theorem wakeupProj_lift (q : WakeupControls) : wakeupProj (wakeupLift q) = q := rfl

theorem wakeupLift_proj_of_consistent {q : WakeupControls × Phase}
    (h : wakeupConsistent q) : wakeupLift (wakeupProj q) = q := by
  rcases q with ⟨c, s⟩
  simp only [wakeupLift, wakeupProj, withWakeupPhase, wakeupConsistent] at h ⊢
  exact congrArg (Prod.mk c) h.symm

theorem wakeupConsistent_lift (q : WakeupControls) : wakeupConsistent (wakeupLift q) := rfl

/-- Guard for wakeup/need-resched notifications: preemption off and IRQs off/handling. -/
def wakeupGuard (q : WakeupControls) : Prop :=
  q.1 ≠ .enabled ∧ q.2 ≠ .noIRQ

instance wakeupGuardDecidable (q : WakeupControls) : Decidable (wakeupGuard q) :=
  inferInstanceAs (Decidable (_ ∧ _))
/-- Reachability in the full wakeup product. -/
def wakeupReachable (q : WakeupControls × Phase) : Prop :=
  ∃ w, wakeupProduct.run w = some q

/-- Executable trace in the full wakeup product. -/
def wakeupExec (w : List WakeupSpecEvent) : Prop :=
  w ∈ wakeupProduct.L

instance (w : List WakeupSpecEvent) : Decidable (wakeupExec w) :=
  inferInstanceAs (Decidable ((wakeupProduct.run w).isSome = true))

/-- Executable trace in the guarded wakeup monitor. -/
def wakeupGuardedExec (w : List WakeupSpecEvent) : Prop :=
  w ∈ wakeupGuarded.L

instance (w : List WakeupSpecEvent) : Decidable (wakeupGuardedExec w) :=
  inferInstanceAs (Decidable ((wakeupGuarded.run w).isSome = true))

/-- The nine consistent wakeup product states. -/
def wakeupReachableList : List (WakeupControls × Phase) :=
  [ ((PreemptState.enabled, IRQState.noIRQ), Phase.enabled)
  , ((PreemptState.enabled, IRQState.masked), Phase.oneDisabled)
  , ((PreemptState.enabled, IRQState.handling), Phase.oneDisabled)
  , ((PreemptState.disabled, IRQState.noIRQ), Phase.oneDisabled)
  , ((PreemptState.disabled, IRQState.masked), Phase.disabled)
  , ((PreemptState.disabled, IRQState.handling), Phase.disabled)
  , ((PreemptState.scheduling, IRQState.noIRQ), Phase.oneDisabled)
  , ((PreemptState.scheduling, IRQState.masked), Phase.disabled)
  , ((PreemptState.scheduling, IRQState.handling), Phase.disabled) ]

theorem wakeupReachableList_length : wakeupReachableList.length = 9 := rfl

/-- Reduced wakeup product without `S17`: `G06 || S02` over the same 10-event alphabet. -/
def wakeupWithoutS17 : Generator WakeupSpecEvent where
  Q := PreemptState × Phase
  q0 := (.enabled, .enabled)
  Qm := {(.enabled, .enabled)}
  δ e q := do
    let p ← match e with
      | .preempt a => g06.δ a q.1
      | .irq _ | .notify _ => some q.1
    let phase ← s02.δ e q.2
    pure (p, phase)

/-- Reduced wakeup product without `G06`: `S17 || S02` over the same 10-event alphabet. -/
def wakeupWithoutG06 : Generator WakeupSpecEvent where
  Q := IRQState × Phase
  q0 := (.noIRQ, .enabled)
  Qm := {(.noIRQ, .enabled)}
  δ e q := do
    let i ← match e with
      | .irq a => s17.δ a q.1
      | .preempt _ | .notify _ => some q.1
    let phase ← s02.δ e q.2
    pure (i, phase)

def wakeupExecWithoutS17 (w : List WakeupSpecEvent) : Prop := w ∈ wakeupWithoutS17.L

instance (w : List WakeupSpecEvent) : Decidable (wakeupExecWithoutS17 w) :=
  inferInstanceAs (Decidable ((wakeupWithoutS17.run w).isSome = true))

def wakeupExecWithoutG06 (w : List WakeupSpecEvent) : Prop := w ∈ wakeupWithoutG06.L

instance (w : List WakeupSpecEvent) : Decidable (wakeupExecWithoutG06 w) :=
  inferInstanceAs (Decidable ((wakeupWithoutG06.run w).isSome = true))


