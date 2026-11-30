-- Prove2me | solution 1 for PvsNP.PortStreamReplay.run_of_live_cell_handoffs
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:32:25.600798+00:00
-- url     : https://prove2.me/submissions/f83a5d77-a49f-471f-83d3-f7dde5a3e277

import Lean.Elab.Tactic.Omega
import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

set_option autoImplicit false

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

namespace PvsNP
universe u v

private def handoffTape {Cell : Type u} {Symbol : Type v} (scope : Nat → Cell → Bool)
    (exit : Nat → Cell → Symbol) (initial : Cell → Symbol) : Nat → Cell → Symbol
  | 0 => initial
  | i + 1 => fun p => if scope i p = true then exit i p else handoffTape scope exit initial i p

private theorem handoffTape_matches {Cell : Type u} {Symbol : Type v} (scope : Nat → Cell → Bool)
    (exit : Nat → Cell → Symbol) (initial : Cell → Symbol) (p : Cell) (i : Nat) (target : Symbol)
    (first : (∀ k < i, scope k p = false) → initial p = target)
    (previous : ∀ k < i, scope k p = true →
      (∀ j, k < j → j < i → scope j p = false) → exit k p = target) :
    handoffTape scope exit initial i p = target := by
  induction i with
  | zero =>
    exact first (fun k before => False.elim (Nat.not_lt_zero k before))
  | succ i ih =>
    cases mark : scope i p with
    | false =>
      simp only [handoffTape, mark, Bool.false_eq_true, if_false]
      apply ih
      · intro earlier
        apply first
        intro k bound
        by_cases same : k = i
        · simpa only [same] using mark
        · exact earlier k (by omega)
      · intro k earlier owned skipped
        apply previous k (by omega) owned
        intro j after before
        by_cases same : j = i
        · simpa only [same] using mark
        · exact skipped j after (by omega)
    | true =>
      simp only [handoffTape, mark, if_true]
      exact previous i (by omega) mark (fun j after before => by omega)

/-- Local tape operations can be assembled using the initial value at the
first touch of a cell and the previous exit value at each later touch. A
cell may skip arbitrarily many operations between two of its touches. -/
private theorem replay_with_live_cell_handoffs {Cell : Type u} {Symbol : Type v} (horizon : Nat)
    (scope : Nat → Cell → Bool) (entry exit : Nat → Cell → Symbol) (initial : Cell → Symbol)
    (step : Nat → (Cell → Symbol) → (Cell → Symbol))
    (first : ∀ i < horizon, ∀ p, scope i p = true →
      (∀ k < i, scope k p = false) → initial p = entry i p)
    (handoff : ∀ i < horizon, ∀ k < i, ∀ p, scope k p = true → scope i p = true →
      (∀ j, k < j → j < i → scope j p = false) → exit k p = entry i p)
    (localStep : ∀ i < horizon, ∀ tape : Cell → Symbol,
      (∀ p, scope i p = true → tape p = entry i p) → ∀ p,
        step i tape p = if scope i p = true then exit i p else tape p) :
    ∃ tape : Nat → Cell → Symbol, tape 0 = initial ∧
      ∀ i < horizon, tape (i + 1) = step i (tape i) ∧
        ∀ p, scope i p = true → tape i p = entry i p := by
  let tape := handoffTape scope exit initial
  refine ⟨tape, rfl, fun i bound => ?_⟩
  have aligned (p : Cell) (mark : scope i p = true) : tape i p = entry i p :=
    handoffTape_matches scope exit initial p i (entry i p)
      (first i bound p mark)
      (fun k before owned => handoff i bound k before p owned mark)
  refine ⟨?_, aligned⟩
  funext p
  exact (localStep i bound (tape i) aligned p).symm

end PvsNP

namespace PvsNP.PortStreamReplay
open WorkBoundarySplice
variable {Port Read Q Γ : Type} [DecidableEq Port]

variable {M : Program Port Read Q Γ} {mask : ℤ → Bool} {owner : Bool}
  {word hybrid : Word Port Read}

theorem merge_tick {a b : Cursor Port Q Γ} {scanned : Option (Port × ℕ)}
    (here : mask a.work.head = owner) (event : tick M word a = some (b, scanned))
    (agree : ∀ e ∈ scanned.toList, word e.1 e.2 = hybrid e.1 e.2)
    (outside : Cursor Port Q Γ) :
    tick M hybrid (merge mask owner a outside) = some (merge mask owner b outside, scanned) := by
  cases cmd : M a.work.state (a.work.tape a.work.head) with
  | localStep q value d =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
      obtain ⟨rfl, rfl⟩ := event
      simp only [merge, tick, here, if_true, cmd, Option.some.injEq, Prod.mk.injEq,
        and_true, Cursor.mk.injEq, Config.mk.injEq, true_and]
      funext z
      by_cases same : z = a.work.head
      · subst z
        simp [write, here]
      · simp [write, same]
  | read p next =>
      simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
      obtain ⟨rfl, rfl⟩ := event
      have input := agree (p, a.next p) (by simp)
      simp [merge, tick, here, cmd, input]
  | halt => simp [tick, cmd] at event

theorem Segment.replay {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads)
    (agree : ∀ e ∈ reads, word e.1 e.2 = hybrid e.1 e.2) (outside : Cursor Port Q Γ) :
    Segment M hybrid mask owner (merge mask owner a outside) (merge mask owner b outside) reads := by
  induction run with
  | refl => exact .refl _
  | next here first _ ih =>
      exact .next here (merge_tick here first (fun e he => agree e (List.mem_append_left _ he)) outside)
        (ih (fun e he => agree e (List.mem_append_right _ he)))

theorem Segment.port_bounds {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads) :
    (∀ p, a.next p ≤ b.next p) ∧
      ∀ e ∈ reads, a.next e.1 ≤ e.2 ∧ e.2 < b.next e.1 := by
  induction run with
  | refl => simp
  | @next a mid b scanned more _ event _ ih =>
      cases cmd : M a.work.state (a.work.tape a.work.head) with
      | localStep q value d =>
          simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
          obtain ⟨rfl, rfl⟩ := event
          simpa using ih
      | read p next =>
          simp only [tick, cmd, Option.some.injEq, Prod.mk.injEq] at event
          obtain ⟨rfl, rfl⟩ := event
          have mono (port : Port) : a.next port ≤ (Function.update a.next p (a.next p + 1)) port := by
            by_cases same : port = p
            · subst port
              simp
            · simp [Function.update_of_ne same]
          refine ⟨fun port => (mono port).trans (ih.1 port), ?_⟩
          intro e he
          simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨le_rfl, by simpa using ih.1 p⟩
          · have hit := ih.2 e he
            exact ⟨(mono e.1).trans hit.1, hit.2⟩
      | halt => simp [tick, cmd] at event

theorem Segment.toRun {a b : Cursor Port Q Γ} {reads : List (Port × ℕ)}
    (run : Segment M word mask owner a b reads) : Run M word a b := by
  induction run with
  | refl => exact .refl
  | next _ event _ ih => exact (Relation.ReflTransGen.single ⟨_, event⟩).trans ih

end PvsNP.PortStreamReplay

theorem solution {Port Read Q Γ : Type}
    [DecidableEq Port] (M : Program Port Read Q Γ) (horizon : ℕ)
    (scope : ℕ → ℤ → Bool) (stamp : ℕ → Stamp Port Q)
    (entry exit : ℕ → Cursor Port Q Γ) (initial : ℤ → Γ)
    (source : ℕ → Word Port Read) (target : Word Port Read)
    (entryStamp : ∀ i < horizon, (entry i).stamp = stamp i)
    (exitStamp : ∀ i < horizon, (exit i).stamp = stamp (i + 1))
    (visits : ∀ i < horizon, ∃ reads, Segment M (source i) (scope i) true (entry i) (exit i) reads)
    (agree : ∀ i < horizon, ∀ port j, (stamp i).next port ≤ j → j < (stamp (i + 1)).next port →
      source i port j = target port j)
    (first : ∀ i < horizon, ∀ p, scope i p = true →
      (∀ k < i, scope k p = false) → initial p = (entry i).work.tape p)
    (handoff : ∀ i < horizon, ∀ k < i, ∀ p, scope k p = true → scope i p = true →
      (∀ j, k < j → j < i → scope j p = false) → (exit k).work.tape p = (entry i).work.tape p) :
    ∃ finalTape : ℤ → Γ,
      Run M target ⟨⟨(stamp 0).control, (stamp 0).head, initial⟩, (stamp 0).next⟩
        ⟨⟨(stamp horizon).control, (stamp horizon).head, finalTape⟩, (stamp horizon).next⟩ := by
  let update (i : ℕ) (tape : ℤ → Γ) (p : ℤ) :=
    if scope i p = true then (exit i).work.tape p else tape p
  obtain ⟨tape, origin, trace⟩ := replay_with_live_cell_handoffs horizon scope
    (fun i => (entry i).work.tape) (fun i => (exit i).work.tape) initial update first handoff
    (fun _ _ _ _ _ => rfl)
  let cursor (i : ℕ) : Cursor Port Q Γ :=
    ⟨⟨(stamp i).control, (stamp i).head, tape i⟩, (stamp i).next⟩
  have mergeAt (mask : ℤ → Bool) (orig donor : Cursor Port Q Γ) (i : ℕ)
      (sameStamp : donor.stamp = stamp i)
      (inside : ∀ p, mask p = true → donor.work.tape p = tape i p)
      (outside : ∀ p, mask p = false → orig.work.tape p = tape i p) :
      merge mask true donor orig = cursor i := by
    have control := congrArg Stamp.control sameStamp
    have head := congrArg Stamp.head sameStamp
    have next := congrArg Stamp.next sameStamp
    simp only [Cursor.stamp] at control head next
    simp only [merge, cursor, Cursor.mk.injEq, Config.mk.injEq, control, head, next,
      true_and, and_true]
    funext p
    cases mark : mask p with
    | false => simpa [mark] using outside p mark
    | true => simpa [mark] using inside p mark
  have runStep (i : ℕ) (bound : i < horizon) : Run M target (cursor i) (cursor (i + 1)) := by
    obtain ⟨reads, segment⟩ := visits i bound
    have input (e : Port × ℕ) (member : e ∈ reads) : source i e.1 e.2 = target e.1 e.2 := by
      have range := segment.port_bounds.2 e member
      have low := congrArg (fun s : Stamp Port Q => s.next e.1) (entryStamp i bound)
      have high := congrArg (fun s : Stamp Port Q => s.next e.1) (exitStamp i bound)
      exact agree i bound e.1 e.2 (low ▸ range.1) (high ▸ range.2)
    have start := mergeAt (scope i) (cursor i) (entry i) i (entryStamp i bound)
      (fun p mark => (trace i bound).2 p mark |>.symm) (fun _ _ => rfl)
    have finish := mergeAt (scope i) (cursor i) (exit i) (i + 1) (exitStamp i bound)
      (fun p mark => by simp [(trace i bound).1, update, mark])
      (fun p mark => by simp [cursor, (trace i bound).1, update, mark])
    simpa only [start, finish] using (segment.replay input (cursor i)).toRun
  have whole (i : ℕ) (bound : i ≤ horizon) : Run M target (cursor 0) (cursor i) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      exact (ih (Nat.le_of_succ_le bound)).trans (runStep i (Nat.lt_of_succ_le bound))
  exact ⟨tape horizon, by simpa only [cursor, origin] using whole horizon (Nat.le_refl _)⟩
