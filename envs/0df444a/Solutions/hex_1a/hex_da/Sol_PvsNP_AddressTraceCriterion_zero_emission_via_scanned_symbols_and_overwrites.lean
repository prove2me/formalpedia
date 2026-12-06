-- Prove2me | solution 1 for PvsNP.AddressTraceCriterion.zero_emission_via_scanned_symbols_and_overwrites
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T05:12:54.852006+00:00
-- url     : https://prove2.me/submissions/93b92318-2d7a-4130-8e23-27d806d6ae65

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal


namespace PvsNP.TapeSummary
open Turing.MultiTapeTM.Universal

/-- The diagonal only tests whether the emitted word is exactly [1]. -/
inductive OutputMark where
  | empty
  | one
  | other
  deriving DecidableEq

/-- Append a possibly absent emitted symbol to the output summary. -/
def OutputMark.emit (mark : OutputMark) : Option ℕ → OutputMark
  | none => mark
  | some a => if mark = .empty ∧ a = 1 then .one else .other

def markOutput : List ℕ → OutputMark
  | [] => .empty
  | [a] => if a = 1 then .one else .other
  | _ :: _ :: _ => .other

theorem emit_markOutput (xs : List ℕ) (a : Option ℕ) :
    (markOutput xs).emit a = markOutput (xs ++ a.toList) := by
  cases a with
  | none => simp [OutputMark.emit]
  | some a =>
    match xs with
    | [] => simp [markOutput, OutputMark.emit]
    | x :: [] =>
      by_cases hx : x = 1 <;> simp [markOutput, OutputMark.emit, hx]
    | x :: y :: xs => simp [markOutput, OutputMark.emit]

theorem markOutput_one_iff (xs : List ℕ) : markOutput xs = .one ↔ xs = [1] := by
  match xs with
  | [] => simp [markOutput]
  | x :: [] => by_cases hx : x = 1 <;> simp [markOutput, hx]
  | x :: y :: xs => simp [markOutput]

/-- Track the exact work configuration and a three-valued output summary. -/
def advance (d : Desc) (x : List ℕ) (c : SCfg × OutputMark) : SCfg × OutputMark :=
  let s := step d x c.1
  (s.1, c.2.emit s.2)

def summarize (c : SCfg × List ℕ) : SCfg × OutputMark := (c.1, markOutput c.2)

theorem summarize_stepOut (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) :
    summarize (stepOut d x c) = advance d x (summarize c) := by
  simp [summarize, stepOut, advance, emit_markOutput]

theorem summarize_iterate (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) (t : ℕ) :
    summarize ((stepOut d x)^[t] c) = (advance d x)^[t] (summarize c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', summarize_stepOut, ih, Function.iterate_succ_apply']

theorem simulate_match_iff (d : Desc) (x : List ℕ) (t : ℕ) :
    simulate d x t = ([1], true) ↔
      let c := (advance d x)^[t] (init d, OutputMark.empty)
      c.2 = .one ∧ c.1.state.isNone = true := by
  let c := (stepOut d x)^[t] (init d, [])
  change (c.2, c.1.state.isNone) = ([1], true) ↔ _
  have h : summarize c = (advance d x)^[t] (init d, OutputMark.empty) :=
    summarize_iterate d x _ _
  rw [← h]
  simp only [Prod.mk.injEq, summarize, markOutput_one_iff]

end PvsNP.TapeSummary

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal
abbrev TapeAction := Option (Option ℕ) × SignType
private def blankTape : Tape := ⟨0, [], []⟩

def tapeAt (ts : List Tape) (i : ℕ) : Tape := ts[i]?.getD blankTape

def actAt (as : List TapeAction) (i : ℕ) : TapeAction := as[i]?.getD (none, .zero)

theorem applyTapes_length (ts : List Tape) (as : List TapeAction) :
    (applyTapes ts as).length = ts.length := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts ih =>
    cases as with
    | nil => rfl
    | cons a as => simp [applyTapes, ih]

theorem tapeAt_applyTapes (ts : List Tape) (as : List TapeAction) (i : ℕ)
    (hi : i < ts.length) :
    tapeAt (applyTapes ts as) i = (tapeAt ts i).apply (actAt as i) := by
  induction i generalizing ts as with
  | zero =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as => rfl
  | succ i ih =>
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      cases as with
      | nil => rfl
      | cons a as =>
        exact ih ts as (Nat.lt_of_succ_lt_succ hi)

theorem work_read_list {n : ℕ} (ts : List Tape) (h : ts.length = n) :
    List.ofFn (fun i : Fin n => (tapeAt ts i.val).read) = ts.map Tape.read := by
  subst n
  have hl : List.ofFn (fun i : Fin ts.length => tapeAt ts i.val) = ts := by
    have hfun : (fun i : Fin ts.length => tapeAt ts i.val) = fun i => ts[i.val]'i.isLt := by
      funext i
      simp [tapeAt]
    rw [hfun]
    exact List.ofFn_getElem
  exact (List.map_ofFn (g := Tape.read)).symm.trans (congrArg (List.map Tape.read) hl)

/-- A missing row halts without altering input position, work tapes or
output. An already halted state also stutters. -/
private def stopAct : Act := ⟨.zero, [], none, none⟩

def selectAct (d : Desc) (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) : Act :=
  match state with
  | none => stopAct
  | some q =>
    match d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none => stopAct
    | some row => row.2

theorem step_eq_selectAct (d : Desc) (x : List ℕ) (c : SCfg) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    step d x c = (a.apply x c, a.output) := by
  obtain ⟨st, ip, ts⟩ := c
  cases st with
  | none =>
    cases ts <;> rfl
  | some q =>
    change (match d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
      | none => (SCfg.mk none ip ts, none)
      | some row => (row.2.apply x ⟨some q, ip, ts⟩, row.2.output)) = _
    unfold selectAct
    dsimp only
    cases h : d.table.find? (·.1 = ⟨q, inputSymbol x ip, ts.map Tape.read⟩) with
    | none => cases ts <;> rfl
    | some row => rfl

end PvsNP.DescStackMicrosteps

namespace PvsNP.InputSafety
open Turing.MultiTapeTM.Universal PvsNP.TapeSummary PvsNP.DescStackMicrosteps
private theorem advance_work_length (d : Desc) (x : List ℕ) (c : SCfg × OutputMark) :
    (advance d x c).1.workTapes.length = c.1.workTapes.length := by
  unfold advance
  rw [step_eq_selectAct]
  exact applyTapes_length _ _
abbrev nativeRun (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × OutputMark :=
  (advance d x)^[t] (init d,.empty)

theorem nativeRun_tapes (d : Desc) (x : List ℕ) (t : ℕ) :
    (nativeRun d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [nativeRun,init]
  | succ t ih =>
    unfold nativeRun
    rw [Function.iterate_succ_apply',advance_work_length]
    exact ih

end PvsNP.InputSafety

namespace PvsNP.AddressTapeReplay

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.TapeSummary

/-- The infinite blank-extended contents of the zipper, at a signed absolute address. -/
def cell (t : Tape) (p : ℤ) : Option ℕ :=
  if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
  else t.left[(t.head - p - 1).toNat]?.getD none

@[simp] theorem cell_right (t : Tape) (i : ℕ) :
    cell t (t.head + i) = t.right[i]?.getD none := by
  have h : t.head ≤ t.head + (i : ℤ) := by omega
  have h' : (t.head + (i : ℤ) - t.head).toNat = i := by omega
  rw [cell, if_pos h, h']

@[simp] theorem cell_left (t : Tape) (i : ℕ) :
    cell t (t.head - (i : ℤ) - 1) = t.left[i]?.getD none := by
  have h : ¬ t.head ≤ t.head - (i : ℤ) - 1 := by omega
  have h' : (t.head - (t.head - (i : ℤ) - 1) - 1).toNat = i := by omega
  rw [cell, if_neg h, h']

theorem read_eq_cell (t : Tape) : t.read = cell t t.head := by
  cases h : t.right <;> simp [cell, Tape.read, h]

private theorem lookup_tail (l : List (Option ℕ)) (i : ℕ) :
    l.tail[i]?.getD none = l[i+1]?.getD none := by
  cases l <;> simp

private theorem lookup_head (l : List (Option ℕ)) :
    l[0]?.getD none = l.headD none := by
  cases l <;> rfl

private theorem coordinates (h p : ℤ) :
    (∃ i : ℕ, p = h + (i : ℤ)) ∨ (∃ i : ℕ, p = h - (i : ℤ) - 1) := by
  by_cases side : h ≤ p
  · exact Or.inl ⟨(p-h).toNat, by omega⟩
  · exact Or.inr ⟨(h-p-1).toNat, by omega⟩

/-- Moving the head changes the zipper representation but preserves the entire
blank-extended tape, including at the newly exposed edges. -/
theorem cell_move (t : Tape) (m : SignType) (p : ℤ) :
    cell (t.move m) p = cell t p := by
  cases m with
  | zero => rfl
  | pos =>
    rcases coordinates (t.head+1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have p' : t.head + 1 + (i : ℤ) = t.head + ((i+1 : ℕ) : ℤ) := by omega
      calc
        cell (t.move .pos) (t.head + 1 + i) = t.right.tail[i]?.getD none :=
          cell_right (t.move .pos) i
        _ = t.right[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head + 1 + i) := by rw [p',cell_right]
    · cases i with
      | zero =>
        have p' : t.head + 1 - (↑(0 : ℕ) : ℤ) - 1 = t.head := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) = t.read :=
            cell_left (t.move .pos) 0
          _ = cell t (t.head + 1 - (↑(0 : ℕ) : ℤ) - 1) := by rw [p',read_eq_cell]
      | succ i =>
        have p' : t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1 = t.head - i - 1 := by omega
        calc
          cell (t.move .pos) (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) =
              t.left[i]?.getD none := cell_left (t.move .pos) (i+1)
          _ = cell t (t.head + 1 - (↑(i+1 : ℕ) : ℤ) - 1) := by rw [p',cell_left]
  | neg =>
    rcases coordinates (t.head-1) p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · cases i with
      | zero =>
        have p' : t.head - 1 + (↑(0 : ℕ) : ℤ) = t.head - (↑(0 : ℕ) : ℤ) - 1 := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(0 : ℕ) : ℤ)) = t.left.headD none :=
            cell_right (t.move .neg) 0
          _ = cell t (t.head - 1 + (↑(0 : ℕ) : ℤ)) := by rw [p', cell_left,lookup_head]
      | succ i =>
        have p' : t.head - 1 + (↑(i+1 : ℕ) : ℤ) = t.head + i := by omega
        calc
          cell (t.move .neg) (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) =
              t.right[i]?.getD none := cell_right (t.move .neg) (i+1)
          _ = cell t (t.head - 1 + (↑(i+1 : ℕ) : ℤ)) := by rw [p',cell_right]
    · have p' : t.head - 1 - (i : ℤ) - 1 = t.head - (↑(i+1 : ℕ) : ℤ) - 1 := by omega
      calc
        cell (t.move .neg) (t.head - 1 - (i : ℤ) - 1) = t.left.tail[i]?.getD none :=
          cell_left (t.move .neg) i
        _ = t.left[i+1]?.getD none := lookup_tail _ _
        _ = cell t (t.head - 1 - (i : ℤ) - 1) := by rw [p',cell_left]

theorem cell_write (t : Tape) (v : Option ℕ) (p : ℤ) :
    cell (t.write v) p = if p = t.head then v else cell t p := by
  rcases coordinates t.head p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases i with
    | zero =>
      have h : t.head + (↑(0 : ℕ) : ℤ) = t.head := by omega
      rw [if_pos h]
      exact cell_right (t.write v) 0
    | succ i =>
      have h : t.head + (↑(i+1 : ℕ) : ℤ) ≠ t.head := by omega
      rw [if_neg h, cell_right]
      calc
        cell (t.write v) (t.head + (↑(i+1 : ℕ) : ℤ)) = t.right.tail[i]?.getD none :=
          cell_right (t.write v) (i+1)
        _ = _ := lookup_tail _ _
  · have h : t.head - (i : ℤ) - 1 ≠ t.head := by omega
    rw [if_neg h, cell_left]
    exact cell_left (t.write v) i

theorem cell_apply (t : Tape) (a : TapeAction) (p : ℤ) :
    cell (t.apply a) p = if p = t.head then a.1.getD (cell t p) else cell t p := by
  obtain ⟨wr,m⟩ := a
  rw [Tape.apply, cell_move]
  cases wr with
  | none => simp
  | some v => exact cell_write t v p

/-- A write at `s` is visible at its old head address, even when the same
transition also moves the head. `some none` is a write of blank. -/
def WritesAt (position : ℕ → ℤ) (action : ℕ → TapeAction) (p : ℤ) (s : ℕ) : Prop :=
  p = position s ∧ (action s).1.isSome = true

instance (position : ℕ → ℤ) (action : ℕ → TapeAction) (p : ℤ) (s : ℕ) :
    Decidable (WritesAt position action p s) := by
  unfold WritesAt
  infer_instance

def IsLatest (position : ℕ → ℤ) (action : ℕ → TapeAction) (p : ℤ) (t : ℕ) : Option ℕ → Prop
  | none => ∀ s < t, ¬ WritesAt position action p s
  | some s => s < t ∧ WritesAt position action p s ∧
      ∀ later < t, s < later → ¬ WritesAt position action p later

/-- The specification may scan the prefix. A verifier checks an alleged
answer against all earlier times using `IsLatest`. -/
def latestWrite (position : ℕ → ℤ) (action : ℕ → TapeAction) (p : ℤ) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if WritesAt position action p t then some t else latestWrite position action p t

theorem latestWrite_valid (position : ℕ → ℤ) (action : ℕ → TapeAction) (p : ℤ) (t : ℕ) :
    IsLatest position action p t (latestWrite position action p t) := by
  induction t with
  | zero => simp [latestWrite,IsLatest]
  | succ t ih =>
    rw [latestWrite]
    split_ifs with wrote
    · exact ⟨by omega,wrote,fun _ h h' => False.elim (by omega)⟩
    · cases h : latestWrite position action p t with
      | none =>
        rw [h] at ih
        intro s hs
        by_cases e : s = t
        · rwa [e]
        · exact ih s (by omega)
      | some s =>
        rw [h] at ih
        obtain ⟨before,atAddress,noLater⟩ := ih
        refine ⟨by omega,atAddress,?_⟩
        intro later ht hs
        by_cases e : later = t
        · rwa [e]
        · exact noLater later (by omega) hs

theorem IsLatest.unique {position : ℕ → ℤ} {action : ℕ → TapeAction} {p : ℤ} {t : ℕ}
    {a b : Option ℕ} (ha : IsLatest position action p t a) (hb : IsLatest position action p t b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => exact False.elim (ha s hb.1 hb.2.1)
  | some s =>
    cases b with
    | none => exact False.elim (hb s ha.1 ha.2.1)
    | some u =>
      rcases lt_trichotomy s u with before | e | after
      · exact False.elim (ha.2.2 u hb.1 before hb.2.1)
      · rw [e]
      · exact False.elim (hb.2.2 s ha.1 after ha.2.1)

/-- Recover the symbol of a certified last write, or the initial blank. -/
def writtenSymbol (action : ℕ → TapeAction) (time : Option ℕ) : Option ℕ :=
  (time.bind fun s => (action s).1).getD none

abbrev blank : Tape := ⟨0,[],[]⟩

/-- Replay arbitrary valid local actions on a blank tape. The formula for
any cell uses only the last writer, including for actions that erase. -/
theorem cell_eq_lastWrite {tape : ℕ → Tape} {action : ℕ → TapeAction}
    (initial : tape 0 = blank) (advanceTape : ∀ t, tape (t+1) = (tape t).apply (action t))
    (p : ℤ) (t : ℕ) :
    cell (tape t) p = writtenSymbol action (latestWrite (fun s => (tape s).head) action p t) := by
  induction t with
  | zero => rw [initial]; simp [cell,latestWrite,writtenSymbol]
  | succ t ih =>
    rw [advanceTape,cell_apply,latestWrite]
    by_cases atHead : p = (tape t).head
    · cases write : (action t).1 with
      | none => simpa [atHead,WritesAt,write] using ih
      | some v => simp [atHead,WritesAt,write,writtenSymbol]
    · simp [atHead,WritesAt,ih]

end PvsNP.AddressTapeReplay

namespace PvsNP.AddressTraceCriterion

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.TapeSummary PvsNP.AddressTapeReplay PvsNP.InputSafety

/-- At most one cell address per work tape, plus the action, is needed per
step. `writer` is a look-back time, or `none` for an initially blank cell. -/
structure Trace (d : Desc) where
  state : ℕ → Option ℕ
  input : ℕ → ℕ
  mark : ℕ → OutputMark
  head : Fin d.tapes → ℕ → ℤ
  act : ℕ → Act
  writer : Fin d.tapes → ℕ → Option ℕ

def Trace.workAction {d : Desc} (trace : Trace d) (k : Fin d.tapes) (t : ℕ) : TapeAction :=
  actAt (trace.act t).workTapes k.val

def Trace.reads {d : Desc} (trace : Trace d) (t : ℕ) : List (Option ℕ) :=
  List.ofFn fun k => writtenSymbol (trace.workAction k) (trace.writer k t)

def displacement : SignType → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

theorem head_apply (tape : Tape) (action : TapeAction) :
    (tape.apply action).head = tape.head + displacement action.2 := by
  rcases action with ⟨wr,m⟩
  cases wr <;> cases m <;>
    simp [Tape.apply,Tape.move,Tape.write,displacement,sub_eq_add_neg]

/-- All checks use one step and at most one competitor to its claimed
last writer. The quantification bounds can be encoded in binary. -/
structure Checks (d : Desc) (x : List ℕ) (T : ℕ) (trace : Trace d) : Prop where
  startState : trace.state 0 = some d.q₀
  startInput : trace.input 0 = 1
  startMark : trace.mark 0 = .empty
  startHeads : ∀ k, trace.head k 0 = 0
  lastWrite : ∀ t < T, ∀ k, IsLatest (trace.head k) (trace.workAction k)
    (trace.head k t) t (trace.writer k t)
  chooseAction : ∀ t < T, trace.act t = selectAct d (trace.state t)
    (inputSymbol x (trace.input t)) (trace.reads t)
  nextState : ∀ t < T, trace.state (t+1) = (trace.act t).state
  nextInput : ∀ t < T, trace.input (t+1) =
    moveInput (trace.input t) (inputSymbol x (trace.input t)) (trace.act t).inputTape
  nextMark : ∀ t < T, trace.mark (t+1) = (trace.mark t).emit (trace.act t).output
  nextHeads : ∀ t < T, ∀ k, trace.head k (t+1) =
    trace.head k t + displacement (trace.workAction k t).2

private def replayTape {d : Desc} (trace : Trace d) (k : Fin d.tapes) : ℕ → Tape
  | 0 => blank
  | t+1 => (replayTape trace k t).apply (trace.workAction k t)

private theorem head_replay {d : Desc} {x : List ℕ} {T : ℕ} {trace : Trace d}
    (h : Checks d x T trace) (k : Fin d.tapes) (t : ℕ) (bound : t ≤ T) :
    (replayTape trace k t).head = trace.head k t := by
  induction t with
  | zero => exact (h.startHeads k).symm
  | succ t ih => rw [replayTape,head_apply,ih (by omega),h.nextHeads t (by omega)]

private theorem latestWrite_congr (a : ℕ → TapeAction) (p : ℤ) (t : ℕ)
    (pos₁ pos₂ : ℕ → ℤ) (same : ∀ r < t, pos₁ r = pos₂ r) :
    latestWrite pos₁ a p t = latestWrite pos₂ a p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact if_congr (by unfold WritesAt; rw [same t (by omega)]) rfl
      (ih (fun r bound => same r (by omega)))

private theorem reads_replay {d : Desc} {x : List ℕ} {T : ℕ} {trace : Trace d}
    (h : Checks d x T trace) {t : ℕ} (before : t < T) :
    trace.reads t = List.ofFn (fun k => (replayTape trace k t).read) := by
  unfold Trace.reads
  congr 1
  funext k
  let tape := replayTape trace k
  let act := trace.workAction k
  have head : (tape t).head = trace.head k t := head_replay h k t before.le
  have slots := latestWrite_congr act (trace.head k t) t (fun r => (tape r).head)
    (trace.head k) (fun r hr => head_replay h k r (by omega))
  have last := (h.lastWrite t before k).unique
    (latestWrite_valid (trace.head k) act (trace.head k t) t)
  change writtenSymbol act (trace.writer k t) = (tape t).read
  rw [read_eq_cell,head,cell_eq_lastWrite rfl (fun _ => rfl),slots,last]

private theorem runStep (d : Desc) (x : List ℕ) (t : ℕ) :
    let cur := nativeRun d x t
    let act := selectAct d cur.1.state (inputSymbol x cur.1.inputPos) (cur.1.workTapes.map Tape.read)
    nativeRun d x (t+1) = (act.apply x cur.1, cur.2.emit act.output) := by
  dsimp only
  unfold nativeRun
  rw [Function.iterate_succ_apply']
  unfold advance
  rw [step_eq_selectAct]

private theorem tapeStep (d : Desc) (x : List ℕ) (k : Fin d.tapes) (t : ℕ) :
    let cur := nativeRun d x t
    let act := selectAct d cur.1.state (inputSymbol x cur.1.inputPos) (cur.1.workTapes.map Tape.read)
    tapeAt (nativeRun d x (t+1)).1.workTapes k.val =
      (tapeAt cur.1.workTapes k.val).apply (actAt act.workTapes k.val) := by
  dsimp only
  rw [runStep]
  apply tapeAt_applyTapes
  rw [nativeRun_tapes]
  exact k.isLt

private theorem tapeStart (d : Desc) (x : List ℕ) (k : Fin d.tapes) :
    tapeAt (nativeRun d x 0).1.workTapes k.val = blank := by
  change tapeAt (List.replicate d.tapes blank) k.val = blank
  simp [tapeAt,k.isLt]

/-- An accepted trace agrees with the deterministic native run at every
time it claims, without a witness for the contents of any tape cell. -/
theorem checks_sound {d : Desc} {x : List ℕ} {T : ℕ} {trace : Trace d}
    (h : Checks d x T trace) (t : ℕ) (bound : t ≤ T) :
    let cur := nativeRun d x t
    trace.state t = cur.1.state ∧ trace.input t = cur.1.inputPos ∧ trace.mark t = cur.2 ∧
      ∀ k, replayTape trace k t = tapeAt cur.1.workTapes k.val := by
  induction t with
  | zero => exact ⟨h.startState,h.startInput,h.startMark,fun k => (tapeStart d x k).symm⟩
  | succ t ih =>
    have before : t < T := by omega
    obtain ⟨state,input,mark,tapes⟩ := ih before.le
    have reads := reads_replay h before
    simp only [tapes] at reads
    rw [work_read_list _ (nativeRun_tapes d x t)] at reads
    have action := h.chooseAction t before
    rw [state,input,reads] at action
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · rw [runStep,h.nextState t before,action]; rfl
    · rw [runStep,h.nextInput t before,action,input]; rfl
    · rw [runStep,h.nextMark t before,action,mark]
    · intro k
      rw [tapeStep,replayTape,tapes,Trace.workAction,action]

private def honestAction (d : Desc) (x : List ℕ) (t : ℕ) : Act :=
  let cur := nativeRun d x t
  selectAct d cur.1.state (inputSymbol x cur.1.inputPos) (cur.1.workTapes.map Tape.read)

/-- The exact previous-write times are the only work-tape history fields. -/
def honestTrace (d : Desc) (x : List ℕ) : Trace d where
  state t := (nativeRun d x t).1.state
  input t := (nativeRun d x t).1.inputPos
  mark t := (nativeRun d x t).2
  head k t := (tapeAt (nativeRun d x t).1.workTapes k.val).head
  act := honestAction d x
  writer k t := latestWrite
    (fun r => (tapeAt (nativeRun d x r).1.workTapes k.val).head)
    (fun r => actAt (honestAction d x r).workTapes k.val)
    (tapeAt (nativeRun d x t).1.workTapes k.val).head t

theorem honest_checks (d : Desc) (x : List ℕ) (T : ℕ) : Checks d x T (honestTrace d x) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    change (tapeAt (nativeRun d x 0).1.workTapes k.val).head = 0
    rw [tapeStart]
  · intro t _ k
    exact latestWrite_valid _ _ _ _
  · intro t _
    have reads : (honestTrace d x).reads t = (nativeRun d x t).1.workTapes.map Tape.read := by
      rw [← work_read_list _ (nativeRun_tapes d x t)]
      unfold Trace.reads
      congr 1
      funext k
      let tape := fun r => tapeAt (nativeRun d x r).1.workTapes k.val
      let act := fun r => actAt (honestAction d x r).workTapes k.val
      change writtenSymbol act (latestWrite (fun r => (tape r).head) act (tape t).head t) = (tape t).read
      rw [read_eq_cell,cell_eq_lastWrite (tapeStart d x k) (tapeStep d x k)]
      rfl
    rw [reads]
    rfl
  · intro t _
    change (nativeRun d x (t+1)).1.state = _
    rw [runStep]
    rfl
  · intro t _
    change (nativeRun d x (t+1)).1.inputPos = _
    rw [runStep]
    rfl
  · intro t _
    change (nativeRun d x (t+1)).2 = _
    rw [runStep]
    rfl
  · intro t _ k
    change (tapeAt (nativeRun d x (t+1)).1.workTapes k.val).head = _
    rw [tapeStep,head_apply]
    rfl

/-- This is a two-sided characterization of the exact endpoint tested by
the quasi-clock diagonal. Both acceptance and rejection use only head,
action, control and prior-write timestamps as witnesses. -/
theorem endpoint_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ trace : Trace d, Checks d x T trace ∧
      ¬ (trace.mark T = .one ∧ (trace.state T).isNone = true)) ↔
    simulate d x T ≠ ([1], true) := by
  rw [ne_eq,simulate_match_iff]
  constructor
  · rintro ⟨trace,h,observed⟩ accept
    have ⟨state,_,mark,_⟩ := checks_sound h T le_rfl
    exact observed ⟨mark.trans accept.1,by rw [state]; exact accept.2⟩
  · intro reject
    exact ⟨honestTrace d x,honest_checks d x T,reject⟩

theorem Checks.act_eq_honest {d : Desc} {x : List ℕ} {T : ℕ} {trace : Trace d}
    (h : Checks d x T trace) {t : ℕ} (before : t < T) :
    trace.act t = (honestTrace d x).act t := by
  obtain ⟨state, input, _, tapes⟩ := checks_sound h t before.le
  have scanned := reads_replay h before
  simp only [tapes] at scanned
  rw [work_read_list _ (nativeRun_tapes d x t)] at scanned
  rw [h.chooseAction t before, state, input, scanned]
  rfl

private theorem honest_output_iterate (d : Desc) (x : List ℕ) (t : ℕ) :
    (step d x (((stepOut d x)^[t]) (init d, [])).1).2 =
      ((honestTrace d x).act t).output := by
  have cfg : (((stepOut d x)^[t]) (init d, [])).1 = (nativeRun d x t).1 :=
    congrArg Prod.fst (summarize_iterate d x (init d, []) t)
  rw [cfg, step_eq_selectAct]
  rfl

/-- Every positive output symbol comes from exactly a time within the
clock. Halted runs contribute no later emissions. -/
theorem mem_simulate_iff_honest_output (d : Desc) (x : List ℕ) (T value : ℕ) :
    value ∈ (simulate d x T).1 ↔
      ∃ t < T, ((honestTrace d x).act t).output = some value := by
  induction T with
  | zero => simp [simulate]
  | succ T ih =>
    change value ∈ (((stepOut d x)^[T+1]) (init d, [])).2 ↔ _
    rw [Function.iterate_succ_apply', stepOut, List.mem_append, honest_output_iterate]
    change (value ∈ (simulate d x T).1 ∨
      value ∈ ((honestTrace d x).act T).output.toList) ↔ _
    rw [ih]
    have memLast : value ∈ ((honestTrace d x).act T).output.toList ↔
        ((honestTrace d x).act T).output = some value := by
      cases observed : ((honestTrace d x).act T).output <;> simp [eq_comm]
    rw [memLast]
    constructor
    · rintro (⟨earlier, bound, emits⟩ | emits)
      · exact ⟨earlier, by omega, emits⟩
      · exact ⟨T, by omega, emits⟩
    · rintro ⟨t, bound, emits⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp bound with earlier | sameTime
      · exact Or.inl ⟨t, earlier, emits⟩
      · exact Or.inr (sameTime ▸ emits)

end PvsNP.AddressTraceCriterion

namespace PvsNP.WriteHistory

/-- Cell contents after the first `t` slots. A none event leaves the
cell unchanged. The address test can be folded into the event function. -/
def valueAfter {Symbol : Type*} (initial : Symbol) (event : ℕ → Option Symbol) : ℕ → Symbol
  | 0 => initial
  | t + 1 => (event t).getD (valueAfter initial event t)

/-- An exact read can be authenticated with response times to proposed
bad writes. No claimed latest-write time is needed in the stored trace. -/
theorem valueAfter_eq_iff_later_overwrite {Symbol : Type*} (initial value : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    valueAfter initial event t = value ↔
      (initial ≠ value → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Symbol, event u = some a → a ≠ value →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by
  induction t with
  | zero =>
    change initial = value ↔ _
    constructor
    · intro correct
      refine ⟨fun wrong => (wrong correct).elim, ?_⟩
      intro u before
      omega
    · rintro ⟨initialCheck, _⟩
      by_contra wrong
      obtain ⟨u, before, _⟩ := initialCheck wrong
      omega
  | succ t induction =>
    cases last : event t with
    | none =>
      have oldBound {u : ℕ} (within : u < t + 1) (wrote : (event u).isSome = true) :
          u < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp within with before | atLast
        · exact before
        · simp [atLast, last] at wrote
      simp only [valueAfter, last, Option.getD_none]
      rw [induction]
      constructor
      · rintro ⟨initialCheck, laterCheck⟩
        refine ⟨?_, ?_⟩
        · intro wrong
          obtain ⟨u, before, wrote⟩ := initialCheck wrong
          exact ⟨u, by omega, wrote⟩
        · intro u within a write wrong
          have before := oldBound within (by simp [write])
          obtain ⟨v, later, vBefore, vWrite⟩ := laterCheck u before a write wrong
          exact ⟨v, later, by omega, vWrite⟩
      · rintro ⟨initialCheck, laterCheck⟩
        refine ⟨?_, ?_⟩
        · intro wrong
          obtain ⟨u, within, wrote⟩ := initialCheck wrong
          exact ⟨u, oldBound within wrote, wrote⟩
        · intro u before a write wrong
          obtain ⟨v, later, within, wrote⟩ := laterCheck u (by omega) a write wrong
          exact ⟨v, later, oldBound within wrote, wrote⟩
    | some a =>
      simp only [valueAfter, last, Option.getD_some]
      constructor
      · intro correct
        refine ⟨fun _ => ⟨t, by omega, by simp [last]⟩, ?_⟩
        intro u within symbol write wrong
        have before : u < t := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp within with before | atLast
          · exact before
          · rw [atLast, last] at write
            exact (wrong ((Option.some.inj write).symm.trans correct)).elim
        exact ⟨t, before, by omega, by simp [last]⟩
      · rintro ⟨_, laterCheck⟩
        by_contra wrong
        obtain ⟨v, later, within, _⟩ := laterCheck t (by omega) a last wrong
        omega

theorem foldl_eq_valueAfter {Symbol : Type*} (initial : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    (List.range t).foldl (fun current u => (event u).getD current) initial =
      valueAfter initial event t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, valueAfter]

/-- The check refers only to writes in the addressed finite prefix. -/
theorem folded_read_iff_later_overwrite {Symbol : Type*} (initial value : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    (List.range t).foldl (fun current u => (event u).getD current) initial = value ↔
      (initial ≠ value → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Symbol, event u = some a → a ≠ value →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by
  rw [foldl_eq_valueAfter, valueAfter_eq_iff_later_overwrite]

end PvsNP.WriteHistory

namespace PvsNP.AddressTapeReplay

open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps PvsNP.WriteHistory

/-- A remembered event is a real write at the address, including a blank
overwrite. An action at another address is invisible to this history. -/
def writeEvent (position : ℕ → ℤ) (action : ℕ → TapeAction) (address : ℤ)
    (u : ℕ) : Option (Option ℕ) :=
  if address = position u then (action u).1 else none

theorem writtenSymbol_latest_eq_valueAfter (position : ℕ → ℤ)
    (action : ℕ → TapeAction) (address : ℤ) (t : ℕ) :
    writtenSymbol action (latestWrite position action address t) =
      valueAfter none (writeEvent position action address) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [latestWrite, valueAfter]
    by_cases atHead : address = position t
    · cases write : (action t).1 with
      | none => simpa [atHead, WritesAt, writeEvent, write] using ih
      | some symbol => simp [atHead, WritesAt, writeEvent, write, writtenSymbol]
    · simpa [atHead, WritesAt, writeEvent] using ih

/-- This finite response criterion recovers the actual native symbol at a
signed cell address, from a blank initial tape and any timeline of actions. -/
theorem nativeCell_eq_iff_later_overwrite {tape : ℕ → Tape} {action : ℕ → TapeAction}
    (initial : tape 0 = blank) (step : ∀ t, tape (t+1) = (tape t).apply (action t))
    (address : ℤ) (t : ℕ) (symbol : Option ℕ) :
    let event := writeEvent (fun u => (tape u).head) action address
    cell (tape t) address = symbol ↔
      (none ≠ symbol → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Option ℕ, event u = some a → a ≠ symbol →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by
  dsimp only
  rw [cell_eq_lastWrite initial step, writtenSymbol_latest_eq_valueAfter,
    valueAfter_eq_iff_later_overwrite]

end PvsNP.AddressTapeReplay

namespace PvsNP.AddressTraceCriterion

open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps PvsNP.TapeSummary
open PvsNP.AddressTapeReplay PvsNP.InputSafety PvsNP.WriteHistory

/-- The supplied read symbols describe the scanned cells only. No pointer
to the write producing a symbol is included. -/
structure ScannedTrace (d : Desc) where
  state : ℕ → Option ℕ
  input : ℕ → ℕ
  mark : ℕ → OutputMark
  head : Fin d.tapes → ℕ → ℤ
  act : ℕ → Act
  symbol : Fin d.tapes → ℕ → Option ℕ

def ScannedTrace.workAction {d : Desc} (trace : ScannedTrace d)
    (k : Fin d.tapes) (t : ℕ) : TapeAction :=
  actAt (trace.act t).workTapes k.val

def ScannedTrace.event {d : Desc} (trace : ScannedTrace d) (k : Fin d.tapes)
    (t : ℕ) : ℕ → Option (Option ℕ) :=
  writeEvent (trace.head k) (trace.workAction k) (trace.head k t)

def ScannedTrace.reads {d : Desc} (trace : ScannedTrace d) (t : ℕ) : List (Option ℕ) :=
  List.ofFn fun k => trace.symbol k t

def ScannedTrace.asTrace {d : Desc} (trace : ScannedTrace d) : Trace d where
  state := trace.state
  input := trace.input
  mark := trace.mark
  head := trace.head
  act := trace.act
  writer k t := latestWrite (trace.head k) (trace.workAction k) (trace.head k t) t

/-- A universal check of earlier times with one bounded existential response. -/
def ReadResponses {d : Desc} (trace : ScannedTrace d) (t : ℕ) (k : Fin d.tapes) : Prop :=
  let event := trace.event k t
  let symbol := trace.symbol k t
  (none ≠ symbol → ∃ u < t, (event u).isSome = true) ∧
    ∀ u < t, ∀ a : Option ℕ, event u = some a → a ≠ symbol →
      ∃ v, u < v ∧ v < t ∧ (event v).isSome = true

structure ScannedChecks (d : Desc) (x : List ℕ) (T : ℕ) (trace : ScannedTrace d) : Prop where
  startState : trace.state 0 = some d.q₀
  startInput : trace.input 0 = 1
  startMark : trace.mark 0 = .empty
  startHeads : ∀ k, trace.head k 0 = 0
  readsValid : ∀ t < T, ∀ k, ReadResponses trace t k
  chooseAction : ∀ t < T, trace.act t = selectAct d (trace.state t)
    (inputSymbol x (trace.input t)) (trace.reads t)
  nextState : ∀ t < T, trace.state (t+1) = (trace.act t).state
  nextInput : ∀ t < T, trace.input (t+1) =
    moveInput (trace.input t) (inputSymbol x (trace.input t)) (trace.act t).inputTape
  nextMark : ∀ t < T, trace.mark (t+1) = (trace.mark t).emit (trace.act t).output
  nextHeads : ∀ t < T, ∀ k, trace.head k (t+1) =
    trace.head k t + displacement (trace.workAction k t).2

theorem ScannedChecks.asChecked {d : Desc} {x : List ℕ} {T : ℕ} {trace : ScannedTrace d}
    (h : ScannedChecks d x T trace) : Checks d x T trace.asTrace := by
  refine ⟨h.startState, h.startInput, h.startMark, h.startHeads, ?_, ?_,
    h.nextState, h.nextInput, h.nextMark, h.nextHeads⟩
  · intro t _ k
    exact latestWrite_valid _ _ _ _
  · intro t bound
    have reads : trace.asTrace.reads t = trace.reads t := by
      unfold Trace.reads ScannedTrace.reads
      congr 1
      funext k
      change writtenSymbol (trace.workAction k)
        (latestWrite (trace.head k) (trace.workAction k) (trace.head k t) t) = trace.symbol k t
      rw [writtenSymbol_latest_eq_valueAfter]
      exact (valueAfter_eq_iff_later_overwrite _ _ _ _).mpr (h.readsValid t bound k)
    rw [reads]
    exact h.chooseAction t bound

def Trace.scanned {d : Desc} (trace : Trace d) : ScannedTrace d where
  state := trace.state
  input := trace.input
  mark := trace.mark
  head := trace.head
  act := trace.act
  symbol k t := writtenSymbol (trace.workAction k) (trace.writer k t)

theorem Checks.scannedChecked {d : Desc} {x : List ℕ} {T : ℕ} {trace : Trace d}
    (h : Checks d x T trace) : ScannedChecks d x T trace.scanned := by
  refine ⟨h.startState, h.startInput, h.startMark, h.startHeads, ?_, h.chooseAction,
    h.nextState, h.nextInput, h.nextMark, h.nextHeads⟩
  intro t bound k
  have pointer := (h.lastWrite t bound k).unique
    (latestWrite_valid (trace.head k) (trace.workAction k) (trace.head k t) t)
  apply (valueAfter_eq_iff_later_overwrite _ _ _ _).mp
  change valueAfter none
    (writeEvent (trace.head k) (trace.workAction k) (trace.head k t)) t =
      writtenSymbol (trace.workAction k) (trace.writer k t)
  rw [pointer, writtenSymbol_latest_eq_valueAfter]

/-- The full native endpoint predicate has a two-sided certificate
characterization with supplied reads and no supplied write pointers. -/
theorem endpoint_without_write_pointers_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ trace : ScannedTrace d, ScannedChecks d x T trace ∧
      ¬ (trace.mark T = .one ∧ (trace.state T).isNone = true)) ↔
    simulate d x T ≠ ([1], true) := by
  rw [← endpoint_iff]
  constructor
  · rintro ⟨trace, checked, rejects⟩
    exact ⟨trace.asTrace, checked.asChecked, rejects⟩
  · rintro ⟨trace, checked, rejects⟩
    exact ⟨trace.scanned, checked.scannedChecked, rejects⟩

theorem ScannedChecks.act_eq_honest {d : Desc} {x : List ℕ} {T : ℕ}
    {trace : ScannedTrace d} (h : ScannedChecks d x T trace) {t : ℕ} (before : t < T) :
    trace.act t = (honestTrace d x).act t :=
  h.asChecked.act_eq_honest before

/-- A bounded zero emission is exactly certified by the local trace
checks with scanned symbols and later-overwrite responses. -/
theorem zero_emission_without_write_pointers_iff (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ trace : ScannedTrace d, ScannedChecks d x T trace ∧
      ∃ t < T, (trace.act t).output = some 0) ↔ 0 ∈ (simulate d x T).1 := by
  rw [mem_simulate_iff_honest_output]
  constructor
  · rintro ⟨trace, checks, t, before, emits⟩
    exact ⟨t, before, (checks.act_eq_honest before) ▸ emits⟩
  · rintro ⟨t, before, emits⟩
    exact ⟨(honestTrace d x).scanned, (honest_checks d x T).scannedChecked, t, before, emits⟩

end PvsNP.AddressTraceCriterion
open PvsNP.AddressTraceCriterion PvsNP.TapeSummary

private def streamMark (action : ℕ → Act) : ℕ → OutputMark
  | 0 => .empty
  | t+1 => (streamMark action t).emit (action t).output

theorem solution (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ (state : ℕ → Option ℕ) (input : ℕ → ℕ) (head : Fin d.tapes → ℕ → ℤ)
      (action : ℕ → Act) (symbol : Fin d.tapes → ℕ → Option ℕ),
      let work := fun (k : Fin d.tapes) (t : ℕ) =>
        (action t).workTapes[k.val]?.getD (none, .zero)
      let event := fun (t : ℕ) (k : Fin d.tapes) (u : ℕ) =>
        if head k t = head k u then (work k u).1 else none
      let selected := fun t : ℕ =>
        let stop : Act := ⟨.zero, [], none, none⟩
        match state t with
        | none => stop
        | some q =>
          match d.table.find? (fun entry =>
            entry.1 = ⟨q, inputSymbol x (input t), List.ofFn (fun k => symbol k t)⟩) with
          | none => stop
          | some entry => entry.2
      state 0 = some d.q₀ ∧ input 0 = 1 ∧ (∀ k, head k 0 = 0) ∧
      (∀ t < T,
        action t = selected t ∧ state (t+1) = (action t).state ∧
        input (t+1) = moveInput (input t) (inputSymbol x (input t)) (action t).inputTape ∧
        ∀ k,
          head k (t+1) = head k t +
            (match (work k t).2 with | .neg => -1 | .zero => 0 | .pos => 1) ∧
          (none ≠ symbol k t → ∃ u < t, (event t k u).isSome = true) ∧
          ∀ u < t, ∀ a : Option ℕ, event t k u = some a → a ≠ symbol k t →
            ∃ v, u < v ∧ v < t ∧ (event t k v).isSome = true) ∧
        ∃ t < T, (action t).output = some 0) ↔ 0 ∈ (simulate d x T).1 := by
  rw [← zero_emission_without_write_pointers_iff]
  constructor
  · rintro ⟨state, input, head, action, symbol, startState, startInput, startHeads, validTicks,
      terminal, beforeTerminal, zeroTick⟩
    let trace : ScannedTrace d := ⟨state, input, streamMark action, head, action, symbol⟩
    refine ⟨trace, ?_, terminal, beforeTerminal, zeroTick⟩
    refine ⟨startState, startInput, rfl, startHeads, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t before k => ((validTicks t before).2.2.2 k).2
    · exact fun t before => (validTicks t before).1
    · exact fun t before => (validTicks t before).2.1
    · exact fun t before => (validTicks t before).2.2.1
    · intro _ _
      rfl
    · exact fun t before k => ((validTicks t before).2.2.2 k).1
  · rintro ⟨trace, checked, terminal, beforeTerminal, zeroTick⟩
    refine ⟨trace.state, trace.input, trace.head, trace.act, trace.symbol,
      checked.startState, checked.startInput, checked.startHeads, ?_,
      terminal, beforeTerminal, zeroTick⟩
    intro t before
    exact ⟨checked.chooseAction t before, checked.nextState t before, checked.nextInput t before,
      fun k => ⟨checked.nextHeads t before k, checked.readsValid t before k⟩⟩

#print axioms solution
