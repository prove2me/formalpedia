-- Prove2me | solution 1 for PvsNP.NativeCellSummary.zero_from_ranked_cell_summary
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:01:40.034812+00:00
-- url     : https://prove2.me/submissions/ec90d794-7327-4504-a8cf-6e6256391d20

import Definitions.hex_b2.hex_e8.Def_PvsNP_NativeCellSummary

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeCellSummary
open PvsNP.DescStackMicrosteps

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal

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

namespace PvsNP.WorkTapeAlphabet
open Turing.MultiTapeTM.Universal

@[simp] theorem writesWithin_nil (As : Alphabets) : writesWithin As [] = true := by
  cases As <;> rfl

private theorem list_head_ok {A : Alphabet} {xs : List Symbol}
    (blank : none ∈ A) (contents : ∀ a ∈ xs, a ∈ A) : xs.headD none ∈ A := by
  cases xs with
  | nil => exact blank
  | cons first rest => exact contents first (by simp)

private theorem tape_move_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (m : SignType) : TapeOK A (t.move m) := by
  obtain ⟨blank,left,right⟩ := compatible
  cases m with
  | zero => exact ⟨blank,left,right⟩
  | pos =>
    refine ⟨blank,?_,fun a ha => right a (List.mem_of_mem_tail ha)⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank right
    · exact left a h
  | neg =>
    refine ⟨blank,fun a ha => left a (List.mem_of_mem_tail ha),?_⟩
    intro a present
    rcases List.mem_cons.mp present with rfl | h
    · exact list_head_ok blank left
    · exact right a h

private theorem tape_write_ok (A : Alphabet) (t : Tape) (compatible : TapeOK A t)
    (symbol : Symbol) (allow : symbol ∈ A) : TapeOK A (t.write symbol) := by
  refine ⟨compatible.1,compatible.2.1,?_⟩
  intro a present
  rcases List.mem_cons.mp present with rfl | inner
  · exact allow
  · exact compatible.2.2 a (List.mem_of_mem_tail inner)

private theorem tape_apply_ok (A : Alphabet) (t : Tape) (good : TapeOK A t)
    (op : TapeOp) (fit : op.1.elim true (fun symbol => decide (symbol ∈ A)) = true) :
    TapeOK A (t.apply op) := by
  rcases op with ⟨write,move⟩
  apply tape_move_ok
  cases write with
  | none => exact good
  | some v => exact tape_write_ok A t good v (of_decide_eq_true fit)

/-- Every sequence of permitted writes and moves preserves the support
invariant of both halves of every tape. -/
theorem applyTapes_ok (As : Alphabets) (ts : List Tape) (ops : List TapeOp)
    (good : TapesOK As ts) (fit : writesWithin As ops = true) :
    TapesOK As (applyTapes ts ops) := by
  induction As generalizing ts ops with
  | nil =>
    cases ts with
    | nil => trivial
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      cases ops with
      | nil => exact good
      | cons op rest =>
        rcases op with ⟨write,move⟩
        have both : write.elim true (fun a => decide (a ∈ A)) = true ∧
            writesWithin As rest = true := Bool.and_eq_true_iff.mp fit
        exact ⟨tape_apply_ok A t good.1 (write,move) both.1,ih _ _ good.2 both.2⟩

theorem reads_admitted (As : Alphabets) (ts : List Tape) (good : TapesOK As ts) :
    admitted As (ts.map Tape.read) = true := by
  induction As generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts => exact False.elim good
  | cons A As ih =>
    cases ts with
    | nil => exact False.elim good
    | cons t ts =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (list_head_ok good.1.1 good.1.2.2),ih ts good.2⟩

theorem init_ok (d : Desc) (As : Alphabets) (width : As.length = d.tapes)
    (blank : ∀ A ∈ As, none ∈ A) : TapesOK As (init d).workTapes := by
  change TapesOK As (List.replicate d.tapes ⟨0,[],[]⟩)
  rw [← width]
  clear width d
  induction As with
  | nil => trivial
  | cons A As ih =>
    exact ⟨⟨blank A (by simp),by simp,by simp⟩, ih (fun B hb => blank B (by simp [hb]))⟩
end PvsNP.WorkTapeAlphabet

namespace PvsNP.AddressTapeReplay
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps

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
end PvsNP.AddressTapeReplay

namespace PvsNP.AddressTraceCriterion
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps

theorem head_apply (tape : Tape) (action : TapeAction) :
    (tape.apply action).head = tape.head + displacement action.2 := by
  rcases action with ⟨wr,m⟩
  cases wr <;> cases m <;>
    simp [Tape.apply,Tape.move,Tape.write,displacement,sub_eq_add_neg]
end PvsNP.AddressTraceCriterion

namespace PvsNP.RankedReachability
theorem reaches_by_initial_rank {S : Type*} (states : ℕ → S) (event : ℕ → Prop)
    (invariant : S → Prop) (rank : S → ℕ) (T : ℕ)
    (initial : invariant (states 0)) (budget : rank (states 0) ≤ T)
    (positive : ∀ s, invariant s → 0 < rank s)
    (progress : ∀ t < T, invariant (states t) →
      event t ∨ (invariant (states (t + 1)) ∧ rank (states (t + 1)) < rank (states t))) :
    ∃ t < T, event t := by
  by_contra never
  have all (t : ℕ) (within : t ≤ T) :
      invariant (states t) ∧ rank (states t) + t ≤ rank (states 0) := by
    induction t with
    | zero => exact ⟨initial, by simp⟩
    | succ t previous =>
      obtain ⟨visible, small⟩ := previous (by omega)
      rcases progress t (by omega) visible with seen | ⟨next, decreases⟩
      · exact (never ⟨t, by omega, seen⟩).elim
      · exact ⟨next, by omega⟩
  obtain ⟨last, small⟩ := all T le_rfl
  have nonzero := positive _ last
  omega
end PvsNP.RankedReachability

namespace PvsNP.NativeRankedWatchTape
open Turing.MultiTapeTM.Universal PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet

private theorem selected_writesWithin (d : Desc) (As : Alphabets)
    (valid : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) :
    writesWithin As (selectAct d state input reads).workTapes = true := by
  cases state with
  | none =>
    change writesWithin As [] = true
    simp
  | some q =>
    simp only [selectAct]
    cases selection : d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none =>
      change writesWithin As [] = true
      simp
    | some row => exact valid row (List.mem_of_find?_eq_some selection)

def run (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × List ℕ :=
  (stepOut d x)^[t] (init d, [])

theorem run_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    run d x (t+1) = stepOut d x (run d x t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

theorem run_tapes (d : Desc) (x : List ℕ) (t : ℕ) :
    (run d x t).1.workTapes.length = d.tapes := by
  induction t with
  | zero => simp [run, init]
  | succ t previous =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact (applyTapes_length _ _).trans previous

theorem run_tapesOK (d : Desc) (x : List ℕ) (As : Alphabets)
    (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true) (t : ℕ) :
    TapesOK As (run d x t).1.workTapes := by
  induction t with
  | zero => exact init_ok d As width blanks
  | succ t old =>
    rw [run_succ, stepOut, step_eq_selectAct]
    exact applyTapes_ok _ _ _ old (selected_writesWithin d As allowed _ _ _)

theorem mem_run_output_at (d : Desc) (x : List ℕ) (T v : ℕ) :
    v ∈ (run d x T).2 ↔ ∃ t < T, (step d x (run d x t).1).2 = some v := by
  induction T with
  | zero => simp [run]
  | succ T previous =>
    rw [run_succ, stepOut, List.mem_append, previous]
    have last : v ∈ (step d x (run d x T).1).2.toList ↔
        (step d x (run d x T).1).2 = some v := by
      cases output : (step d x (run d x T).1).2 <;> simp [eq_comm]
    rw [last]
    constructor
    · rintro (⟨t, inside, emits⟩ | lastTick)
      · exact ⟨t, by omega, emits⟩
      · exact ⟨T, by omega, lastTick⟩
    · rintro ⟨t, before, tick⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | same
      · exact Or.inl ⟨t, earlier, tick⟩
      · exact Or.inr (same ▸ tick)
end PvsNP.NativeRankedWatchTape

namespace PvsNP.NativeCellSummary

open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet PvsNP.AddressTapeReplay
open PvsNP.AddressTraceCriterion (displacement head_apply)
open PvsNP.NativeRankedWatchTape (run run_succ run_tapes run_tapesOK mem_run_output_at)
open PvsNP.RankedReachability (reaches_by_initial_rank)

private theorem reads_at (d : Desc) (c : SCfg) (width : c.workTapes.length = d.tapes)
    (k : Fin d.tapes) : (c.workTapes.map Tape.read)[k.val]? =
      some (cell (tapeAt c.workTapes k.val) (project d c |>.head k)) := by
  have inside : k.val < c.workTapes.length := width.symm ▸ k.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some,
    tapeAt, project]
  rw [read_eq_cell]

theorem available_honest (d : Desc) (x : List ℕ) (c : SCfg)
    (width : c.workTapes.length = d.tapes) (facts : Knowledge d) (old : honest c facts) :
    let reads := c.workTapes.map Tape.read
    let a := selectAct d c.state (inputSymbol x c.inputPos) reads
    honest (step d x c).1 (available (project d c) facts reads a) := by
  dsimp only
  intro k p v known
  have inside : k.val < c.workTapes.length := width.symm ▸ k.isLt
  rw [step_eq_selectAct]
  simp only [Act.apply]
  rw [tapeAt_applyTapes _ _ _ inside, cell_apply]
  unfold available at known
  split at known
  · rename_i atHead
    change p = (tapeAt c.workTapes k.val).head at atHead
    subst p
    rw [if_pos rfl]
    rw [reads_at d c width k] at known
    cases write : (actAt (selectAct d c.state (inputSymbol x c.inputPos)
      (c.workTapes.map Tape.read)).workTapes k.val).1 <;> simpa [project, write] using known
  · rename_i elsewhere
    change p ≠ (tapeAt c.workTapes k.val).head at elsewhere
    rw [if_neg elsewhere]
    exact old k p v known

private theorem advance_exact (d : Desc) (x : List ℕ) (c : SCfg)
    (width : c.workTapes.length = d.tapes) :
    let a := selectAct d c.state (inputSymbol x c.inputPos) (c.workTapes.map Tape.read)
    advanceControl x (project d c) a = project d (step d x c).1 := by
  dsimp only
  rw [step_eq_selectAct]
  unfold advanceControl project
  simp only [Act.apply]
  congr 1
  funext k
  rw [tapeAt_applyTapes _ _ _ (width.symm ▸ k.isLt), head_apply]

private def summaryAt {S : Type*} (d : Desc) (trajectory : ℕ → SCfg) (initial : S)
    (next : Control d → S → List (Option ℕ) → S) : ℕ → S
  | 0 => initial
  | t + 1 =>
    let c := trajectory t
    next (project d c) (summaryAt d trajectory initial next t) (c.workTapes.map Tape.read)

/-- A policy can summarize a whole work region in a short representation. To
justify the next summary it suffices to check one arbitrary address against
the old facts and the read/write at the old head. -/
theorem zero_event_of_ranked_cell_summary (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (trajectory : ℕ → SCfg)
    (stepEq : ∀ t, trajectory (t+1) = (step d x (trajectory t)).1)
    (width : ∀ t, (trajectory t).workTapes.length = d.tapes)
    (admissible : ∀ t, admitted As ((trajectory t).workTapes.map Tape.read) = true)
    {S : Type*} (start : S) (facts : S → Knowledge d)
    (next : Control d → S → List (Option ℕ) → S)
    (invariant : Control d → S → Prop) (rank : Control d → S → ℕ)
    (initial : invariant (project d (trajectory 0)) start)
    (startFacts : honest (trajectory 0) (facts start))
    (budget : rank (project d (trajectory 0)) start ≤ T)
    (positive : ∀ c s, invariant c s → 0 < rank c s)
    (progress : ∀ c s reads, invariant c s → admitted As reads = true →
      consistent c (facts s) reads →
      let a := selectAct d c.state (inputSymbol x c.input) reads
      let c' := advanceControl x c a
      let s' := next c s reads
      a.output = some 0 ∨
        (invariant c' s' ∧ rank c' s' < rank c s ∧ entails (available c (facts s) reads a) (facts s'))) :
    ∃ t < T, (step d x (trajectory t)).2 = some 0 := by
  let summary := summaryAt d trajectory start next
  let augmented := fun t => (trajectory t, summary t)
  let good := fun p : SCfg × S => invariant (project d p.1) p.2 ∧ honest p.1 (facts p.2)
  let measure := fun p : SCfg × S => rank (project d p.1) p.2
  let event := fun t => (step d x (trajectory t)).2 = some 0
  refine reaches_by_initial_rank augmented event good measure T ⟨initial, startFacts⟩ budget
    (fun p h => positive _ _ h.1) ?_
  · intro t _ old
    let c := trajectory t
    let reads := c.workTapes.map Tape.read
    let a := selectAct d c.state (inputSymbol x c.inputPos) reads
    have tapeCount := width t
    have readsOK : admitted As reads = true := admissible t
    have consistentRead : consistent (project d c) (facts (summary t)) reads := by
      intro k v known
      rw [reads_at d c tapeCount, old.2 k _ v known]
    have actionEvent : (step d x c).2 = a.output := by rw [step_eq_selectAct]
    have nextConcrete : trajectory (t+1) = (step d x c).1 := stepEq t
    have nextControl := advance_exact d x c tapeCount
    have checked := progress (project d c) (summary t) reads old.1 readsOK consistentRead
    change a.output = some 0 ∨
      (invariant (advanceControl x (project d c) a) (summary (t+1)) ∧
        rank (advanceControl x (project d c) a) (summary (t+1)) < rank (project d c) (summary t) ∧
        entails (available (project d c) (facts (summary t)) reads a) (facts (summary (t+1)))) at checked
    rcases checked with emits | ⟨continues, decreases, entailed⟩
    · exact Or.inl (actionEvent.trans emits)
    · dsimp only [augmented, good, measure]
      rw [nextConcrete]
      have transfer := available_honest d x c tapeCount (facts (summary t)) old.2
      have correct : honest (step d x c).1 (facts (summary (t+1))) := by
        intro k p v known
        exact transfer k p v (entailed k p v known)
      exact Or.inr ⟨⟨nextControl ▸ continues, correct⟩, nextControl ▸ decreases⟩

theorem zero_of_ranked_cell_summary (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {S : Type*} (start : S) (facts : S → Knowledge d)
    (next : Control d → S → List (Option ℕ) → S)
    (invariant : Control d → S → Prop) (rank : Control d → S → ℕ)
    (initial : invariant (project d (init d)) start)
    (startFacts : ∀ k p v, facts start k p = some v → v = none)
    (budget : rank (project d (init d)) start ≤ T)
    (positive : ∀ c s, invariant c s → 0 < rank c s)
    (progress : ∀ c s reads, invariant c s → admitted As reads = true →
      consistent c (facts s) reads →
      let a := selectAct d c.state (inputSymbol x c.input) reads
      let c' := advanceControl x c a
      let s' := next c s reads
      a.output = some 0 ∨
        (invariant c' s' ∧ rank c' s' < rank c s ∧ entails (available c (facts s) reads a) (facts s'))) :
    0 ∈ (simulate d x T).1 := by
  let trajectory := fun t => (run d x t).1
  have stepEq (t : ℕ) : trajectory (t+1) = (step d x (trajectory t)).1 := by
    simp only [trajectory, run_succ]
    rfl
  have admissible (t : ℕ) : admitted As ((trajectory t).workTapes.map Tape.read) = true :=
    reads_admitted As _ (run_tapesOK d x As width blanks allowed t)
  have startSound : honest (trajectory 0) (facts start) := by
    intro k p v valid
    have blank : tapeAt (init d).workTapes k.val = ⟨0, [], []⟩ := by
      simp [init, tapeAt, k.isLt]
    change cell (tapeAt (init d).workTapes k.val) p = v
    rw [blank, startFacts k p v valid]
    unfold cell
    split <;> rfl
  exact (mem_run_output_at d x T 0).mpr (zero_event_of_ranked_cell_summary d x T As trajectory stepEq
    (run_tapes d x) admissible start facts next invariant rank initial startSound budget positive progress)
end PvsNP.NativeCellSummary

theorem solution (d : Desc) (x : List ℕ) (T : ℕ)
    (As : Alphabets) (width : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {S : Type*} (start : S) (facts : S → Knowledge d)
    (next : Control d → S → List (Option ℕ) → S)
    (invariant : Control d → S → Prop) (rank : Control d → S → ℕ)
    (initial : invariant (project d (init d)) start)
    (startFacts : ∀ k p v, facts start k p = some v → v = none)
    (budget : rank (project d (init d)) start ≤ T)
    (positive : ∀ c s, invariant c s → 0 < rank c s)
    (progress : ∀ c s reads, invariant c s → admitted As reads = true →
      consistent c (facts s) reads →
      let a := selectAct d c.state (inputSymbol x c.input) reads
      let c' := advanceControl x c a
      let s' := next c s reads
      a.output = some 0 ∨
        (invariant c' s' ∧ rank c' s' < rank c s ∧ entails (available c (facts s) reads a) (facts s'))) :
    0 ∈ (simulate d x T).1 := by
  exact PvsNP.NativeCellSummary.zero_of_ranked_cell_summary d x T As width blanks allowed
    start facts next invariant rank initial startFacts budget positive progress

#print axioms solution
