-- Prove2me | Definitions.hex_82.hex_27.Def_PvsNP_NativeMovingFootprint
-- name    : PvsNP_NativeMovingFootprint
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T05:39:25.726205+00:00
-- url     : https://prove2.me/theorems/82275557-09c0-5f9a-847a-0a786c4cbd3a
-- title:
--   Moving finite footprints of native multitape configurations
-- statement:
--   An observation retains the native control, input coordinate, signed work-head positions, and finitely many selected cell values on each work tape. A step chooses the first matching native action. A moving footprint update retains prior values when applicable, accounts for the write at the old head, and admits a fresh value at other newly observed cells.
-- source:
--   Moving finite footprints for bounded native zero-emission certificates.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.DescStackMicrosteps
open Turing.MultiTapeTM.Universal

abbrev TapeAction := Option (Option ℕ) × SignType
private def blankTape : Tape := ⟨0, [], []⟩

def tapeAt (ts : List Tape) (i : ℕ) : Tape := ts[i]?.getD blankTape

def actAt (as : List TapeAction) (i : ℕ) : TapeAction := as[i]?.getD (none, .zero)

private def stopAct : Act := ⟨.zero, [], none, none⟩

def selectAct (d : Desc) (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) : Act :=
  match state with
  | none => stopAct
  | some q =>
    match d.table.find? (·.1 = ⟨q, input, reads⟩) with
    | none => stopAct
    | some row => row.2
end PvsNP.DescStackMicrosteps

namespace PvsNP.WorkTapeAlphabet
open Turing.MultiTapeTM.Universal

abbrev Symbol := Option ℕ
abbrev Alphabet := Finset Symbol
abbrev Alphabets := List Alphabet
abbrev TapeOp := Option Symbol × SignType

/-- Test whether a read key lies in the product of the declared alphabets.
A key of the wrong arity cannot be a possible read. -/
def admitted : Alphabets → List Symbol → Bool
  | [], [] => true
  | A :: As, v :: vs => decide (v ∈ A) && admitted As vs
  | _, _ => false

/-- Missing actions leave the remaining tapes alone. Actions beyond the
last work tape also have no effect in the native semantics. -/
def writesWithin : Alphabets → List TapeOp → Bool
  | A :: As, (write,_) :: more =>
      write.elim true (fun symbol => decide (symbol ∈ A)) && writesWithin As more
  | _, _ => true

def TapeOK (A : Alphabet) (t : Tape) : Prop :=
  none ∈ A ∧ (∀ a ∈ t.left, a ∈ A) ∧ ∀ a ∈ t.right, a ∈ A

def TapesOK : Alphabets → List Tape → Prop
  | [], [] => True
  | A :: As, t :: ts => TapeOK A t ∧ TapesOK As ts
  | _, _ => False
end PvsNP.WorkTapeAlphabet

namespace PvsNP.AddressTapeReplay
open Turing.MultiTapeTM.Universal

/-- The infinite blank-extended contents of the zipper, at a signed absolute address. -/
def cell (t : Tape) (p : ℤ) : Option ℕ :=
  if t.head ≤ p then t.right[(p - t.head).toNat]?.getD none
  else t.left[(t.head - p - 1).toNat]?.getD none
end PvsNP.AddressTapeReplay

namespace PvsNP.AddressTraceCriterion
def displacement : SignType → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1
end PvsNP.AddressTraceCriterion

namespace PvsNP.NativeMovingFootprint
open Turing.MultiTapeTM.Universal
open PvsNP.DescStackMicrosteps PvsNP.WorkTapeAlphabet PvsNP.AddressTapeReplay
open PvsNP.AddressTraceCriterion (displacement)

abbrev Footprint (d : Desc) := Fin d.tapes → Finset ℤ
abbrev Contents {d : Desc} (places : Footprint d) :=
  (k : Fin d.tapes) → {p // p ∈ places k} → Option ℕ

structure Snapshot (d : Desc) where
  state : Option ℕ
  input : ℕ
  head : Fin d.tapes → ℤ
  places : Footprint d
  contents : Contents places

def project (d : Desc) (s : SCfg) (places : Footprint d) : Snapshot d where
  state := s.state
  input := s.inputPos
  head k := (tapeAt s.workTapes k.val).head
  places := places
  contents k p := cell (tapeAt s.workTapes k.val) p.val

def consistent {d : Desc} (s : Snapshot d) (reads : List (Option ℕ)) : Prop :=
  ∀ (k : Fin d.tapes) (watched : s.head k ∈ s.places k),
    reads[k.val]? = some (s.contents k ⟨s.head k, watched⟩)

def select {d : Desc} (x : List ℕ) (s : Snapshot d) (reads : List (Option ℕ)) : Act :=
  selectAct d s.state (inputSymbol x s.input) reads

/-- A newly observed address is determined only by a write at the old
head, its previous observation, or a fresh admissible value. -/
def update {d : Desc} (x : List ℕ) (s : Snapshot d) (act : Act)
    (places : Footprint d) (revealed : Contents places) : Snapshot d where
  state := act.state
  input := moveInput s.input (inputSymbol x s.input) act.inputTape
  head k := s.head k + displacement (actAt act.workTapes k.val).2
  places := places
  contents k p :=
    let old := if known : p.val ∈ s.places k then s.contents k ⟨p.val, known⟩ else revealed k p
    if p.val = s.head k then (actAt act.workTapes k.val).1.getD old else old

def revealedAdmitted {d : Desc} (As : Alphabets) (places : Footprint d)
    (revealed : Contents places) : Prop :=
  ∀ k p, revealed k p ∈ As[k.val]?.getD ∅

abbrev Policy (d : Desc) := Snapshot d → List (Option ℕ) → Footprint d
end PvsNP.NativeMovingFootprint


