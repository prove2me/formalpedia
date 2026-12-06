-- Prove2me | Definitions.hex_10.hex_46.Def_SscStackMachine
-- name    : SscStackMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.605129+00:00
-- url     : https://prove2.me/theorems/10466ef6-5844-5b52-9550-da4a430c639f
-- title:
--   Finite Boolean-stack programs and their physical instruction table
-- statement:
--   A finite instruction either changes control or accesses one Boolean stack. The single-tape control scans delimited words and shifts their suffix for insertion or deletion.

import Definitions.hex_a1.hex_8b.Def_SscTapeInterval
import Definitions.hex_28.hex_9f.Def_SscInputs
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin

namespace Ssc.StackCode

instance : Fintype Symbol := ⟨{.blank, .zero, .one, .sep}, by intro x; cases x <;> simp⟩

/-- Only the selected Boolean stack is accessed in one instruction. All continuations
belong to the fixed finite control of the program. -/
inductive Op (Q : Type) where
  | push (value : Bool) (next : Q)
  | peek (empty zero one : Q)
  | pop (empty zero one : Q)
  deriving DecidableEq, Fintype

inductive Instr (k : ℕ) (Q : Type) where
  | halt
  | jump (next : Q)
  | access (which : Fin k) (op : Op Q)
  deriving DecidableEq, Fintype

abbrev Program (k : ℕ) (Q : Type) := Q → Instr k Q
abbrev Banks (k : ℕ) := Fin k → List Bool

def act {k : ℕ} {Q : Type} (i : Fin k) (op : Op Q) (s : Banks k) : Q × Banks k :=
  match op with
  | .push v q => (q,Function.update s i (v::s i))
  | .peek e z o => (match s i with | [] => e | false::_ => z | true::_ => o, s)
  | .pop e z o => (match s i with | [] => e | false::_ => z | true::_ => o, Function.update s i (s i).tail)

def exec {k : ℕ} {Q : Type} (P : Program k Q) (c : Q × Banks k) : Option (Q × Banks k) :=
  match P c.1 with
  | .halt => none
  | .jump q => some (q,c.2)
  | .access i op => some (act i op c.2)

def packRows (rows : List (List Bool)) : List Symbol :=
  rows.flatMap (fun row => row.map bit ++ [.sep])

def pack {k : ℕ} (s : Banks k) := packRows (List.ofFn s)

/-- Physical execution always starts each source instruction at the first stack.
The left and right ends of the record are blank, and each individual stack ends in a separator. -/
inductive Label (k : ℕ) (Q : Type) where
  | run (q : Q)
  | inputEnter (q : Q)
  | inputPick (q : Q)
  | inputRight (second : Bool) (q : Q)
  | inputWrite (second : Bool) (q : Q)
  | inputNext (q : Q)
  | sepAfter (remaining : Fin (k+1)) (q : Q)
  | sepWrite (remaining : Fin (k+1)) (q : Q)
  | seek (remaining : Fin (k+1)) (op : Op Q)
  | carry (x : Symbol) (q : Q)
  | carryRight (x : Symbol) (q : Q)
  | readNext (q : Q)
  | writePrevious (x : Symbol) (q : Q)
  | toSource (q : Q)
  | advanceSource (q : Q)
  | stepBack (q : Q)
  | rewind (q : Q)
  deriving DecidableEq, Fintype

abbrev Branch (k : ℕ) (Q : Type) := Option (Label k Q × Turing.TM0.Stmt Symbol)

def access {k : ℕ} {Q : Type} (op : Op Q) (x : Symbol) : Branch k Q :=
  match op with
  | .push b q => some (.carry (bit b) q,.write x)
  | .peek e z o => match x with
    | .sep => some (.stepBack e,.write x)
    | .zero => some (.stepBack z,.write x)
    | .one => some (.stepBack o,.write x)
    | .blank => none
  | .pop e z o => match x with
    | .sep => some (.stepBack e,.write x)
    | .zero => some (.readNext z,.move .right)
    | .one => some (.readNext o,.move .right)
    | .blank => none

def symbolPair : Symbol → Bool × Bool
  | .blank => (false,false)
  | .zero => (false,true)
  | .one => (true,false)
  | .sep => (true,true)

def transition {k : ℕ} {Q : Type} (P : Program k Q) (state : Label k Q) (x : Symbol) : Branch k Q :=
  match state with
  | .inputEnter q => some (.inputPick q,.move .left)
  | .inputPick q =>
    if x = .blank then some (.sepAfter ⟨k-1,by omega⟩ q,.write .sep)
    else some (.inputRight (symbolPair x).2 q,.write (bit (symbolPair x).1))
  | .inputRight b q => some (.inputWrite b q,.move .right)
  | .inputWrite b q => some (.inputNext q,.write (bit b))
  | .inputNext q => some (.inputPick q,.move .right)
  | .sepAfter j q => if j.val=0 then some (.rewind q,.move .left)
    else some (.sepWrite ⟨j.val-1,by omega⟩ q,.move .right)
  | .sepWrite j q => some (.sepAfter j q,.write .sep)
  | .run q => match P q with
    | .halt => none
    | .jump r => some (.run r,.write x)
    | .access i op => some (.seek i.castSucc op,.write x)
  | .seek j op =>
    if j.val=0 then access op x
    else if x=.sep then some (.seek ⟨j.val-1,by omega⟩ op,.move .right)
    else if x=.blank then none else some (.seek j op,.move .right)
  | .carry a q =>
    if x=.blank then some (.stepBack q,.write a) else some (.carryRight x q,.write a)
  | .carryRight x q => some (.carry x q,.move .right)
  | .readNext q => some (.writePrevious x q,.move .left)
  | .writePrevious a q =>
    if a=.blank then some (.stepBack q,.write a) else some (.toSource q,.write a)
  | .toSource q => some (.advanceSource q,.move .right)
  | .advanceSource q => some (.readNext q,.move .right)
  | .stepBack q => some (.rewind q,.move .left)
  | .rewind q =>
    if x=.blank then some (.run q,.move .right) else some (.rewind q,.move .left)

/-- A numbering of the physical control. Its choice is independent of every input. -/
structure Numbering (k : ℕ) (Q : Type) where
  count : ℕ
  states : Label k Q ≃ Fin (count+1)

def machine {k : ℕ} {Q : Type} (P : Program k Q) (N : Numbering k Q) : Machine N.count :=
  fun q x => (transition P (N.states.symm q) x).map (fun s => (N.states s.1,s.2))

def cfg {k : ℕ} {Q : Type} (N : Numbering k Q) (s : Label k Q) (left right : List Symbol) (p : ℤ) :
    Cfg N.count × ℤ := (⟨N.states s,Turing.Tape.mk₂ left right⟩,p)

/-- The designated entry label is numbered zero, as required by TM0.init. -/
noncomputable def numberingAt {k : ℕ} {Q : Type} [Fintype Q] (initial : Label k Q) : Numbering k Q := by
  classical
  letI : Nonempty (Label k Q) := ⟨initial⟩
  let n := Fintype.card (Label k Q) - 1
  have h : Fintype.card (Label k Q) = n + 1 := by
    have := Fintype.card_pos (α := Label k Q)
    dsimp [n]
    omega
  let e := Fintype.equivFinOfCardEq h
  exact ⟨n, e.trans (Equiv.swap (e initial) 0)⟩

@[simp] theorem numbering_entry {k : ℕ} {Q : Type} [Fintype Q] (initial : Label k Q) :
    (numberingAt initial).states initial = 0 := by
  classical
  exact Equiv.swap_apply_left _ _

/-- A program trace with its maximum packed length. Each link executes one specified stack
instruction. The concrete TM simulation below counts the moves and writes of those links. -/
inductive Run {k : ℕ} {Q : Type} (P : Program k Q) (B : ℕ) :
    (Q × Banks k) → ℕ → (Q × Banks k) → Prop
  | stop (c) (bounded : (pack c.2).length ≤ B) : Run P B c 0 c
  | next {c d e t} (bounded : (pack c.2).length ≤ B) (step : exec P c = some d)
      (tail : Run P B d t e) : Run P B c (t+1) e
end Ssc.StackCode


