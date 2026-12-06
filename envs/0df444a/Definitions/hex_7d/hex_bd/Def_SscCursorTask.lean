-- Prove2me | Definitions.hex_7d.hex_bd.Def_SscCursorTask
-- name    : SscCursorTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:29.894749+00:00
-- url     : https://prove2.me/theorems/7dbd9dc5-d620-528d-b0a0-0a703ec951b5
-- title:
--   Machine for successor queries
-- statement:
--   Scan the available pivot positions and call the supplied membership machine.

import Definitions.hex_62.hex_a4.Def_SscCursorWord
import Definitions.hex_b3.hex_24.Def_SscTapeFolds

namespace Ssc.CursorTask

open D1 WordCode WordFunction WordRecords SetMask CursorWord TapeTask CoverTests CoverQueryTask

def config (ctx : List Bool) (ell : ℕ) := framed ctx (natWord ell)
def scratch (s : List Bool) (i : ℕ) (chosen : List Bool) := rawWords s (natWord i) chosen
def flagAt (step width : ℕ) : List Bool := if step<width+1 then [true] else []

def firstState (s : State) := threeWords (s 0) (scratch (s 1) 0 []) [true]
def firstCode : Columns firstState := arguments (argument 0)
  (triple (argument 1) (constant 0) (literal [])) (literal [true])

def askState (s : State) :=
  let frame := s 0
  let rec_ := s 1
  threeWords (framed (start frame) (framed (rest frame) rec_))
    (CursorWord.request (rest frame).length (entry rec_ 0) (entry rec_ 1).length) []

noncomputable def askCode : Columns askState :=
  let frame := argument (0:Fin 3)
  let rec_ := argument (1:Fin 3)
  arguments (framedWord (firstWord frame) (framedWord (tailWords frame) rec_))
    (reqWord (size (tailWords frame)) (arg rec_ 0) (size (arg rec_ 1))) (literal [])

def takeState (s : State) :=
  let ctx := start (s 0)
  let saved := rest (s 0)
  let ell := start saved
  let rec_ := rest saved
  let cur := entry rec_ 0
  let i := (entry rec_ 1).length
  let selected := choice (entry rec_ 2) i (allowed ell.length cur i) (BinaryMagnitude.top (s 1))
  threeWords (framed ctx ell) (scratch cur (i+1) selected) (flagAt (i+1) cur.length)

noncomputable def takeCode : Columns takeState := by
  let frame := argument (0:Fin 3)
  let saved := tailWords frame
  let ell := firstWord saved
  let rec_ := tailWords saved
  let cur := arg rec_ 0
  let i := size (arg rec_ 1)
  let next := plus i (constant 1)
  let selected := chooseWord (arg rec_ 2) i (goodWord (size ell) cur i) (BinaryMagnitude.front (argument (1:Fin 3)))
  let gate := whenTrue (strict next (plus (size cur) (constant 1))) (literal [true]) (literal [])
  apply arguments (framedWord (firstWord frame) ell) (triple cur next selected)
    (gate.convert (fun s=>by simp only [flagAt,decide_eq_true_eq]))

def doneState (s : State) := threeWords (s 0) (result (entry (s 1) 0) (entry (s 1) 2)) []
noncomputable def doneCode : Columns doneState :=
  arguments (argument 0) (finishWord (arg (argument 1) 0) (arg (argument 1) 2)) (literal [])

noncomputable def stepper (P : TapeTask.Program) := invoke askCode takeCode P
noncomputable def program (P : TapeTask.Program) := drive firstCode doneCode (stepper P)

abbrev active {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) := FamilyCursor.test (small F ell) S
def record {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :=
  scratch (write S) i (opt (FamilyCursor.first (active F ell S) i))
def node {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :=
  threeWords (config ctx ell) (record F ell S i) (flagAt i m)
def carry {m : ℕ} (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) := framed (natWord ell) (record F ell S i)
def input {m : ℕ} (ctx : List Bool) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :=
  threeWords ctx (write (candidate ell S i)) []
def answer {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :=
  threeWords ctx [decide (candidate ell S i∈F)] []

theorem initial {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) :
    firstState (threeWords (config ctx ell) (write S) [])=node ctx F ell S 0 := by
  simp [firstState,node,record,FamilyCursor.first,opt,flagAt,threeWords]

theorem ask {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :
    askState (node ctx F ell S i)=TapeCall.wrapped (input ctx ell S i) (carry F ell S i) := by
  simp only [askState,node,record,config,scratch,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,
    (split ..).1,(split ..).2,atZero,atOne,lengthNat,askEq]
  funext k; fin_cases k <;> rfl

theorem take {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) (i : ℕ) :
    takeState (TapeCall.wrapped (answer ctx F ell S i) (carry F ell S i))=node ctx F ell S (i+1) := by
  have pick := chose F ell S i
  simp only [takeState,TapeCall.wrapped,answer,carry,node,config,record,scratch,threeWords,Function.update_self,
    Function.update_of_ne (by decide : (1:Fin 3)≠0),Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).1,(split ..).2,
    atZero,atOne,atTwo,BinaryMagnitude.top,List.headD_cons,lengthNat,show (write S).length=m by simp [write]]
  rw [pick]

theorem finalState {m : ℕ} (ctx : List Bool) (F : Family m) (ell : ℕ) (S : Finset (Fin m)) :
    doneState (node ctx F ell S (m+1))=threeWords (config ctx ell) (packOpt (FamilyCursor.next (small F ell) S)) [] := by
  simp only [doneState,node,record,scratch,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atZero,atTwo,
    active,ended]

end Ssc.CursorTask


