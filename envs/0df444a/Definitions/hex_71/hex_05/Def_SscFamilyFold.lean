-- Prove2me | Definitions.hex_71.hex_05.Def_SscFamilyFold
-- name    : SscFamilyFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:53.692648+00:00
-- url     : https://prove2.me/theorems/71051564-661e-5432-9466-e2e48c21417a
-- title:
--   Visiting small members in order
-- statement:
--   Apply a supplied visitor to each successive small member without storing the list.

import Definitions.hex_7d.hex_bd.Def_SscCursorTask

namespace Ssc.FamilyFold

open D1 WordCode WordFunction WordRecords TapeTask

def layout (cursor env : List Bool) := framed cursor env
def frame (cfg cur acc tag : List Bool) := threeWords cfg (framed cur acc) tag
def initialState (s : State) := frame (s 0) (s 1) (s 2) [true]
def firstCode : Columns initialState := arguments (argument 0) (framedWord (argument 1) (argument 2)) (literal [true])
def finalState (s : State) := threeWords (s 0) [] (rest (s 1))
def endCode : Columns finalState := arguments (argument 0) (literal []) (tailWords (argument 1))

def visitInput (s : State) := threeWords (framed (rest (s 0)) (start (s 0))) (start (s 1)) (rest (s 1))
def visitCode : Columns visitInput := arguments
  (framedWord (tailWords (argument 0)) (firstWord (argument 0))) (firstWord (argument 1)) (tailWords (argument 1))

def intermediate (s : State) := frame (layout (rest (s 0)) (start (s 0))) (s 1) (s 2) [true]
def continueCode : Columns intermediate := arguments (framedWord (tailWords (argument 0)) (firstWord (argument 0)))
  (framedWord (argument 1) (argument 2)) (literal [true])

def cursorInput (s : State) := threeWords (framed (start (s 0)) (framed (rest (s 0)) (rest (s 1)))) (start (s 1)) []
def cursorCode : Columns cursorInput := arguments
  (framedWord (firstWord (argument 0)) (framedWord (tailWords (argument 0)) (tailWords (argument 1))))
  (firstWord (argument 1)) (literal [])

def afterCursor (s : State) :=
  let cursor := start (s 0)
  let env := start (rest (s 0))
  let acc := rest (rest (s 0))
  let tag : List Bool := if BinaryMagnitude.top (s 1) then [true] else []
  frame (layout cursor env) ((s 1).drop 1) acc tag

def advanceCode : Columns afterCursor :=
  let tag := whenTrue (BinaryMagnitude.front (argument (1:Fin 3))) (literal [true]) (literal [])
  arguments (framedWord (firstWord (argument 0)) (firstWord (tailWords (argument 0))))
    (framedWord (BinaryMagnitude.skip (argument 1) (constant 1)) (tailWords (tailWords (argument 0)))) tag

noncomputable def body (P V : Program) := sequence (invoke visitCode continueCode V)
  (invoke cursorCode advanceCode (CursorTask.program P))
noncomputable def program (P V : Program) := drive firstCode endCode (body P V)

variable (cursor env cur acc : List Bool)

theorem visit (tag : List Bool) : visitInput (frame (layout cursor env) cur acc tag)=
    TapeCall.wrapped (threeWords env cur acc) cursor := by
  funext k; fin_cases k <;> simp [visitInput,frame,layout,threeWords,TapeCall.wrapped,(split ..).1,(split ..).2]

theorem visited : intermediate (TapeCall.wrapped (threeWords env cur acc) cursor)=frame (layout cursor env) cur acc [true] := by
  simp [intermediate,frame,threeWords,TapeCall.wrapped,layout,(split ..).1,(split ..).2,Function.update_of_ne]

theorem ask (tag : List Bool) : cursorInput (frame (layout cursor env) cur acc tag)=
    TapeCall.wrapped (threeWords cursor cur []) (framed env acc) := by
  funext k; fin_cases k <;> simp [cursorInput,frame,layout,threeWords,TapeCall.wrapped,(split ..).1,(split ..).2]

def nextMask {m : ℕ} : Option (Finset (Fin m))→List Bool
  | none => []
  | some S => SetMask.write S
def nextFlag {m : ℕ} : Option (Finset (Fin m))→List Bool
  | none => []
  | some _ => [true]

theorem fed {m : ℕ} (r : Option (Finset (Fin m))) :
    afterCursor (TapeCall.wrapped (threeWords cursor (CursorWord.packOpt r) []) (framed env acc))=
    frame (layout cursor env) (nextMask r) acc (nextFlag r) := by
  cases r <;> simp [afterCursor,frame,layout,threeWords,TapeCall.wrapped,Function.update_of_ne,
    CursorWord.packOpt,nextMask,nextFlag,BinaryMagnitude.top,(split ..).1,(split ..).2]

theorem complete (cfg a : List Bool) : finalState (frame cfg [] a [])=threeWords cfg [] a := by
  simp only [finalState,frame,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).2]

end Ssc.FamilyFold


