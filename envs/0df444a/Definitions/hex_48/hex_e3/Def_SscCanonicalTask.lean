-- Prove2me | Definitions.hex_48.hex_e3.Def_SscCanonicalTask
-- name    : SscCanonicalTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:43.6128+00:00
-- url     : https://prove2.me/theorems/48e34af2-8b5c-54a3-9c2b-dfd8c92d98db
-- title:
--   A machine for canonicality tests
-- statement:
--   Run each cover query on the shared machine and combine their Boolean answers.

import Definitions.hex_14.hex_2e.Def_SscCoverTests
import Definitions.hex_71.hex_e9.Def_SscCoverQuerySize
import Definitions.hex_d0.hex_7d.Def_SscTapeShield

namespace Ssc.CanonicalTask

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverTests CoverQueryTask

def savedState (S : List Bool) (z : ℕ) (bad : Bool) := rawWords S (natWord z) [bad]
def queries (ctx s : List Bool) := (entry ctx 1).length+tally (entry ctx 1).length (atBit (entry s 0))+1
def marker (i N : ℕ) : List Bool := if i<N then [true] else []
def point (ctx S : List Bool) (z N : ℕ) (bad : Bool) :=
  threeWords ctx (savedState S z bad) (marker z N)

def initialState (s : State) := threeWords (s 0) (savedState (s 1) 0 false) [true]
def initialStateCode : ∀i,Routine (fun s=>initialState s i) :=
  arguments (argument 0) (triple (argument 1) (constant 0) (literal [false])) (literal [true])

noncomputable def prepare (s : State) :=
  let ctx := s 0
  let st := s 1
  let N := (entry ctx 0).length
  let M := (entry ctx 1).length
  let req := generate N M (entry ctx 2) (entry st 0) (entry st 1).length
  threeWords (framed ctx st) req []

noncomputable def prepareCode : ∀i,Routine (fun s=>prepare s i) :=
  let ctx := argument (0:Fin 3)
  let st := argument (1:Fin 3)
  let q := question (size (arg ctx 0)) (size (arg ctx 1)) (arg ctx 2) (arg st 0) (size (arg st 1))
  arguments (framedWord ctx st) q (literal [])

noncomputable def follow (s : State) :=
  let ctx := start (s 0)
  let st := rest (s 0)
  let z := (entry st 1).length+1
  let bad := BinaryMagnitude.top (entry st 2) || BinaryMagnitude.top (s 1)
  threeWords ctx (savedState (entry st 0) z bad) (marker z (queries ctx st))

noncomputable def followCode : ∀i,Routine (fun s=>follow s i) := by
  let ctx := firstWord (argument (0:Fin 3))
  let st := tailWords (argument (0:Fin 3))
  let z := plus (size (arg st 1)) (constant 1)
  let m := size (arg ctx 1)
  let N := plus (plus m (ones (arg st 0) m)) (constant 1)
  let bad := disj (BinaryMagnitude.front (arg st 2)) (BinaryMagnitude.front (argument (1:Fin 3)))
  let next := triple (arg st 0) z bad
  let gate := whenTrue (strict z N) (literal [true]) (literal [])
  apply arguments ctx next (gate.convert (fun s=>by simp only [marker,queries,decide_eq_true_eq]; congr! 6))

def acceptState (s : State) := threeWords (s 0) [!BinaryMagnitude.top (entry (s 1) 2)] []
def acceptCode : ∀i,Routine (fun s=>acceptState s i) :=
  arguments (argument 0) (neg (BinaryMagnitude.front (arg (argument 1) 2))) (literal [])

noncomputable def body (alu : BinaryMagnitude.Sound) := TapeTask.sequence (transform prepareCode)
  (TapeTask.sequence (TapeCall.shield (program alu)) (transform followCode))
noncomputable def test (alu : BinaryMagnitude.Sound) := TapeTask.sequence (transform initialStateCode)
  (TapeTask.sequence (TapeTask.loop (body alu)) (transform acceptCode))

def count {n m : ℕ} (S : Finset (Fin m)) (_sets : Fin m→Finset (Fin n)) := m+S.card+1
def yes {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  let q := atNumber sets S z
  decide (0<(solutions sets q.window q.allowed q.quota).card)
def bad {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  (List.range z).any (yes sets S)

theorem successor {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :
    bad sets S (z+1)=(bad sets S z || yes sets S z) := by simp [bad,List.range_succ]

theorem asked {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :
    prepare (point (context sets) (write S) z (count S sets) (bad sets S z))=
      TapeCall.wrapped (threeWords (context sets) (serialize (atNumber sets S z)) []) (savedState (write S) z (bad sets S z)) := by
  have q := correct sets S z
  simp only [prepare,point,savedState,context,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atZero,atOne,atTwo,lengthNat,q]
  funext i; fin_cases i <;> rfl

theorem delivered {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :
    follow (TapeCall.wrapped (threeWords (context sets) [yes sets S z] []) (savedState (write S) z (bad sets S z)))=
      point (context sets) (write S) (z+1) (count S sets) (bad sets S (z+1)) := by
  have mask := cardEq S
  simp only [follow,TapeCall.wrapped,Function.update_self,Function.update_of_ne (by decide : (1:Fin 3)≠0),
    queries,context,point,savedState,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).1,(split ..).2,
    atZero,atOne,atTwo,lengthNat,BinaryMagnitude.top,List.headD_cons,mask,count,successor]

end Ssc.CanonicalTask


