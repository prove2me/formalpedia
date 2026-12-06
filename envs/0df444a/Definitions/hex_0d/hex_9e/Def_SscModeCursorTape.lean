-- Prove2me | Definitions.hex_0d.hex_9e.Def_SscModeCursorTape
-- name    : SscModeCursorTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:54.949698+00:00
-- url     : https://prove2.me/theorems/0d9e5632-1885-50c1-baac-7096f97adee4
-- title:
--   A one-tape transition for exponent enumeration
-- statement:
--   The physical transition emits or expands a task, creates feasible children and preserves the rest of the frontier.

import Definitions.hex_bc.hex_af.Def_SscModeCursor
import Definitions.hex_9a.hex_de.Def_SscDirectoryOrder
import Definitions.hex_b2.hex_82.Def_SscChildMembership

namespace Ssc.D1.ModeCursorTape

open WordCode WordFunction WordRecords ModeCursor

def nums (xs : List ℕ) := stream (xs.map natWord) []
def entry (t : Task) := framed (nums t.tiers) (framed (natWord t.budget) (nums t.chosen))
def frontier (ts : List Task) := stream (ts.map entry) []
def emitted : Option (List ℕ)→List Bool
  | none => []
  | some xs => true::nums xs
def result (o : Option (List ℕ)) (s : List Task) := framed (emitted o) (frontier s)

def spawn (tiers path : List Bool) (budget weight x : ℕ) :=
  framed tiers (framed (natWord (budget-weight*x)) (path++framed (natWord x) []))

def advance (q : List Bool) :=
  let head := start q
  let ts := start head
  let b := (start (rest head)).length
  let pref := rest (rest head)
  let w := (start ts).length+1
  if q.length=0 then framed [] []
  else if ts.length=0 then framed (true::pref) (rest q)
  else framed [] (arrayWords (b/w+1) (spawn (rest ts) pref b w)++rest q)

variable {n : ℕ} {q z x : Store n→List Bool} {b w j : Store n→ℕ}

def pushWord (Z : Routine z) (X : Routine x) (B : Number b) (W : Number w) (J : Number j) :
    Routine (fun s=>spawn (z s) (x s) (b s) (w s) (j s)) :=
  framedWord Z (framedWord (ChildMembership.minus B (times W J)) (join X (framedWord J (literal []))))

noncomputable def moveWord (Q : Routine q) : Routine (fun s=>advance (q s)) := by
  let h := firstWord Q
  let ts := firstWord h
  let b := size (firstWord (tailWords h))
  let pref := tailWords (tailWords h)
  let w := plus (size (firstWord ts)) (constant 1)
  let more := pushWord (lift (tailWords ts)) (lift pref) (lift b) (lift w) (size (argument 0))
  let children := writeArray more (plus (quotient b w) (constant 1))
  let branch := framedWord (literal []) (join children (tailWords Q))
  let leaf := framedWord (join (literal [true]) pref) (tailWords Q)
  apply (whenTrue (eqTest (size Q) (constant 0)) (literal (framed [] []))
    (whenTrue (eqTest (size ts) (constant 0)) leaf branch)).convert
  intro s; simp only [advance,Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq]; rfl

theorem streamAppend {α : Type} (f : α→List Bool) (xs ys : List α) :
    stream ((xs++ys).map f) []=stream (xs.map f) []++stream (ys.map f) [] := by
  rw [List.map_append,DirectoryOrder.framedAppend]

theorem withDigit (xs : List ℕ) (i : ℕ) : nums (xs++[i])=nums xs++framed (natWord i) [] :=
  streamAppend natWord xs [i]

theorem queue (j : ℕ) (ts : List ℕ) (b : ℕ) (pref : List ℕ) :
    arrayWords (b/(j+1)+1) (spawn (nums ts) (nums pref) b (j+1))=frontier (children j ts b pref) := by
  unfold arrayWords frontier children
  rw [DirectoryOrder.framedMap,List.map_map]
  apply congrArg (fun ls=>stream ls [])
  apply List.map_congr_left; intro i _
  simp only [spawn,entry,child,withDigit,Function.comp_def]

theorem nonempty (x y : List Bool) : (framed x y).length≠0 := by simp [framed]

theorem correct (ts : List Task) : advance (frontier ts)=result (step ts).1 (step ts).2 := by
  cases ts with
  | nil => rfl
  | cons task tasks =>
    obtain ⟨tiers,b,pref⟩ := task
    change advance (framed (entry ⟨tiers,b,pref⟩) (frontier tasks))=_
    rw [advance,if_neg (nonempty _ _)]
    simp only [(split ..).1,(split ..).2,entry,lengthNat]
    cases tiers with
    | nil => rfl
    | cons j js =>
      change (if (framed (natWord j) (nums js)).length=0 then _ else _)=_
      rw [if_neg (nonempty _ _)]
      change framed [] (arrayWords (b/((start (framed (natWord j) (nums js))).length+1)+1)
        (spawn (rest (framed (natWord j) (nums js))) (nums pref) b ((start (framed (natWord j) (nums js))).length+1))++
        frontier tasks)=framed [] (frontier (children j js b pref++tasks))
      rw [(split ..).1,(split ..).2,lengthNat,queue]
      exact congrArg (framed []) (streamAppend entry _ _).symm

theorem numLength (xs : List ℕ) : (nums xs).length=2*xs.sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (framed (natWord x) (nums xs)).length=_
    simp only [framed,List.length_append,List.length_replicate,List.length_cons,lengthNat,ih,List.sum_cons]
    omega

end Ssc.D1.ModeCursorTape


