-- Prove2me | Definitions.hex_00.hex_70.Def_SscWordFold
-- name    : SscWordFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:09.298588+00:00
-- url     : https://prove2.me/theorems/00708177-0267-5b57-bf09-138a57f84e4d
-- title:
--   Indexed folds on a word register
-- statement:
--   Runs a word routine on each index while saving the original input and proves exactness from a bound on the actual accumulator.

import Definitions.hex_1d.hex_44.Def_SscWordTabulation
import Definitions.hex_ed.hex_11.Def_SscWordIteration

namespace Ssc.WordCode.WordFold

open WordFunction WordRecords WordIteration

def frame {n} (s : Store n) (i : ℕ) (x : List Bool) := framed (natWord i) (framed x (packed s))

def args {n : ℕ} (raw : List Bool) : Store (n+2) :=
  Fin.cons (start raw) (Fin.cons (start (rest raw)) (fun j=>D1.PackingPair.index j.val (rest (rest raw))))

def advance {n} (f : Store (n+2)→List Bool) (raw : List Bool) :=
  framed (start raw++[true]) (framed (f (args raw)) (rest (rest raw)))

def update {n} {f : Store (n+2)→List Bool} (F : Routine f) : Routine (fun s : Store 1=>advance f (s 0)) := by
  let x := argument (0:Fin 1)
  let i := firstWord x
  let a := firstWord (tailWords x)
  let saved := tailWords (tailWords x)
  let q : ∀j : Fin (n+2),Routine (fun s : Store 1=>args (s 0) j) :=
    Fin.cases i (fun k=>Fin.cases a (fun j=>selectWord saved (constant j.val)) k)
  exact framedWord (join i (literal [true])) (framedWord (compose F q) saved)

theorem read {n} (s : Store n) (i : ℕ) (x : List Bool) :
    args (frame s i x)=Fin.cons (natWord i) (Fin.cons x s) := by
  have fields : (fun j : Fin n=>D1.PackingPair.index j.val (packed s))=s :=
    funext (D1.PackingScore.atIndex s)
  simp only [args,frame,(split ..).1,(split ..).2,fields]

theorem next {n} (f : Store (n+2)→List Bool) (s : Store n) (i : ℕ) (x : List Bool) :
    advance f (frame s i x)=frame s (i+1) (f (Fin.cons (natWord i) (Fin.cons x s))) := by
  rw [advance,read]; simp only [frame,(split ..).1,(split ..).2]
  have inc : natWord i++[true]=natWord (i+1) := (List.replicate_add i 1 true).symm
  rw [inc]

theorem frameSize {n} (s : Store n) (i : ℕ) (x : List Bool) :
    (frame s i x).length=2*i+2*x.length+(packed s).length+2 := by
  simp [frame,framed]; omega

def limit {n} (s : Store n) (d c : ℕ) := 2*d+2*c+(packed s).length+2

def run {n} (f : Store (n+2)→List Bool) (s : Store n) (x : List Bool) (d c : ℕ) :=
  start (rest (repeated (advance f) (limit s d c) d (frame s 0 x)))

def routine {n} {f : Store (n+2)→List Bool} {x : Store n→List Bool} {d c : Store n→ℕ}
    (F : Routine f) (X : Routine x) (D : Number d) (C : Number c) :
    Routine (fun s=>run f s (x s) (d s) (c s)) := by
  let init := framedWord (constant 0) (framedWord X (packStore n))
  let bound := plus (plus (plus (times (constant 2) D) (times (constant 2) C)) (size (packStore n))) (constant 2)
  exact firstWord (tailWords (iterateWithin (update F) init bound D))

/-- A size proof only concerns the accumulator on the actual trace. The machine still
runs in polynomial time on arbitrary words, including malformed frames. -/
theorem trace {n} (f : Store (n+2)→List Bool) (s : Store n) (u : ℕ→List Bool) (d c : ℕ)
    (nextVal : ∀i<d,f (Fin.cons (natWord i) (Fin.cons (u i) s))=u (i+1))
    (bounded : ∀i≤d,(u i).length≤c) : run f s (u 0) d c=u d := by
  have chain (k i : ℕ) (room : i+k≤d) :
      repeated (advance f) (limit s d c) k (frame s i (u i))=frame s (i+k) (u (i+k)) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have hi : i<d := by omega
      have hlen := bounded (i+1) (by omega)
      have fits : (frame s (i+1) (u (i+1))).length≤limit s d c := by rw [frameSize]; unfold limit; omega
      rw [repeated,next,nextVal i hi,List.take_of_length_le fits,ih (i+1) (by omega)]
      rw [show i+1+k=i+(k+1) by omega]
  rw [run,chain d 0 (by omega),Nat.zero_add]
  simp only [frame,(split ..).1,(split ..).2]

end Ssc.WordCode.WordFold


