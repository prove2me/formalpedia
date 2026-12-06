-- Prove2me | Definitions.hex_ed.hex_11.Def_SscWordIteration
-- name    : SscWordIteration
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:41.084245+00:00
-- url     : https://prove2.me/theorems/ed11c238-70d0-56c4-aef8-21fae4159b18
-- title:
--   Bounded iteration of a polynomial word routine
-- statement:
--   Iterates a word function within a polynomial storage bound and verifies its action on a prefix of serialized records.

import Definitions.hex_18.hex_3a.Def_SscWordNumbers

namespace Ssc.WordCode.WordIteration

open WordFunction WordProcedure Resources

variable {f : List Bool→List Bool} (F : Routine (fun s : Store 1=>f (s 0)))

def advance : WordProcedure.Command 3 (max F.width 9) := WordProcedure.sequence [
  call (F.op.place (Fin.castLEEmb (le_max_left ..))) 0 ![0],
  call (WordLimit.takePrefix.place (Fin.castLEEmb (le_max_right ..))) 0 ![0,1]]

theorem step (s : Store 3) : (advance F).eval s=Function.update s 0 ((f (s 0)).take (s 1).length) := by
  funext j; fin_cases j <;> simp (disch := decide) [advance,Operation.place,WordLimit.takePrefix,operation,F.runs,Function.update_of_ne]

def loop := counted 2 (advance F) (fun s=>by rw [step]; rfl) 0 (by
  intro B s big fit j
  rw [step,Nat.add_zero]
  by_cases eq : j=0
  · subst j; rw [Function.update_self,List.length_take]; exact (min_le_left ..).trans (fit 1)
  · rw [Function.update_of_ne eq]; exact fit j)

def repeated (f : List Bool→List Bool) (cap : ℕ) : ℕ→List Bool→List Bool
  | 0,x => x
  | n+1,x => repeated f cap n ((f x).take cap)

theorem after (fuel : List Bool) (s : Store 3) :
    iterate 2 (advance F).eval fuel s 0=repeated f (s 1).length fuel.length (s 0) := by
  induction fuel generalizing s with
  | nil => rfl
  | cons b bs ih =>
    let a := Function.update s (2:Fin 3) bs
    let t := (advance F).eval a
    change iterate 2 (advance F).eval bs t 0=_
    rw [ih]
    have cap : t 1=s 1 := by rw [show t=(advance F).eval a from rfl,step]; rfl
    have out : t 0=(f (s 0)).take (s 1).length := by rw [show t=(advance F).eval a from rfl,step]; rfl
    rw [cap,out]; rfl

def evaluate : Routine (fun s : Store 3=>repeated f (s 1).length (s 2).length (s 0)) :=
  checked (operation (loop F) (Function.Embedding.refl (Fin 3)) 0
    (fun s=>repeated f (s 1).length (s 2).length (s 0)) (fun s=>after F (s 2) s))

def iterateWithin {n} {x : Store n→List Bool} {c d : Store n→ℕ} (X : Routine x) (C : Number c) (D : Number d) :
    Routine (fun s=>repeated f (c s) (d s) (x s)) :=
  (three (evaluate F) X C D).convert (fun s=>by
    change repeated f (natWord (c s)).length (natWord (d s)).length (x s)=_
    rw [lengthNat,lengthNat])

theorem suffix {α : Type} (f : List Bool→List Bool) (cons : α→List Bool→List Bool)
    (read : ∀a xs,f (cons a xs)=xs) (keep : ∀a (xs : List Bool),xs.length≤(cons a xs).length)
    (xs : List α) (tail : List Bool) (i cap : ℕ) (valid : i≤xs.length) (budget : (xs.foldr cons tail).length≤cap) :
    repeated f cap i (xs.foldr cons tail)=(xs.drop i).foldr cons tail := by
  induction xs generalizing i with
  | nil =>
    have z : i=0 := by simpa using valid
    simp [z,repeated]
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have shorter := (keep a (xs.foldr cons tail)).trans budget
      rw [List.foldr_cons,repeated,read,List.take_of_length_le shorter]
      exact ih i (by simpa using valid) shorter

end Ssc.WordCode.WordIteration


