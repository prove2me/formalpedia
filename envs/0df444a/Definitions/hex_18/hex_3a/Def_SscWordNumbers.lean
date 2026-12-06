-- Prove2me | Definitions.hex_18.hex_3a.Def_SscWordNumbers
-- name    : SscWordNumbers
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:09.871395+00:00
-- url     : https://prove2.me/theorems/183a71dc-5024-586d-b519-3579eb543acc
-- title:
--   Numerical and record operations with verified programs
-- statement:
--   Composes canonical unary arithmetic, comparisons, length, selection, bounded power and access to framed records.

import Definitions.hex_bb.hex_69.Def_SscWordArguments
import Definitions.hex_a9.hex_6e.Def_SscUnaryDivision
import Definitions.hex_74.hex_5d.Def_SscWordRecords
import Definitions.hex_b1.hex_8f.Def_SscIndexedMap

namespace Ssc.WordCode.WordFunction

open WordProcedure WordRecords

def natWord (n : ℕ) := List.replicate n true
abbrev Number {n : ℕ} (f : Store n→ℕ) := Routine (fun x=>natWord (f x))
abbrev Truth {n : ℕ} (f : Store n→Bool) := Routine (fun x=>[f x])

@[simp] theorem lengthNat (n : ℕ) : (natWord n).length=n := List.length_replicate

theorem copiesNat (m n : ℕ) : BinaryWord.copies (natWord m) n=natWord (n*m) := by
  induction n with
  | zero => simp [BinaryWord.copies,natWord]
  | succ n ih =>
    rw [BinaryWord.copies_succ,ih,Nat.succ_mul]
    rw [Nat.add_comm (n*m) m]
    exact (List.replicate_add ..).symm

variable {n : ℕ} {x y : Store n→List Bool} {a b c : Store n→ℕ} {p q : Store n→Bool}

def constant (v : ℕ) : Number (fun _ : Store n=>v) := literal (natWord v)

def join (X : Routine x) (Y : Routine y) : Routine (fun s=>x s++y s) := two (checked (binary BinaryWord.cat)) X Y

def size (X : Routine x) : Number (fun s=>(x s).length) :=
  (two (checked (binary BinaryWord.broadcast)) (literal [true]) X).convert (fun s=>by
    change BinaryWord.copies (natWord 1) (x s).length=_
    rw [copiesNat,Nat.mul_one])

def plus (A : Number a) (B : Number b) : Number (fun s=>a s+b s) :=
  (join A B).convert (fun s=>(List.replicate_add ..).symm)

def times (A : Number a) (B : Number b) : Number (fun s=>a s*b s) :=
  (two (checked (binary BinaryWord.broadcast)) B A).convert (fun s=>by
    change BinaryWord.copies (natWord (b s)) (natWord (a s)).length=_
    rw [lengthNat,copiesNat])

def quotient (A : Number a) (B : Number b) : Number (fun s=>a s/b s) :=
  (two (checked UnaryDivision.divide) A B).convert (fun s=>by
    change natWord ((natWord (a s)).length/(natWord (b s)).length)=_
    simp)

def remainder (A : Number a) (B : Number b) : Number (fun s=>a s%b s) :=
  (two (checked UnaryDivision.modulo) A B).convert (fun s=>by
    change natWord ((natWord (a s)).length%(natWord (b s)).length)=_
    simp)

def leTest (A : Number a) (B : Number b) : Truth (fun s=>decide (a s≤b s)) :=
  (two (checked UnaryArithmetic.atMost) A B).convert (fun s=>by
    change [decide ((natWord (a s)).length≤(natWord (b s)).length)]=_
    simp)

def eqTest (A : Number a) (B : Number b) : Truth (fun s=>decide (a s=b s)) :=
  (two (checked D1.PackingMachine.equalLength) A B).convert (fun s=>by
    change [decide ((natWord (a s)).length=(natWord (b s)).length)]=_
    simp)

def whenTrue (P : Truth p) (X : Routine x) (Y : Routine y) : Routine (fun s=>if p s then x s else y s) :=
  (three (checked D1.PackingMachine.chooseWord) P Y X).convert (fun s=>by rfl)

def smaller (A : Number a) (B : Number b) : Number (fun s=>min (a s) (b s)) :=
  (whenTrue (leTest A B) A B).convert (fun s=>by by_cases h : a s≤b s <;> simp [h,min_def])

def larger (A : Number a) (B : Number b) : Number (fun s=>max (a s) (b s)) :=
  (whenTrue (leTest A B) B A).convert (fun s=>by by_cases h : a s≤b s <;> simp [h,max_def])

def powerOp := exportWord (n:=3) (t:=1) UnaryDivision.powerCode 3

theorem powerSize (x : Store 3) :
    (powerOp.eval x).length=min (x 2).length ((x 0).length^(x 1).length) :=
  UnaryDivision.power (initial 1 x)

def cappedPower (A : Number a) (B : Number b) (C : Number c) : Number (fun s=>min (c s) (a s^b s)) :=
  (size (three (checked powerOp) A B C)).convert (fun s=>by
    change natWord ((powerOp.eval ![natWord (a s),natWord (b s),natWord (c s)]).length)=_
    rw [powerSize]; simp)

def firstWord (X : Routine x) : Routine (fun s=>start (x s)) := one (checked headOp) X

def tailWords (X : Routine x) : Routine (fun s=>rest (x s)) := one (checked restOp) X

def framedWord (X : Routine x) (Y : Routine y) : Routine (fun s=>framed (x s) (y s)) :=
  (join (one (checked packOp) X) Y).convert (fun s=>by
    change framed (x s) []++y s=_
    simp [framed,List.append_assoc])

def selectWord (X : Routine x) (A : Number a) : Routine (fun s=>start (skipWords (a s) (x s))) :=
  (two (checked get) X A).convert (fun s=>by
    change start (skipWords (natWord (a s)).length (x s))=_
    rw [lengthNat])

end Ssc.WordCode.WordFunction


