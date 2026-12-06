-- Prove2me | Definitions.hex_60.hex_0d.Def_SscFrameExpr
-- name    : SscFrameExpr
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:53.926765+00:00
-- url     : https://prove2.me/theorems/600d7c57-fe6f-5730-9019-3b6b16b7e2d4
-- title:
--   Polynomial-time tape field expressions
-- statement:
--   Read, update, and serialize a fixed collection of fields with verified finite-register routines.

import Definitions.hex_6e.hex_70.Def_SscWordInputs
import Definitions.hex_26.hex_2a.Def_SscWordBounded

namespace Ssc.WordCode.FrameExpr

open WordFunction WordRecords

/-- A word expression and its polynomial finite-register implementation. -/
structure Expr (n : ℕ) where
  value : Store n → List Bool
  code : Routine value

def ofRoutine {n f} (p : @Routine n f) : Expr n := ⟨f,p⟩

variable {n : ℕ}

def literal (w : List Bool) : Expr n := ofRoutine (WordFunction.literal w)
def argument (j : Fin n) : Expr n := ofRoutine (WordFunction.argument j)
def atField (x : Expr n) (j : ℕ) : Expr n := ofRoutine (selectWord x.code (constant j))
def frame (x y : Expr n) : Expr n := ofRoutine (framedWord x.code y.code)
def append (x y : Expr n) : Expr n := ofRoutine (join x.code y.code)
def first (x : Expr n) : Expr n := ofRoutine (firstWord x.code)
def rest (x : Expr n) : Expr n := ofRoutine (tailWords x.code)
def number (j : ℕ) : Expr n := ofRoutine (constant j)
def inc (x : Expr n) : Expr n := ofRoutine (plus (size x.code) (constant 1))
def twice (x : Expr n) : Expr n := ofRoutine (times (constant 2) (size x.code))

def pack : List (Expr n) → Expr n
  | [] => literal []
  | x::xs => frame x (pack xs)

@[simp] theorem packValue (xs : List (Expr n)) (s : Store n) :
    (pack xs).value s=stream (xs.map (fun x=>x.value s)) [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change framed (x.value s) ((pack xs).value s)=framed _ _
    rw [ih]
    rfl

def replace (x : Expr n) (width : ℕ) (changes : List (ℕ×Expr n)) :=
  pack ((List.range width).map (fun j=>(changes.lookup j).getD (atField x j)))

def branch {P : Store n→Bool} (test : Truth P) (yes no : Expr n) :=
  ofRoutine (whenTrue test yes.code no.code)

def equal (x y : Expr n) := eqTest (size x.code) (size y.code)
def below (x y : Expr n) := leTest (size x.code) (size y.code)

@[simp] theorem fieldValue (x : Expr n) (s : Store n) (j : ℕ) : (atField x j).value s=D1.PackingPair.index j (x.value s) := rfl
@[simp] theorem frameValue (x y : Expr n) (s : Store n) : (frame x y).value s=framed (x.value s) (y.value s) := rfl
@[simp] theorem replaceValue (x : Expr n) (s : Store n) (k : ℕ) (changes : List (ℕ×Expr n)) :
    (replace x k changes).value s=stream ((List.range k).map (fun j=>((changes.lookup j).getD (atField x j)).value s)) [] := by
  simp only [replace,packValue,List.map_map,Function.comp_def]

end Ssc.WordCode.FrameExpr


