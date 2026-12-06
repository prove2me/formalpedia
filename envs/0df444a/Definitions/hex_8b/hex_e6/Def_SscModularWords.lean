-- Prove2me | Definitions.hex_8b.hex_e6.Def_SscModularWords
-- name    : SscModularWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:29.074208+00:00
-- url     : https://prove2.me/theorems/8be666df-6ae6-58e1-935c-818c96238f22
-- title:
--   Interpreting bitwise arithmetic in the residue ring
-- statement:
--   Little-endian bit words represent coefficients modulo two raised to their width.

import Definitions.hex_3f.hex_f4.Def_SscWordArithmetic

namespace Ssc.WordArithmetic

open WordCode

def addWord (sub : Bool) (x y : List Bool) := (addPairs (operands sub (x.zip y)) sub).1.map Prod.snd

private theorem span (pairs : List (Bool×Bool)) (c : Bool) : (addPairs pairs c).1.length=pairs.length := by
  induction pairs generalizing c with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,b⟩; simp [addPairs,ih]

theorem addLength (sub : Bool) (x y : List Bool) (len : x.length=y.length) :
    (addWord sub x y).length=x.length := by simp [addWord,operands,span,len]

theorem addRun {v} (r : Layout v) (sub : Bool) (s : Store v) (len : (s (sx r)).length=(s (sy r)).length) :
    (program r sub).proc.result s (dst r)=addWord sub (s (sx r)) (s (sy r)) :=
  run r sub _ s (List.map_fst_zip len.le).symm (List.map_snd_zip len.ge).symm

theorem complement (x : List Bool) : bitsValue (x.map (! ·))+bitsValue x+1=2^x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp only [List.map_cons,List.length_cons,pow_succ] <;>
      change (if _ then 1 else 0)+2*bitsValue (xs.map (! ·))+((if _ then 1 else 0)+2*bitsValue xs)+1=_ <;>
      simp <;> omega

end Ssc.WordArithmetic


