-- Prove2me | Definitions.hex_6e.hex_70.Def_SscWordInputs
-- name    : SscWordInputs
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:48.391561+00:00
-- url     : https://prove2.me/theorems/6e70ee87-c53a-510c-878f-529812e83418
-- title:
--   Fixed vectors of tape subroutines
-- statement:
--   Compose polynomial word procedures on explicit argument vectors.

import Definitions.hex_bb.hex_69.Def_SscWordArguments

namespace Ssc.WordCode.WordFunction

/-- Fixed vectors of subroutines evaluated on the same input store. -/
structure Inputs (n m : ℕ) where
  words : Store n→Store m
  builds (j : Fin m) : Routine (fun s=>words s j)

namespace Inputs

def nil {n} : Inputs n 0 := ⟨fun _=>Fin.elim0,fun i=>Fin.elim0 i⟩

def cons {n m} {f : Store n→List Bool} (F : Routine f) (tail : Inputs n m) : Inputs n (m+1) :=
  ⟨fun s=>Fin.cons (f s) (tail.words s),Fin.cases F tail.builds⟩

def apply {n m} {f : Store m→List Bool} (a : Inputs n m) (F : Routine f) : Routine (fun s=>f (a.words s)) :=
  compose F a.builds

end Inputs
end Ssc.WordCode.WordFunction


