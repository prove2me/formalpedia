-- Prove2me | Definitions.hex_bb.hex_69.Def_SscWordArguments
-- name    : SscWordArguments
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:34.944286+00:00
-- url     : https://prove2.me/theorems/bb696b4e-5337-5eee-813f-317a083ca6ea
-- title:
--   Unary and finite-arity application of word functions
-- statement:
--   Specializes the general composition construction to explicitly listed arguments.

import Definitions.hex_97.hex_1b.Def_SscWordFunction

namespace Ssc.WordCode.WordFunction

variable {n : ℕ} {x y z w : Store n→List Bool}

private def nilFamily {n} : ∀ i : Fin 0,Routine ((![] : Fin 0→Store n→List Bool) i) := fun i=>Fin.elim0 i

private def addFamily {n k} {a : Store n→List Bool} {as : Fin k→Store n→List Bool}
    (A : Routine a) (As : ∀i,Routine (as i)) : ∀i,Routine (Matrix.vecCons a as i) :=
  Fin.cases A (fun i=>As i)

def one {f : Store 1→List Bool} (p : Routine f) (X : Routine x) : Routine (fun s=>f ![x s]) := by
  let g : Fin 1→Store n→List Bool := ![x]
  let Q : ∀i,Routine (g i) := addFamily X nilFamily
  apply (compose p Q).convert
  intro s; apply congrArg f; funext i; fin_cases i; rfl

def two {f : Store 2→List Bool} (p : Routine f) (X : Routine x) (Y : Routine y) : Routine (fun s=>f ![x s,y s]) := by
  let g : Fin 2→Store n→List Bool := ![x,y]
  let Q : ∀i,Routine (g i) := addFamily X (addFamily Y nilFamily)
  apply (compose p Q).convert
  intro s; apply congrArg f; funext i; fin_cases i <;> rfl

def three {f : Store 3→List Bool} (p : Routine f) (X : Routine x) (Y : Routine y) (Z : Routine z) : Routine (fun s=>f ![x s,y s,z s]) := by
  let g : Fin 3→Store n→List Bool := ![x,y,z]
  let Q : ∀i,Routine (g i) := addFamily X (addFamily Y (addFamily Z nilFamily))
  apply (compose p Q).convert
  intro s; apply congrArg f; funext i; fin_cases i <;> rfl

def four {f : Store 4→List Bool} (p : Routine f) (X : Routine x) (Y : Routine y) (Z : Routine z) (W : Routine w) : Routine (fun s=>f ![x s,y s,z s,w s]) := by
  let g : Fin 4→Store n→List Bool := ![x,y,z,w]
  let Q : ∀i,Routine (g i) := addFamily X (addFamily Y (addFamily Z (addFamily W nilFamily)))
  apply (compose p Q).convert
  intro s; apply congrArg f; funext i; fin_cases i <;> rfl

end Ssc.WordCode.WordFunction


