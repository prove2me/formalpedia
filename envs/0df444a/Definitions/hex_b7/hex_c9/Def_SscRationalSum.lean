-- Prove2me | Definitions.hex_b7.hex_c9.Def_SscRationalSum
-- name    : SscRationalSum
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:08.981747+00:00
-- url     : https://prove2.me/theorems/b7c958bf-96c0-5a57-9c73-b22f8d53aa00
-- title:
--   Finite sums of binary rationals
-- statement:
--   Tabulate the summands and use exact polynomial evaluation at one to obtain a uniformly polynomial tape computation.

import Definitions.hex_65.hex_1d.Def_SscRationalHorner

namespace Ssc.D1.RationalSum

open WordCode WordFunction JetTape

theorem table (d : ℕ) (f : ℕ→ℚ) :
    CoefficientList.emit d (fun i=>BinaryRat.write (f i))=array ((List.range d).map f) := by
  let xs := (List.range d).map f
  have len : xs.length=d := by simp [xs]
  change CoefficientList.emit d _=CoefficientList.table BinaryRat.write xs
  conv_lhs => arg 1; rw [←len]
  apply CoefficientList.exactTable
  intro i; simp [xs]

theorem evalOne (xs : List ℚ) : RationalHorner.eval 1 xs=xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change x+1*RationalHorner.eval 1 xs=x+xs.sum; rw [one_mul,ih]

theorem rangeSum (d : ℕ) (f : ℕ→ℚ) : ((List.range d).map f).sum=(Finset.range d).sum f := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.range_succ,Finset.sum_range_succ,ih]

noncomputable def routine {n} {d : Store n→ℕ} {q : Store (n+1)→ℚ} (alu : BinaryMagnitude.Sound)
    (D : Number d) (Q : BinaryRat.Parts q) :
    BinaryRat.Parts (fun s=>(Finset.range (d s)).sum (fun i=>q (Fin.cons (natWord i) s))) := by
  let vector := make Q D
  let sum := RationalHorner.read alu vector (BinaryRat.constRat 1)
  apply sum.convert; intro s
  rw [table,RationalHorner.correct,BinaryRat.read,evalOne,rangeSum]

end Ssc.D1.RationalSum


