-- Prove2me | Definitions.hex_b1.hex_14.Def_SscCountedFold
-- name    : SscCountedFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:27.033726+00:00
-- url     : https://prove2.me/theorems/b1148413-9c56-5c9e-8a93-d43b50673b56
-- title:
--   Induction for counted word programs
-- statement:
--   Relate each iteration of the finite program to its input and output invariant.

import Definitions.hex_3f.hex_f4.Def_SscWordArithmetic

namespace Ssc.WordCode.CountedFold

open Block

/-- Induction principle for the compiled counted loop. One unit is removed from
the control word before each execution of the body. -/
theorem run {v} {α : Type} (i : Fin v) (body : Block v) (safe : i∉body.writes)
    (I : List α→Store v→Prop) (xs : List α) (s : Store v) (initial : I xs s)
    (width : ∀ys t,I ys t → (t i).length=ys.length)
    (next : ∀x ys t,I (x::ys) t→I ys (body.proc.result (Function.update t i (t i).tail))) :
    I [] ((times i body safe).proc.result s) := by
  induction xs generalizing s with
  | nil =>
    have end_ : s i=[] := List.length_eq_zero_iff.mp (width _ _ initial)
    exact (Proc.repeat_empty i body.proc (body.frame i safe) s end_).1.symm ▸ initial
  | cons x xs ih =>
    have len := width _ _ initial
    cases eq : s i with
    | nil => simp [eq] at len
    | cons b bs =>
      have one := (Proc.repeat_step i body.proc (body.frame i safe) s b bs eq).1
      change (times i body safe).proc.result s=(times i body safe).proc.result _ at one
      rw [one]
      apply ih
      simpa only [eq,List.tail_cons] using next x xs s initial

theorem selectHead {v} (i : Fin v) (f : Bool→Block v) (s : Store v) :
    (WordArithmetic.select i f).proc.result s=(f ((s i).headD false)).proc.result s := by
  cases eq : s i with
  | nil => simp [WordArithmetic.select,branch,Proc.choose,eq]
  | cons b bs => simpa [eq] using WordArithmetic.selectRun i f s b bs eq

end Ssc.WordCode.CountedFold


