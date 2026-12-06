-- Prove2me | Definitions.hex_7a.hex_8d.Def_SscNewtonTable
-- name    : SscNewtonTable
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:35.263011+00:00
-- url     : https://prove2.me/theorems/7a8de778-10d5-5f0c-ad49-512d7858a459
-- title:
--   Pivot elimination and coefficient reconstruction
-- statement:
--   Saving each leading node and its divided difference, then processing the pivots in reverse order, returns the reference Newton interpolant.

import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation

namespace Ssc.D1.NewtonTable

/-- Each elimination removes its pivot, updates the shorter active table and saves
the pivot in reverse order. -/
def eliminate {A B} (ops : RingCode B) (inv : A→A→B) : ℕ→List (A×B)→List (A×B)→List (A×B)
  | 0,_,saved => saved
  | _+1,[],saved => saved
  | n+1,h::rs,saved => eliminate ops inv n (rs.map (ops.dividedValue inv h)) (h::saved)

def rebuild {A B} (ops : RingCode B) (embed : A→B) (saved : List (A×B)) :=
  saved.foldl (fun q h=>ops.newtonStep h.2 (embed h.1) q) []

theorem correct {A B} (ops : RingCode B) (embed : A→B) (inv : A→A→B) (n : ℕ) (rows saved : List (A×B)) :
    rebuild ops embed (eliminate ops inv n rows saved)=
      saved.foldl (fun q h=>ops.newtonStep h.2 (embed h.1) q) (ops.interpolateRows embed inv n rows) := by
  induction n generalizing rows saved with
  | zero => rfl
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons h rs => exact ih _ (h::saved)

theorem size {A B} (ops : RingCode B) (inv : A→A→B) (n : ℕ) (rows saved : List (A×B)) :
    (eliminate ops inv n rows saved).length=saved.length+min rows.length n := by
  induction n generalizing rows saved with
  | zero => simp [eliminate]
  | succ n ih =>
    cases rows with
    | nil => simp [eliminate]
    | cons h rs => simp [eliminate,ih]; omega

end Ssc.D1.NewtonTable


