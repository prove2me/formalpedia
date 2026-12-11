-- Prove2me | solution 2 for HeisenbergDavenport.hprod_eq_area
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:07:08.001064+00:00
-- url     : https://prove2.me/submissions/adf6b532-01dd-420b-a24b-d22643a248d7

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (l : List HElem) :
    hprod k l = ⟨vecXSum l, vecYSum l, centralSum l + inv2 k * areaSum l⟩ := by
  induction l with
  | nil =>
    simp [hprod, hone, vecXSum, vecYSum, centralSum, areaSum]
  | cons g gs ih =>
    simp only [hprod, ih]
    unfold hmul det2
    simp only [vecXSum, vecYSum, centralSum, areaSum, Int.mul_add, HElem.mk.injEq, true_and]
    omega
