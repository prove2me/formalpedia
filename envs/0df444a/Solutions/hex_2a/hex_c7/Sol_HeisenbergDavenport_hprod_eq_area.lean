-- Prove2me | solution 1 for HeisenbergDavenport.hprod_eq_area
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:51.812537+00:00
-- url     : https://prove2.me/submissions/32f5550c-8e9f-4e0e-8c52-82b60bc2434e

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (l : List HElem) :
    hprod k l = ⟨vecXSum l, vecYSum l, centralSum l + inv2 k * areaSum l⟩ := by
  induction l with
  | nil => simp [hprod, hone, vecXSum, vecYSum, centralSum, areaSum]
  | cons g gs ih =>
    simp only [hprod, ih, hmul, det2, vecXSum, vecYSum, centralSum, areaSum, HElem.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega | grind
