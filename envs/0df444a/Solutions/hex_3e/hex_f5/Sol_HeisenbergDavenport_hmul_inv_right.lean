-- Prove2me | solution 1 for HeisenbergDavenport.hmul_inv_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:39.315657+00:00
-- url     : https://prove2.me/submissions/c4463f3f-17b2-491c-aac0-5b3a936c3a5c

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (u : HElem) : hmul k u (hinv u) = hone := by
  cases u; simp only [hmul, hinv, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩
