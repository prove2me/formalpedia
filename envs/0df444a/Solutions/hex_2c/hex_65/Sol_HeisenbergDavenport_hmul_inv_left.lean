-- Prove2me | solution 1 for HeisenbergDavenport.hmul_inv_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:40.388999+00:00
-- url     : https://prove2.me/submissions/47bc3417-0e52-407c-9939-579dfac6766e

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (u : HElem) : hmul k (hinv u) u = hone := by
  cases u; simp only [hmul, hinv, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩
