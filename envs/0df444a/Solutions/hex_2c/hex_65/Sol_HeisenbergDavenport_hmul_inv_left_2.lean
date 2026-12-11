-- Prove2me | solution 2 for HeisenbergDavenport.hmul_inv_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:04:58.155414+00:00
-- url     : https://prove2.me/submissions/93e0a258-16e9-4bbc-b848-6f77a245f49b

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (u : HElem) : hmul k (hinv u) u = hone := by
  unfold hmul hinv hone det2
  simp only [Int.neg_mul, HElem.mk.injEq]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.mul_comm u.y u.x]
  omega
