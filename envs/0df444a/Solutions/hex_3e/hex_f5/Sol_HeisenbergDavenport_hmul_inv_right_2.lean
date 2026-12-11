-- Prove2me | solution 2 for HeisenbergDavenport.hmul_inv_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:05:09.802079+00:00
-- url     : https://prove2.me/submissions/1909b431-38c6-435f-807a-308b8dfbb496

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (u : HElem) : hmul k u (hinv u) = hone := by
  unfold hmul hinv hone det2
  simp only [Int.mul_neg, HElem.mk.injEq]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.mul_comm u.y u.x]
  omega
