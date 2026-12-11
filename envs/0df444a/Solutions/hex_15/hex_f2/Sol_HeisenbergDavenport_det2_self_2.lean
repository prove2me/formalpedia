-- Prove2me | solution 2 for HeisenbergDavenport.det2_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:03:16.889355+00:00
-- url     : https://prove2.me/submissions/560144af-be05-4ad0-b97e-9be5da8b410d

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (u : HElem) : det2 u u = 0 := by
  unfold det2
  rw [Int.mul_comm u.x u.y]
  omega
