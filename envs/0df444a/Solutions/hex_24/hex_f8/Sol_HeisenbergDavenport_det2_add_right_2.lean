-- Prove2me | solution 2 for HeisenbergDavenport.det2_add_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:04:01.699399+00:00
-- url     : https://prove2.me/submissions/9c5f38d8-91f2-4f31-929c-cf6cc38bc590

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (u v w : HElem) :
    det2 u ⟨v.x + w.x, v.y + w.y, 0⟩ = det2 u v + det2 u w := by
  unfold det2
  simp only [Int.mul_add]
  omega
