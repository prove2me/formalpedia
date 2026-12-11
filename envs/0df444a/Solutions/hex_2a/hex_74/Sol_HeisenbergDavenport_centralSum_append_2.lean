-- Prove2me | solution 2 for HeisenbergDavenport.centralSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:06:34.702622+00:00
-- url     : https://prove2.me/submissions/74d48a20-5590-4320-8d9c-70a7dea05a87

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (l1 l2 : List HElem) :
    centralSum (l1 ++ l2) = centralSum l1 + centralSum l2 := by
  induction l1 with
  | nil => simp [centralSum]
  | cons g gs ih => simp [centralSum, ih, Int.add_assoc]
