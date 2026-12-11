-- Prove2me | solution 1 for HeisenbergDavenport.centralSum_append
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:36.347004+00:00
-- url     : https://prove2.me/submissions/ca72f826-ecee-4b77-bc8d-24f9e6ae4d28

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (l1 l2 : List HElem) :
    centralSum (l1 ++ l2) = centralSum l1 + centralSum l2 := by
  induction l1 with
  | nil => simp [centralSum]
  | cons g gs ih => simp only [List.cons_append, centralSum, ih]; omega
