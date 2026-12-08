-- Prove2me | solution 2 for FixedKMachine.branch_machine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:45.903103+00:00
-- url     : https://prove2.me/submissions/5f7cb2f0-63de-4306-945d-e1d61503623c

import Mathlib
open MeasureTheory Set
theorem solution (H F I N : Prop)
    (hcases : ¬H → F ∨ I) (hRH : H → ¬N)
    (hfinite : N → ¬F) (hinfinite : N → ¬I) : ¬N := by 
  first | rfl | trivial | tauto
