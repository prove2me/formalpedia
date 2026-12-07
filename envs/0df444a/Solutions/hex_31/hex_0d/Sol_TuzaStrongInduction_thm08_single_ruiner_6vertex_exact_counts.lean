-- Prove2me | solution 1 for TuzaStrongInduction.thm08_single_ruiner_6vertex_exact_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:30:57.481431+00:00
-- url     : https://prove2.me/submissions/53d2fbeb-8e99-48f3-adba-915c18ba1ebf

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    countBool5 ruined1SpineAdded = 15 ∧
    countBool5 ruined1OppAdded = 12 ∧
    countBool5 ruined1SpineAdded + countBool5 ruined1OppAdded = 27 := by
  decide
