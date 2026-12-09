-- Prove2me | solution 1 for PionEmFormFactorCerts.thm_row_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:07:14.969393+00:00
-- url     : https://prove2.me/submissions/67a8410b-20d8-4074-a8b0-1f0e560b1d0b

import Definitions.hex_68.hex_5b.Def_PionEmFormFactorCerts_805BHS

open PionEmFormFactorCerts
theorem solution : ieq (table1.length + table2.length + table3.length) 22 = true := by
  decide
