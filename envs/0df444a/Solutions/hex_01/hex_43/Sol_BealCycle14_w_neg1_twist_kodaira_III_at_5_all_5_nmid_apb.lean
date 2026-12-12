-- Prove2me | solution 1 for BealCycle14.w_neg1_twist_kodaira_III_at_5_all_5_nmid_apb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:46:03.491712+00:00
-- url     : https://prove2.me/submissions/1a204e7e-d973-429a-b630-b63ca86a7d85

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    checkKodairaIIIAt5All5NmidApb = true := by
  decide
