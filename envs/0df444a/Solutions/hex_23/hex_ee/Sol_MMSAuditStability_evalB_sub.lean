-- Prove2me | solution 1 for MMSAuditStability.evalB_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:30:46.818863+00:00
-- url     : https://prove2.me/submissions/24459697-328f-4bfd-8ce2-a1772c5a3311

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_32.hex_5b.Thm_MMSAuditStability_evalB_add
import Theorems.hex_7e.hex_f9.Thm_MMSAuditStability_evalB_neg

open MMSAuditStability

theorem solution (u w : Int) (P Q : BPoly) :
    evalB u w (bSub P Q) = evalB u w P - evalB u w Q := by
  unfold bSub; rw [evalB_add, evalB_neg]; omega
