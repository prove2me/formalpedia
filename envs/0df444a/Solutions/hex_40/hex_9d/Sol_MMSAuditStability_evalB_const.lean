-- Prove2me | solution 1 for MMSAuditStability.evalB_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:32:43.459095+00:00
-- url     : https://prove2.me/submissions/d473839a-66a0-4607-b86d-a3a5753c1b89

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (u w c : Int) : evalB u w [[c]] = c := by
  change (c + u * 0) + w * 0 = c
  rw [Int.mul_zero, Int.mul_zero]; omega
