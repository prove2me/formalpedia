-- Prove2me | solution 1 for MMSAuditStability.evalHomSubst_nil
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:33:44.612064+00:00
-- url     : https://prove2.me/submissions/8a3bd059-a8ce-4a09-895e-67f70ee89573

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (a b : Int) (d : Nat) : evalHomSubst a b d [] = 0 := by
  cases d <;> rfl
