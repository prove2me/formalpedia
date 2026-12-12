-- Prove2me | solution 1 for MMSAuditStability.evalHom_cons_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:27:42.964272+00:00
-- url     : https://prove2.me/submissions/910ba76c-3a07-471b-ba41-b036876551e7

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x y : Int) (p : List Int) :
    evalHom x y (0 :: p) = x * evalHom x y p := by
  change 0 * (y ^ p.length) + x * evalHom x y p = x * evalHom x y p
  rw [Int.zero_mul, Int.zero_add]
