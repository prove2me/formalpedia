-- Prove2me | solution 1 for MMSAuditStability.length_polyScale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:26:19.073549+00:00
-- url     : https://prove2.me/submissions/b065d921-9770-4985-b4bd-188aa22987f7

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (c : Int) (p : List Int) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]
