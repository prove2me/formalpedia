-- Prove2me | solution 1 for MMSAuditStability.length_polyAdd_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:26:36.058439+00:00
-- url     : https://prove2.me/submissions/5be6ecdd-7837-4a1e-b2b1-05213dbca1ff

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (p q : List Int) (h : p.length = q.length) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q with | nil => rfl | cons _ _ => cases h
  | cons _ _ ih =>
    cases q with
    | nil => cases h
    | cons _ _ =>
      simp only [polyAdd, List.length_cons]
      exact congrArg Nat.succ (ih _ (Nat.succ.inj h))
