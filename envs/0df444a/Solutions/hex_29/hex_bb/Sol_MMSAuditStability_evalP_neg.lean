-- Prove2me | solution 1 for MMSAuditStability.evalP_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:24:28.482474+00:00
-- url     : https://prove2.me/submissions/3941262b-96d6-4fe3-a177-bd6e666fc5d0

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x : Int) (p : List Int) :
    evalP x (polyNeg p) = -evalP x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change -a + x * evalP x (polyNeg as) = -(a + x * evalP x as)
    rw [ih, Int.mul_neg]; omega
