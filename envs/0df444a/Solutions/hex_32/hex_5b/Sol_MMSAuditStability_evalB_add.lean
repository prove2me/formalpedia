-- Prove2me | solution 1 for MMSAuditStability.evalB_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:30:13.255199+00:00
-- url     : https://prove2.me/submissions/cfbe803a-3a41-4103-a1f0-1a7c4af781a3

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_94.hex_a2.Thm_MMSAuditStability_evalP_add

open MMSAuditStability

theorem solution (u w : Int) (P Q : BPoly) :
    evalB u w (bAdd P Q) = evalB u w P + evalB u w Q := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons r rs => change evalP u r + w * evalB u w rs = 0 + (evalP u r + w * evalB u w rs); omega
  | cons r rs ih =>
    cases Q with
    | nil => change evalP u r + w * evalB u w rs = (evalP u r + w * evalB u w rs) + 0; omega
    | cons s ss =>
      change evalP u (polyAdd r s) + w * evalB u w (bAdd rs ss)
             = (evalP u r + w * evalB u w rs) + (evalP u s + w * evalB u w ss)
      rw [evalP_add, ih ss, Int.mul_add]; omega
