-- Prove2me | Definitions.hex_35.hex_bf.Def_MOAIProbabilityMatroidProphetResidualMaskUnion
-- name    : MOAIProbabilityMatroidProphetResidualMaskUnion
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:43:01.742217+00:00
-- url     : https://prove2.me/theorems/35bf2d10-4bce-5f1a-8699-281ea89e5df6
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Residual.MaskUnion
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Residual.MaskUnion` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Residual/MaskUnion.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_36.hex_0b.Def_MOAIProbabilityMatroidProphetResidualProbability

namespace OAI

namespace MatroidProphet
open Finset
variable {α : Type*} [DecidableEq α]

lemma bitsExpectation_union (p q : α → ℝ) (V : Finset α) (f : Finset α → ℝ) :
    bitsExpectation p V (fun D => bitsExpectation q V (fun C => f (D ∪ C))) =
      bitsExpectation (fun e => p e + (1 - p e) * q e) V f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | @insert e V he ih =>
    rw [bitsExpectation_insert p V e he,
      bitsExpectation_insert (fun e => p e + (1 - p e) * q e) V e he]
    have hno : bitsExpectation p V (fun D => bitsExpectation q (insert e V) (fun C => f (D ∪ C))) =
        (1 - q e) * bitsExpectation p V (fun D => bitsExpectation q V (fun C => f (D ∪ C))) +
        q e * bitsExpectation p V (fun D => bitsExpectation q V (fun C => f (insert e (D ∪ C)))) := by
      simp_rw [bitsExpectation_insert q V e he, union_insert]
      rw [bitsExpectation_add, bitsExpectation_mul_const, bitsExpectation_mul_const]
    have hyes : bitsExpectation p V (fun D => bitsExpectation q (insert e V) (fun C => f (insert e D ∪ C))) =
        bitsExpectation p V (fun D => bitsExpectation q V (fun C => f (insert e (D ∪ C)))) := by
      apply bitsExpectation_congr
      intro D hD
      rw [bitsExpectation_insert q V e he]
      simp only [insert_union, union_insert, insert_idem]
      ring
    rw [hno, hyes, ih f, ih (fun S => f (insert e S))]
    ring

end MatroidProphet

end OAI


