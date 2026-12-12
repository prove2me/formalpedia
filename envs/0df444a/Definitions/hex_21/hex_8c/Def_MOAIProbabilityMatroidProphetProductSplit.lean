-- Prove2me | Definitions.hex_21.hex_8c.Def_MOAIProbabilityMatroidProphetProductSplit
-- name    : MOAIProbabilityMatroidProphetProductSplit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:47:02.022531+00:00
-- url     : https://prove2.me/theorems/218c0cec-8697-5db0-ae58-ae7bc80068cf
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.ProductSplit
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.ProductSplit` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/ProductSplit.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_77.hex_56.Def_MOAIProbabilityMatroidProphetProductRestriction
import Definitions.hex_38.hex_de.Def_MOAIProbabilityMatroidProphetAdaptiveResampling

namespace OAI

namespace MatroidProphet
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma bitsExpectation_comm (p : α → ℝ) (q : β → ℝ) (U : Finset α) (V : Finset β)
    (f : Finset α → Finset β → ℝ) :
    bitsExpectation p U (fun S => bitsExpectation q V (f S)) =
      bitsExpectation q V (fun T => bitsExpectation p U (fun S => f S T)) := by
  simp only [bitsExpectation, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  apply sum_congr rfl
  intro S hS
  ring

lemma bitsExpectation_disjoint_union (q : α → ℝ) (U V : Finset α) (hUV : Disjoint U V)
    (f : Finset α → ℝ) :
    bitsExpectation q (U ∪ V) f =
      bitsExpectation q U (fun S => bitsExpectation q V (fun T => f (S ∪ T))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp only [empty_union, bitsExpectation_empty]
  | @insert e U he ih =>
    have heV : e ∉ V := fun hx => (Finset.disjoint_left.mp hUV (mem_insert_self e U) hx)
    have hU : Disjoint U V := hUV.mono_left (subset_insert e U)
    rw [insert_union, bitsExpectation_insert q (U ∪ V) e (by simp [he, heV]),
      bitsExpectation_insert q U e he, ih hU f, ih hU (fun S => f (insert e S))]
    simp only [insert_union]

lemma bitsExpectation_split (q : α → ℝ) (V U : Finset α) (hU : U ⊆ V)
    (f : Finset α → ℝ) :
    bitsExpectation q V f =
      bitsExpectation q (V \ U) (fun S => bitsExpectation q U (fun T => f (S ∪ T))) := by
  have heq : (V \ U) ∪ U = V := sdiff_union_of_subset hU
  rw [← bitsExpectation_disjoint_union q (V \ U) U sdiff_disjoint f, heq]

end MatroidProphet

end OAI


