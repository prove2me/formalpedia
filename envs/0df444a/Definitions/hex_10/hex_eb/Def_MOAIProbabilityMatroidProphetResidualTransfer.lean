-- Prove2me | Definitions.hex_10.hex_eb.Def_MOAIProbabilityMatroidProphetResidualTransfer
-- name    : MOAIProbabilityMatroidProphetResidualTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:45:16.93848+00:00
-- url     : https://prove2.me/theorems/10eba8cf-f891-520f-9e5c-f1614516ce20
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Residual.Transfer
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Residual.Transfer` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Residual/Transfer.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_1f.hex_e3.Def_MOAIProbabilityMatroidProphetResidualTail
import Definitions.hex_f9.hex_85.Def_MOAIProbabilityMatroidProphetResidualComparison

namespace OAI

namespace MatroidProphet
open Finset
variable {α : Type*} [DecidableEq α]

noncomputable def tripleMaskExpectation (p q r : α → ℝ) (V : Finset α)
    (f : Finset α → Finset α → Finset α → ℝ) : ℝ :=
  bitsExpectation p V (fun D => bitsExpectation q V (fun C => bitsExpectation r V (f D C)))

lemma tripleMaskExpectation_mono (p q r : α → ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (hr0 : ∀ e, 0 ≤ r e) (hr1 : ∀ e, r e ≤ 1)
    (V : Finset α) {f g : Finset α → Finset α → Finset α → ℝ}
    (h : ∀ D ⊆ V, ∀ C ⊆ V, ∀ T ⊆ V, f D C T ≤ g D C T) :
    tripleMaskExpectation p q r V f ≤ tripleMaskExpectation p q r V g := by
  apply bitsExpectation_mono p hp0 hp1
  intro D hD
  apply bitsExpectation_mono q hq0 hq1
  intro C hC
  exact bitsExpectation_mono r hr0 hr1 V (fun T hT => h D hD C hC T hT)

lemma tripleMaskExpectation_add (p q r : α → ℝ) (V : Finset α)
    (f g : Finset α → Finset α → Finset α → ℝ) :
    tripleMaskExpectation p q r V (fun D C T => f D C T + g D C T) =
      tripleMaskExpectation p q r V f + tripleMaskExpectation p q r V g := by
  simp only [tripleMaskExpectation, bitsExpectation_add]

lemma tripleMaskExpectation_mul (p q r : α → ℝ) (V : Finset α) (c : ℝ)
    (f : Finset α → Finset α → Finset α → ℝ) :
    tripleMaskExpectation p q r V (fun D C T => c * f D C T) =
      c * tripleMaskExpectation p q r V f := by
  simp only [tripleMaskExpectation, bitsExpectation_mul_const]

end MatroidProphet

end OAI


