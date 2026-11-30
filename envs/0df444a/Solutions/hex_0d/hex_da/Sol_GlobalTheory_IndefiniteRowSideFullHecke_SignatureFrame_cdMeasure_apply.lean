-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.cdMeasure_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:38.750361+00:00
-- url     : https://prove2.me/submissions/2bb58fde-6fb2-48f4-8690-c182260bf13d

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_measurable_toDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
variable {n P Q : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
theorem _root_.solution (c : CDHaar) (F : SignFrame ε P Q) {A : Set (UJ ε)} (hA : MeasurableSet A) :
    cdMeasure c F A = c.cd P Q (F.toDiag ⁻¹' A) :=
  Measure.map_apply F.measurable_toDiag hA
end GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
