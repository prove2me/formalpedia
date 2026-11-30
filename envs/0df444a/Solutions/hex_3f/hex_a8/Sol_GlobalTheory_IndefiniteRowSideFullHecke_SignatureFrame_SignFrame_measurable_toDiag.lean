-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.measurable_toDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:43:12.390194+00:00
-- url     : https://prove2.me/submissions/2940c2e0-370c-4f17-ae2e-22bd01b80da1

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Theorems.hex_db.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_continuous_toDiag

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
namespace SignFrame
theorem _root_.solution (F : SignFrame ε P Q) : Measurable F.toDiag := by
  haveI : BorelSpace (UpqT P Q) := ⟨rfl⟩
  exact F.continuous_toDiag.measurable
end SignFrame
end GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
