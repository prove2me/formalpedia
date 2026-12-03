-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.unitsMap_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:12.614761+00:00
-- url     : https://prove2.me/submissions/640a7c51-ff16-40c2-b630-e6a2a8be580a

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame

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
theorem _root_.solution (F : SignFrame ε P Q) (g : GL (Fin P ⊕ Fin Q) ℂ) :
    (F.unitsMap g : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex F.e F.e (g : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) := rfl
end SignFrame
end GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
