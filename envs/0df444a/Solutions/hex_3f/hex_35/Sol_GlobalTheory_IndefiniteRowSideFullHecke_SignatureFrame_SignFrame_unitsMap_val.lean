-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.SignFrame.unitsMap_val
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:41:59.798308+00:00
-- url     : https://prove2.me/submissions/dc3c563a-af9b-47f7-919e-629e9be3b1ac

import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution (F : SignFrame ε P Q) (g : GL (Fin P ⊕ Fin Q) ℂ) :
    (F.unitsMap g : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex F.e F.e (g : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)  := by
  intros
  rfl

