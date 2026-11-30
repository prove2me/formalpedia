-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.cdMeasure_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:41.732348+00:00
-- url     : https://prove2.me/submissions/b410b595-a6dc-4121-a7ca-2019cf43c0d7

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Theorems.hex_db.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_continuous_toDiag
import Theorems.hex_80.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SignatureFrame_SignFrame_continuous_symm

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
theorem _root_.solution (c : CDHaar) (F : SignFrame ε P Q) : (cdMeasure c F).IsHaarMeasure := by
  haveI : BorelSpace (UpqT P Q) := ⟨rfl⟩
  haveI : IsTopologicalGroup (UpqT P Q) := inferInstanceAs (IsTopologicalGroup (Formalism.UG.Upq P Q))
  haveI := c.haar P Q
  exact F.mulEquiv.isHaarMeasure_map (c.cd P Q) F.continuous_toDiag F.continuous_symm
end GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
