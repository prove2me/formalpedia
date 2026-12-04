-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame.exists_signFrame
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:52:27.715556+00:00
-- url     : https://prove2.me/submissions/7ff36779-1ca6-4e1e-b1bb-4ef1f29066fe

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
theorem solution (ε : Fin n → Bool) :
    Nonempty (SignFrame ε (Fintype.card {a // ε a = true}) (Fintype.card {a // ¬ ε a = true})) := by
  classical
  refine ⟨⟨(((Fintype.equivFin _).symm).sumCongr (Fintype.equivFin _).symm).trans
    (Equiv.sumCompl (fun a => ε a = true)), ?_, ?_⟩⟩
  · intro i
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ((Fintype.equivFin { a // ε a = true }).symm i).2
  · intro j
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    simpa using ((Fintype.equivFin { a // ¬ε a = true }).symm j).2
