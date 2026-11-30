-- Prove2me | solution 1 for GlobalTheory.T.endSpannedByRepMatrices_of_scalarExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:30.124391+00:00
-- url     : https://prove2.me/submissions/21e97ee5-aa0b-4721-b661-bb4492f25cdb

import Mathlib
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtension
import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedByRepMatricesOfScalarExtensionStatement
import Theorems.hex_0e.hex_41.Thm_GlobalTheory_SplitField_endSpanned_of_endSpanned_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ L E : Type} [Group Γ] [Field L] [Field E] (f : L →+* E) {a : ℕ} (τ : Γ →* GL (Fin a) L) (U : Submodule L (Fin a → L)), EndSpanned (mapRep f τ) (Submodule.span E ((fun v => f ∘ v) '' (U : Set (Fin a → L)))) → EndSpanned τ U := by
  first | exact @GlobalTheory.SplitField.endSpanned_of_endSpanned_map | exact GlobalTheory.SplitField.endSpanned_of_endSpanned_map | (intros; apply GlobalTheory.SplitField.endSpanned_of_endSpanned_map <;> assumption)
end _root_.GlobalTheory.T
