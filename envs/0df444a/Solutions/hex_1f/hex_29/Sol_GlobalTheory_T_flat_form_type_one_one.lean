-- Prove2me | solution 1 for GlobalTheory.T.flat_form_type_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:01.341804+00:00
-- url     : https://prove2.me/submissions/6dfbce5e-73ba-4dfb-a52a-159b4d8b10f5

import Mathlib
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOneStatement
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_FlatTypeOneOne_om0_I_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ P ∈ cov B g, ∀ v w : Pt E g, om0 τ P ![Complex.I • v, Complex.I • w] = om0 τ P ![v, w] := by
  first | exact @GlobalTheory.FlatTypeOneOne.om0_I_smul | exact GlobalTheory.FlatTypeOneOne.om0_I_smul | (intros; apply GlobalTheory.FlatTypeOneOne.om0_I_smul <;> assumption)
end _root_.GlobalTheory.T
