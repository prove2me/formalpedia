-- Prove2me | solution 1 for GlobalTheory.T.flat_form_closed_on_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:38.112554+00:00
-- url     : https://prove2.me/submissions/6c1eca92-c232-44cb-a078-6b5293dfdae4

import Mathlib
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCoverStatement
import Theorems.hex_6d.hex_2d.Thm_GlobalTheory_FlatClosed_extDeriv_om0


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
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ P ∈ cov B g, extDeriv (om0 τ) P = 0 := by
  first | exact @GlobalTheory.FlatClosed.extDeriv_om0 | exact GlobalTheory.FlatClosed.extDeriv_om0 | (intros; apply GlobalTheory.FlatClosed.extDeriv_om0 <;> assumption)
end _root_.GlobalTheory.T
