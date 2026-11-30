-- Prove2me | solution 1 for GlobalTheory.T.boundary_form_eq_block_minus_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:05.765657+00:00
-- url     : https://prove2.me/submissions/ce3d2646-38a2-4fa1-9630-238c6a834646

import Mathlib
import Definitions.hex_e4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLow
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_0a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLowStatement
import Theorems.hex_64.hex_98.Thm_GlobalTheory_FlagForm_bcForm_eq_blkForm_sub_toForm_pLow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι), (bcForm τ : FormPol ι N) = blkForm j τ - toForm (pLow j τ 1 : Pol ι N) := by
  first | exact @GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow | exact GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow | (intros; apply GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow <;> assumption)
end _root_.GlobalTheory.T
