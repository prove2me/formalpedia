-- Prove2me | solution 1 for GlobalTheory.T.gridTopVertexFormFunction_continuous_left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:05.908435+00:00
-- url     : https://prove2.me/submissions/1dec4d32-cf1f-4ef6-8be6-e299f7a25970

import Mathlib
import Definitions.hex_9a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariant
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_FormTopAut_formTop_cont_left
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Big fun {D} _ _ _ _ _ _ _ _ _ _ _ ch => ∀ t y, Continuous (formTop ch t y) ∧
    ∀ γ ∈ GQ (ch.G.V (.grid 0 D.R.m)), ∀ g, formTop ch t y (γ * g) = formTop ch t y g := by
  first | exact @GlobalTheory.FormTopAut.formTop_cont_left | exact GlobalTheory.FormTopAut.formTop_cont_left | (intros; apply GlobalTheory.FormTopAut.formTop_cont_left <;> assumption)
end _root_.GlobalTheory.T
