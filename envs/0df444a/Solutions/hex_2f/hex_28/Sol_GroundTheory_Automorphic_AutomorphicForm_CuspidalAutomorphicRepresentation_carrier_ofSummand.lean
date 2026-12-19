-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofSummand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:31:58.836085+00:00
-- url     : https://prove2.me/submissions/5fb86a21-5d52-48f9-ab83-23daf1a88dfe

import Mathlib
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_b3.hex_74.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CuspSmooth
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    (hne : summandCuspForms V ≠ ⊥) : (ofSummand V hV hirr hne).carrier = summandCuspForms V := rfl
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
