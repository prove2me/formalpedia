-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.aT_comm_parGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:19.906257+00:00
-- url     : https://prove2.me/submissions/4bcf119e-bb88-4a8c-b42f-30b66e1143d2

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Theorems.hex_31.hex_47.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_aT_comm
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL



set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution {S : Finset ℕ} (N r r' : ℕ) (t : ℝ)
    (hS : ∀ q : PPos N S, ¬ IsTop r' q → ((q.1.1 : ℕ) < r ↔ (q.1.2 : ℕ) < r))
    (b : {q : PPos N S // ¬ IsTop r' q} → Ad E) :
    aT E N r t * parGL (joinPos (r := r') 0 b) = parGL (joinPos (r := r') 0 b) * aT E N r t := by
  refine A_aT_comm t _ fun i j hij => ?_
  by_cases hij' : i = j
  · rw [hij']
  rw [coe_parGL, parMatrix, Matrix.add_apply, Matrix.one_apply_ne hij', zero_add, parEntry_apply] at hij
  split_ifs at hij with h
  · rw [joinPos] at hij
    split_ifs at hij with ht
    · exact absurd rfl hij
    · exact hS _ ht
  · exact absurd rfl hij
end PositivityTheory.Rg.Rs.SliceClasses
