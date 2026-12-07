-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.unip_mul_aT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:41:37.525485+00:00
-- url     : https://prove2.me/submissions/6923dbd3-cf4c-442c-b360-3bc2e0d979f7

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Theorems.hex_c6.hex_bf.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_aT_tor
import Theorems.hex_31.hex_e1.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_unipGL_mul_diag
import Theorems.hex_14.hex_a9.Thm_GlobalTheory_CompanionTheory_CuspBridge_unipGL_eq_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution (N r : ℕ) (t : ℝ) (x : BlockIx N r → Ad E) :
    ∃ x' : BlockIx N r → Ad E, unip x * aT E N r t = aT E N r t * unip x' := by
  have h := A_unipGL_mul_diag (fun i : Fin N => posIdele (K := E) (Real.exp (if (i : ℕ) < r then t else 0))
    (Real.exp_pos _)) (r := r) x
  rw [GlobalTheory.CompanionTheory.CuspBridge.unipGL_eq_unip, GlobalTheory.CompanionTheory.CuspBridge.unipGL_eq_unip] at h
  exact ⟨_, by rw [A_aT_tor]; exact h⟩
end PositivityTheory.Rg.Rs.SliceClasses
