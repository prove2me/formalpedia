-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.A_aT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:56.893471+00:00
-- url     : https://prove2.me/submissions/7af9a23f-b74d-4982-8d7c-11c44a222f69

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Theorems.hex_1d.hex_fa.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_diag_comm
import Theorems.hex_c6.hex_bf.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_aT_tor
import Theorems.hex_b4.hex_8a.Thm_PositivityTheory_Rg_Rs_SliceClasses_A_coe_tor
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution {N r : ℕ} (t : ℝ) (g : GA E N)
    (h : ∀ i j, (g : Matrix (Fin N) (Fin N) (Ad E)) i j ≠ 0 → ((i : ℕ) < r ↔ (j : ℕ) < r)) :
    aT E N r t * g = g * aT E N r t := by
  rw [A_aT_tor]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, A_coe_tor]
  refine A_diag_comm _ _ fun i j hij => ?_
  have e : (if (i : ℕ) < r then t else 0) = (if (j : ℕ) < r then t else 0) := by
    by_cases hi : (i : ℕ) < r
    · rw [if_pos hi, if_pos ((h i j hij).1 hi)]
    · rw [if_neg hi, if_neg (fun hj => hi ((h i j hij).2 hj))]
  exact congrArg (fun x : ℝ => ((posIdele (K := E) (Real.exp x) (Real.exp_pos _) : (Ad E)ˣ) : Ad E)) e
end PositivityTheory.Rg.Rs.SliceClasses
