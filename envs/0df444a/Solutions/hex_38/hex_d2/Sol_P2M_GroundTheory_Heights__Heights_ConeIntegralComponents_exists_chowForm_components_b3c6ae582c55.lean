-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_exists_chowForm_components_b3c6ae582c55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:08:23.407199+00:00
-- url     : https://prove2.me/submissions/ba08f203-0ba4-4fc1-91e9-cd68ef7788cc

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_42.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
import Theorems.hex_02.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
import Theorems.hex_6c.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralPts_proof_2ad87a6c4be5
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_49.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_proof_7bce0fa7429b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ConeIntegralComponents
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ConeIntegralComponents
theorem _root_.solution (hEx : ChowFormExists.Statement) (hBC : ChowFormBaseChange.Statement)
    {e : ℕ} {P : Ideal (MRing (PBlk n))} (hP : IsArithVar P (e + 1)) :
    ∃ g : Ideal (MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin (e + 1) × Fin n) ℂ,
      ∀ W ∈ (fundCycle (complexFibreIdeal P)).support, IsProjPrime W ∧ IsChowForm W (e + 1) (g W) := by
  have hI := (ObjectsChow.GenericFibreIdeal.proof n (e + 1) P hP).1
  obtain ⟨f, hf⟩ := hEx ℚ n (e + 1) _ hI (ObjectsChow.GenericFibreDim.proof n (e + 1) P hP)
  obtain ⟨hproj, c, -, g, hg, -⟩ := hBC ℚ n (e + 1) _ f (Rat.castHom ℂ) hI hf
  rw [← ComplexFibreCycle.complexFibreIdeal_eq_map] at hproj hg
  exact ⟨g, fun W hW => ⟨hproj W hW, hg W hW⟩⟩
end GroundTheory.Heights₂.Heights.ConeIntegralComponents
