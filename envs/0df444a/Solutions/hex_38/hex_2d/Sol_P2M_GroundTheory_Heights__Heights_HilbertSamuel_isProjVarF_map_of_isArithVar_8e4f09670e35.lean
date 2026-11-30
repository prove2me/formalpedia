-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:18:34.701734+00:00
-- url     : https://prove2.me/submissions/266666f8-06a9-4671-b7cf-e9037ed04a95

import Mathlib
import Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Theorems.hex_5f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_of_isArithVar_5640a3c8ef08
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiProjPrime_iff_a67b98d88a86


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) :
    IsProjVarF (P.map (MvPolynomial.map (Int.castRingHom ℚ))) D := by
  classical
  have h := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isProjVarQ_of_isArithVar hP
  exact ⟨(GroundTheory.Heights₂.Heights.NumbersDVR.Objects.isMultiProjPrime_iff _).mp h.1, h.2⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel
