-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFarRen.renumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:53.984497+00:00
-- url     : https://prove2.me/submissions/59589470-3458-4242-bf65-183bd18eefa2

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e3.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VNormSqRenum
import Theorems.hex_03.hex_e2.Thm_GlobalTheory_CompanionTheory_RgFarRen_glRel_renum
import Theorems.hex_df.hex_df.Thm_GlobalTheory_CompanionTheory_RgFarRen_qdet_renum
import Theorems.hex_e8.hex_f1.Thm_GlobalTheory_CompanionTheory_RgFarRen_kHighest_iff
import Theorems.hex_2a.hex_69.Thm_GlobalTheory_CompanionTheory_RgFarRen_rhoC_renum
import Theorems.hex_8e.hex_96.Thm_GlobalTheory_CompanionTheory_RgFarRen_isMinG_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFarRen
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight qdet qminor Tm sgn)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (LocFin)
open PI.UpqRep (vNormSq rhoC nsq)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgFarRen
theorem _root_.solution : CompanionTheory.RgExh.U.Renumber := by
  intro n ε V _ _ E hE s hs
  refine ⟨glRel_renum hE s, fun hU a b x y => hU (s a) (s b) x y, ?_, ?_,
    fun γ u => kHighest_iff E hs γ u, fun γ => isMinG_iff E hs γ, rhoC_renum hs⟩
  · intro hL x
    obtain ⟨S, hS, hK, hx⟩ := hL x
    exact ⟨S, hS, fun a b hab v hv => hK (s a) (s b) hab v hv, hx⟩
  · intro χ hχ Y
    exact (qdet_renum hE s _).trans (hχ Y)
end GlobalTheory.CompanionTheory.RgFarRen
