-- Prove2me | solution 1 for P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:29.525482+00:00
-- url     : https://prove2.me/submissions/f44ae019-d77f-4aab-8609-c6500668f861

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_16.hex_bd.Thm_PositivityTheory_ThKW_Sw_continuous_trW
import Theorems.hex_cc.hex_76.Thm_PositivityTheory_ThKW_Sw_symplOH_tr
import Theorems.hex_81.hex_94.Thm_P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_03.hex_2d.Thm_GlobalTheory_DualSwap_symplOH_tr
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {f : WOF F E nS nT → ℂ} (h : IsThetaFunOF σ JS JT ξ₀ ψ f) : IsThetaFunOF σ JT' JS' ξ₀ ψ (trW f) where
  quasi γ w := by
    have := h.quasi γᵀ wᵀ
    rw [← symplOH_tr σ hS hT] at this
    exact this
  level := by
    obtain ⟨U, hU, hU'⟩ := h.level
    refine ⟨U.comap trAW, hU.preimage continuous_trW, fun u hu hu' => ?_⟩
    have := congrArg trW (hU' uᵀ hu (congrArg Matrix.transpose hu'))
    rwa [trW_heis' σ hS hT] at this
  cont := h.cont.comp continuous_trW
  smooth k L hL hL' w :=
    h.smooth k (trAW.comp L) (continuous_trW.comp hL) (fun t => congrArg Matrix.transpose (hL' t)) wᵀ
end PositivityTheory.ThKW.Sw
