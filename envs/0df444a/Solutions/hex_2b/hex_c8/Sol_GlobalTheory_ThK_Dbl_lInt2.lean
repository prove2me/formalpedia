-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.lInt2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:25.246277+00:00
-- url     : https://prove2.me/submissions/a88e5eaa-1b7f-4868-9573-e285f96aaf0c

import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_07.hex_81.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_ConstOfGood
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_Published_HeckeFEModel_hasInf_inv
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_Published_HeckeFEModel_isUnitary_inv
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_44.hex_80.Thm_GlobalTheory_ThK_Dbl_eq_charL
import Theorems.hex_7f.hex_ef.Thm_GlobalTheory_ThK_Dbl_exists_hchar_unitary
import Theorems.hex_7a.hex_d7.Thm_GlobalTheory_ThK_Dbl_hasExp_nu
import Theorems.hex_eb.hex_7c.Thm_GlobalTheory_ThK_Dbl_heckeL_ne_zero
import Theorems.hex_94.hex_04.Thm_GlobalTheory_ThK_Dbl_isCMType_emb
import Theorems.hex_b4.hex_c4.Thm_GlobalTheory_ThK_Dbl_isHecke_nu
import Theorems.hex_5a.hex_eb.Thm_PositivityTheory_ThKRed_HK_heckeL_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.HeckeBridge GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution : LInt2 := by
  intro F E _ _ _ _ _ σ B a a' G X om om' h χ hχ
  haveI := h.base.cm.2.1
  obtain ⟨H, hu, hloc, hinf⟩ := exists_hchar_unitary F E σ h.base.cm X.ν (isHecke_nu h)
  have hφ := isCMType_emb h.base.cm B.emb
  have hn := hinf _ _ (hasExp_nu h)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have k0 := h.geo.kappa
  rcases hχ with rfl | rfl
  · obtain ⟨L, hL, hz⟩ := PositivityTheory.ThKRed.HK.heckeL_ne_zero hφ hu hn ⟨w₀, by have := k0 w₀; omega⟩
    exact ⟨L, hL.1, fun s hs => eq_charL hu hloc hL hs, fun z h1 => hz z fun w => by
      have := k0 w; have := le_abs_self (B.mα w - B.mβ w); omega⟩
  · have hu' := GlobalTheory.Published.HeckeFEModel.isUnitary_inv hu
    obtain ⟨L, hL, hz⟩ := PositivityTheory.ThKRed.HK.heckeL_ne_zero hφ hu' (GlobalTheory.Published.HeckeFEModel.hasInf_inv hn) ⟨w₀, by have := k0 w₀; omega⟩
    refine ⟨L, hL.1, fun s hs => eq_charL hu' (fun W x => ?_) hL hs, fun z h1 => hz z fun w => by
      have := k0 w; have := le_abs_self (B.mα w - B.mβ w); rw [abs_neg]; omega⟩
    rw [Formalism.L2.Host.HChar.loc_inv, hloc]
    exact (map_inv Circle.toUnits _).symm
end GlobalTheory.ThK.Dbl
