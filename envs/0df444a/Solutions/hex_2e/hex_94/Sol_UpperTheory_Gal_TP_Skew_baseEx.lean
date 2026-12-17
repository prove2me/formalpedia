-- Prove2me | solution 1 for UpperTheory.Gal.TP.Skew.baseEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:43.484655+00:00
-- url     : https://prove2.me/submissions/51ab728e-7833-41a3-b6f2-2f90a9151991

import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_SpacesExOf
import Definitions.hex_a3.hex_0b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsIsCharAF
import Definitions.hex_78.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdMulShift
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_38.hex_bf.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PsiUnrOfNotLe
import Definitions.hex_83.hex_19.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_BaseEx
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_4e.hex_14.Thm_Formalism_L2_Col_HasBlocks_galois
import Theorems.hex_90.hex_30.Thm_GlobalTheory_BaseGoodPlace_psiUnr_of_not_le
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_CompanionTheory_SW_CharEx_exists_isCharAF
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_f7.hex_a6.Thm_GlobalTheory_GaugeEx_CharZero_exists_isCharAF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4e.hex_20.Thm_GlobalTheory_InertOfConj_unram
import Theorems.hex_62.hex_20.Thm_GlobalTheory_LFun_IsEigenSys_inert
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_Orb_exists_split_place_notMem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_71.hex_b9.Thm_GlobalTheory_SmGL_Segment_Linked_inert
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_StdCharUnrF_psiUnr_of_not_le
import Theorems.hex_39.hex_26.Thm_GlobalTheory_StdRescale_exists_isStd_mulShift
import Theorems.hex_c7.hex_e6.Thm_PositivityTheory_Mix_psiUnr_of_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Skew
namespace UpperTheory.Gal.TP.Skew
theorem _root_.solution : BaseEx := by
  intro F E _ _ _ _ _ σ hc emb mα mβ
  obtain ⟨ψ₀, hψ₀⟩ := GlobalTheory.CompanionTheory.SW.CharEx.exists_isCharAF F
  obtain ⟨a, -, ha⟩ := GlobalTheory.StdRescale.exists_isStd_mulShift F hc.1 ψ₀ hψ₀
  obtain ⟨v₁, -, ⟨τ₁⟩⟩ := GlobalTheory.Orb.exists_split_place_notMem hc ∅
  refine ⟨⟨ψ₀.mulShift (algebraMap F (AF F) a), emb, mα, mβ, ∅,
    fun v => absurd v.2 (Finset.notMem_empty _), v₁, τ₁⟩, rfl, rfl, rfl, rfl, ha, fun hu hg => ?_⟩
  exact
    { cm := hc
      galois := hg.1
      unram := hu
      std := ha
      inert := fun v w h => by
        obtain ⟨h2, h3, hd⟩ := hg.2 v w h
        exact ⟨h2, h3, PositivityTheory.Mix.psiUnr_of_not_le ha v hd⟩
      psiP := fun v hv => absurd hv (Finset.notMem_empty _) }
end UpperTheory.Gal.TP.Skew
