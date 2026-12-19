-- Prove2me | solution 1 for CompanionTheory.Groth.cls_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:40:47.199085+00:00
-- url     : https://prove2.me/submissions/353728ea-a09d-45ec-8e83-5fcfbbec1847

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_53.hex_0e.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfSteps
import Definitions.hex_b7.hex_28.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_12.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_NotAboveTransGenSelf
import Definitions.hex_f7.hex_46.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
import Definitions.hex_48.hex_d4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtPOfFineUniq
import Definitions.hex_98.hex_80.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_SquareIntegrableSegments_SegmentReordering_CsOrderfree
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Mathlib
import Definitions.hex_68.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleOfContragredientSocleStatement
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_32.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductHasSocleStatement
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_a8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsFactorsDualReverseOrderedStatement
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Definitions.hex_b0.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GelfandKazhdanContragredientImports
import Definitions.hex_44.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ProductTransposeInverseDualReverseImports
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_88.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAllStatement
import Definitions.hex_3b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSegmentDualStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_d0.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_PeelGood
import Theorems.hex_4e.hex_c7.Thm_CompanionTheory_Groth_ClsOfF_comm_of
import Theorems.hex_a8.hex_c6.Thm_CompanionTheory_Groth_ClsOfF_stdCos
import Theorems.hex_07.hex_af.Thm_CompanionTheory_Groth_ClsOfF_ex_of
import Theorems.hex_02.hex_b0.Thm_CompanionTheory_Groth_ClsOfF_peelGood
import Theorems.hex_1c.hex_97.Thm_CompanionTheory_Groth_ClsOfF_exh_at
import Theorems.hex_b8.hex_62.Thm_CompanionTheory_Exh_cuspEmbP
import Theorems.hex_8f.hex_c8.Thm_CompanionTheory_Exh_juxtP_of_fineUniq
import Theorems.hex_38.hex_b5.Thm_CompanionTheory_Exh_linkP
import Theorems.hex_c4.hex_ac.Thm_CompanionTheory_Exh_minP
import Theorems.hex_06.hex_f6.Thm_CompanionTheory_Exh_suppP
import Theorems.hex_cb.hex_77.Thm_CompanionTheory_PfEss_Zc2_cs_orderfree
import Theorems.hex_03.hex_cf.Thm_CompanionTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
import Theorems.hex_2e.hex_76.Thm_GlobalTheory_T_exists_segment_representation
import Theorems.hex_d7.hex_3d.Thm_GlobalTheory_T_irreducible_sub_segment_product
import Theorems.hex_2b.hex_6b.Thm_GlobalTheory_T_langlands_socle_of_order_free
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_50.hex_b1.Thm_GlobalTheory_T_segment_jacquet_all
import Theorems.hex_9f.hex_4e.Thm_GlobalTheory_T_segment_product_word_in_shuffle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos CompanionTheory.Exh GlobalTheory.CompanionTheory.ExhGood
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
open ClsOfF
namespace CompanionTheory.Groth
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hI : Zc.Cos.LUnlinkedIrr k)
    (H : CompanionTheory.Exh.MidP k ∧ CompanionTheory.Exh.RefineP k ∧ CompanionTheory.Exh.SwapP k) : Cls k := by
  have hA := CompanionTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  obtain ⟨hM, hR, hS⟩ := H
  have hCm : Zc.Cos.LUnlinkedComm k := comm_of hI
  have hF : Zc.LOrderFree k := CompanionTheory.PfEss.Zc2.cs_orderfree hA hCm
  have hSoc : Zc.LSocleGL k := GlobalTheory.T.langlands_socle_of_order_free hA (GlobalTheory.T.local_langlands_of_irreducible_admissible hA) hF
  have HS := stdCos hZ hI
  have hC : CuspEmbP k := cuspEmbP k hA hR
  exact
    { ex := ex_of HS
      exh := exh_at hM hR hS hC (suppP k)
        (juxtP_of_fineUniq hA hM hR hS hC (GlobalTheory.T.segment_product_word_in_shuffle hA (GlobalTheory.T.segment_jacquet_all hA hZ)) (GlobalTheory.T.irreducible_sub_segment_product hA hZ))
        linkP minP (peelGood HS hSoc)
      free := hF
      soc := hSoc
      jac := GlobalTheory.T.segment_jacquet_all hA hZ
      seg := fun Δ => GlobalTheory.T.exists_segment_representation hA Δ
      unl := hI
      com := hCm }
end CompanionTheory.Groth
