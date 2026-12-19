-- Prove2me | solution 1 for PositivityTheory.Groth.cls_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:38:06.465326+00:00
-- url     : https://prove2.me/submissions/70d0c7d5-ec65-4ec3-84a1-ee532abb0dff

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_7b.hex_09.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfSteps
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_32.hex_9a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_NotAboveTransGenSelf
import Definitions.hex_3c.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
import Definitions.hex_8b.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtPOfFineUniq
import Definitions.hex_39.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentProductEquivalence_CsOrderfree
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_68.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleOfContragredientSocleStatement
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_32.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductHasSocleStatement
import Definitions.hex_a8.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsFactorsDualReverseOrderedStatement
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_88.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAllStatement
import Definitions.hex_3b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSegmentDualStatement
import Definitions.hex_bc.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubSegmentProductStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_35.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PeelGood
import Theorems.hex_da.hex_dc.Thm_PositivityTheory_Groth_ClsOfF_comm_of
import Theorems.hex_66.hex_fb.Thm_PositivityTheory_Groth_ClsOfF_stdCos
import Theorems.hex_69.hex_90.Thm_PositivityTheory_Groth_ClsOfF_ex_of
import Theorems.hex_14.hex_e8.Thm_PositivityTheory_Groth_ClsOfF_peelGood
import Theorems.hex_db.hex_ac.Thm_PositivityTheory_Groth_ClsOfF_exh_at
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
import Theorems.hex_2e.hex_76.Thm_GlobalTheory_T_exists_segment_representation
import Theorems.hex_d7.hex_3d.Thm_GlobalTheory_T_irreducible_sub_segment_product
import Theorems.hex_2b.hex_6b.Thm_GlobalTheory_T_langlands_socle_of_order_free
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_50.hex_b1.Thm_GlobalTheory_T_segment_jacquet_all
import Theorems.hex_9f.hex_4e.Thm_GlobalTheory_T_segment_product_word_in_shuffle
import Theorems.hex_c6.hex_39.Thm_PositivityTheory_Exh_cuspEmbP
import Theorems.hex_f4.hex_b6.Thm_PositivityTheory_Exh_juxtP_of_fineUniq
import Theorems.hex_5e.hex_a3.Thm_PositivityTheory_Exh_linkP
import Theorems.hex_64.hex_99.Thm_PositivityTheory_Exh_minP
import Theorems.hex_61.hex_61.Thm_PositivityTheory_Exh_suppP
import Theorems.hex_74.hex_aa.Thm_PositivityTheory_PfEss_Zc2_cs_orderfree
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos PositivityTheory.Exh GlobalTheory.CompanionTheory.ExhGood
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
open ClsOfF
namespace PositivityTheory.Groth
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hI : Zc.Cos.LUnlinkedIrr k)
    (H : PositivityTheory.Exh.MidP k ∧ PositivityTheory.Exh.RefineP k ∧ PositivityTheory.Exh.SwapP k) : Cls k := by
  have hA := PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  obtain ⟨hM, hR, hS⟩ := H
  have hCm : Zc.Cos.LUnlinkedComm k := comm_of hI
  have hF : Zc.LOrderFree k := PositivityTheory.PfEss.Zc2.cs_orderfree hA hCm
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
end PositivityTheory.Groth
