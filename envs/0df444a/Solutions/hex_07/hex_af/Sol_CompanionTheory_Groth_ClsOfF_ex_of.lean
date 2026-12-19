-- Prove2me | solution 1 for CompanionTheory.Groth.ClsOfF.ex_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T02:03:26.652894+00:00
-- url     : https://prove2.me/submissions/e4cee4e1-cb41-4b73-8ba6-ec34295b9289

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
import Theorems.hex_d5.hex_c1.Thm_CompanionTheory_Groth_ClsOfF_segCl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_GenericUnitary_IsComplementaryProduct_of_equiv
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_LocGL_IsGenericFor_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c7.hex_50.Thm_GlobalTheory_LocGL_exists_isOrderedForm
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_OneFunctional_Iso_of_equiv
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.ClsOfF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Groth.ClsOfF
theorem _root_.solution (HS : ∀ (𝔪 : Multiset (Segment k)) (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), LFactors 𝔪 x →
      ∃ π : IrrRep (GL (Fin N) k), IsCosocle π.ρ (prodIrr x hd)) (𝔪 : Multiset (Segment k)) :
    ∃ x : IrrGL k, IsL 𝔪 x.rep := by
  obtain ⟨Δ, hΔ⟩ := GlobalTheory.LocGL.exists_isOrderedForm 𝔪
  choose y hy using (segCl (k := k))
  let x : Fin 𝔪.card → IrrGL k := fun i => y (Δ i)
  have hx : LFactors 𝔪 x := ⟨Δ, hΔ, fun i => hy (Δ i)⟩
  obtain ⟨π, hπ⟩ := HS 𝔪 𝔪.card _ x rfl hx
  refine ⟨IrrGL.of π.ρ π.smooth π.irr, 𝔪.card, x, rfl, hx, ?_⟩
  exact hπ.of_equiv (IrrGL.equivOf π.ρ π.smooth π.irr) (.refl _)
end CompanionTheory.Groth.ClsOfF
