-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Model.fineAt_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:55:56.902161+00:00
-- url     : https://prove2.me/submissions/9d334cd3-638a-4dfa-813c-a2f23fa0aa53

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRelDimAndDiagonalIsLineBundleStatement
import Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullbackStatement
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylorStatement
import Definitions.hex_ee.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfPeriodStatement
import Definitions.hex_e4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliMapOfMarkedPeriodIsometryStatement
import Definitions.hex_d3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompDiagonalBundleStatement
import Definitions.hex_2b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesianStatement
import Definitions.hex_c8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsClassifyMarkedPeriods
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e3.hex_24.Thm_GlobalTheory_CMVal_Euler_LocIn_inv
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_6b.hex_61.Thm_GlobalTheory_T_exists_complexUniformisation_harrisTaylor
import Theorems.hex_3c.hex_f5.Thm_GlobalTheory_T_exists_harrisTaylorModuliObject_pullback
import Theorems.hex_dc.hex_11.Thm_GlobalTheory_T_exists_harrisTaylor_object_of_period
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_T_harrisTaylorObjectPullback_comp_diagonalBundle
import Theorems.hex_4a.hex_3b.Thm_GlobalTheory_T_harrisTaylor_relDim_and_diagonal_isLineBundle
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_T_nonempty_moduliMap_of_marked_period_isometry
import Theorems.hex_7c.hex_c9.Thm_GlobalTheory_T_uniformisationAt_correspond_of_cartesian
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
namespace Model
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ)
    (σ : R →+* ℂ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (M : Model b N) h hL, 0 < N → N.Coprime p →
    b.IsType σ ρ → FineAt (M.univ.fam h hL) σ ρ N (D.Cls N) := by
  intro p _ D R _ b N σ ρ M h hL hN hNp hty
  have tr : ∀ (o : Obj b N (spMap σ)) (y : Sp ℂ ⟶ M.X) (m : ObjMap o M.univ y), y ≫ M.s = spMap σ →
      ∀ h' hL' (D' : PLat D.O D.inv) t Q,
        (∀ e', UnifAt (o.fam h' hL') σ ρ N D' t Q (𝟙 _) e' → ∃ e, UnifAt (M.univ.fam h hL) σ ρ N D' t Q y e) ∧
        (∀ e, UnifAt (M.univ.fam h hL) σ ρ N D' t Q y e → ∃ e', UnifAt (o.fam h' hL') σ ρ N D' t Q (𝟙 _) e') := by
    intro o y m hy h' hL' D' t Q
    have key := GlobalTheory.T.uniformisationAt_correspond_of_cartesian D.O D.inv D.g ρ R R σ σ D.La (M.univ.fam h hL) (o.fam h' hL') N y m.φ m.cart m.act
      ((GlobalTheory.T.harrisTaylorObjectPullback_comp_diagonalBundle p D R b N M.X (Sp ℂ) (Sp ℂ) M.s (spMap σ) (spMap σ) M.univ o o y (𝟙 _)).2 m) m.eta D' t Q (𝟙 _)
      (Category.id_comp _) (by erw [Category.id_comp]; exact hy)
    erw [Category.id_comp] at key
    exact ⟨fun e' he' => (key.1 e' he').imp fun e he => he.1, fun e he => (key.2 e he).imp fun e' he' => he'.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨o, ⟨m⟩⟩ := GlobalTheory.T.exists_harrisTaylorModuliObject_pullback p D R b N M.X (Sp ℂ) M.s (spMap σ) y hy M.univ
    obtain ⟨h', hL'⟩ := GlobalTheory.T.harrisTaylor_relDim_and_diagonal_isLineBundle p D R b N (Sp ℂ) (spMap σ) o
    obtain ⟨D', t, Q, e, hC, hU⟩ := GlobalTheory.T.exists_complexUniformisation_harrisTaylor p D R b N σ ρ o h' hL' hN hNp hty
    obtain ⟨e2, he2⟩ := (tr o y m hy h' hL' D' t Q).1 e hU
    exact ⟨D', t, Q, e2, hC, he2⟩
  · intro D' t Q hC hQ
    obtain ⟨o, h', hL', e, hU⟩ := GlobalTheory.T.exists_harrisTaylor_object_of_period p D R b N σ ρ D' t Q hN hNp hty hC hQ
    obtain ⟨f, ⟨hf, ⟨m⟩⟩, -⟩ := M.rep (Sp ℂ) (spMap σ) o
    obtain ⟨e2, he2⟩ := (tr o f m hf h' hL' D' t Q).1 e hU
    exact ⟨f, e2, he2⟩
  · intro D' D'' t t' Q Q' y y' e e' hU hU' w u hw hQ
    have hy : y ≫ M.s = spMap σ := hU.1
    have hy' : y' ≫ M.s = spMap σ := hU'.1
    obtain ⟨o1, ⟨m1⟩⟩ := GlobalTheory.T.exists_harrisTaylorModuliObject_pullback p D R b N M.X (Sp ℂ) M.s (spMap σ) y hy M.univ
    obtain ⟨o2, ⟨m2⟩⟩ := GlobalTheory.T.exists_harrisTaylorModuliObject_pullback p D R b N M.X (Sp ℂ) M.s (spMap σ) y' hy' M.univ
    obtain ⟨h1, hL1⟩ := GlobalTheory.T.harrisTaylor_relDim_and_diagonal_isLineBundle p D R b N (Sp ℂ) (spMap σ) o1
    obtain ⟨h2, hL2⟩ := GlobalTheory.T.harrisTaylor_relDim_and_diagonal_isLineBundle p D R b N (Sp ℂ) (spMap σ) o2
    obtain ⟨e1, he1⟩ := (tr o1 y m1 hy h1 hL1 D' t Q).2 e hU
    obtain ⟨e2, he2⟩ := (tr o2 y' m2 hy' h2 hL2 D'' t' Q').2 e' hU'
    obtain ⟨m12⟩ := GlobalTheory.T.nonempty_moduliMap_of_marked_period_isometry p D R b N σ ρ o1 o2 h1 hL1 h2 hL2 D' D'' t t' Q Q' e1 e2 w u hN he1 he2 hw hQ
    have hc := (GlobalTheory.T.harrisTaylorObjectPullback_comp_diagonalBundle p D R b N M.X (Sp ℂ) (Sp ℂ) M.s (spMap σ) (spMap σ) M.univ o2 o1 y' (𝟙 _)).1
      ⟨m12⟩ ⟨m2⟩
    obtain ⟨f, -, huniq⟩ := M.rep (Sp ℂ) (spMap σ) o1
    have e1' := huniq y ⟨hy, ⟨m1⟩⟩
    have e2' := huniq (𝟙 _ ≫ y') ⟨by erw [Category.id_comp]; exact hy', hc⟩
    erw [Category.id_comp] at e2'
    rw [e1', e2']
end Model
end GlobalTheory.UPel.HT
