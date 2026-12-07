-- Prove2me | solution 1 for GlobalTheory.LocLanglands.isSpherical_iff_unr_of_lawsLit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:57.143809+00:00
-- url     : https://prove2.me/submissions/10a9777a-b2d0-46b5-bb52-1532dad63065

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_62.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorRecCompatibleStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWeilDeligneEqDiagonalInvStatement
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LFactorRecCompatible
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_f6.hex_9a.Thm_GlobalTheory_CuspRep_ParLaws_exists_hasSatake
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_LocLanglands_fixed_ne_bot_of_equiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_16.hex_26.Thm_GlobalTheory_SatakeExists_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_c2.hex_ff.Thm_GlobalTheory_T_epsilon_factor_rec_compatible
import Theorems.hex_38.hex_47.Thm_GlobalTheory_T_unramified_weilDeligne_eq_diagonal_inv
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_aa.hex_fa.Thm_GlobalTheory_WeilDeligne_WDRep_unr_diag
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk



set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands
namespace GlobalTheory.LocLanglands
theorem _root_.solution : LanglandsExhaustionGL → LanglandsMultisegments → StandardCosocleGL → ZelevinskyPolynomialRing → GeometricLemma → BernsteinZelevinskyFiniteness → ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (e : AddChar (w.adicCompletion E) Circle → WD h → ℂˣ) (rc : IrrGL (w.adicCompletion E) → WD h), LawsLit a ha e rc → ∀ x : IrrGL (w.adicCompletion E), IsSpherical x.rep ↔ (rc x).unr := by
  intro hEx hMS hSC hZP hGL hBZ E Ω _ _ _ _ _ A w h a ha e rc H x
  constructor
  · intro hs
    obtain ⟨α, hα⟩ := GlobalTheory.SatakeExists.main hBZ (w.adicCompletion E) x.1
      ⟨x.2.rep.V, x.2.rep.ρ, x.2.rep.smooth, x.2.rep.irr⟩ hs
    rw [GlobalTheory.T.epsilon_factor_rec_compatible hEx hMS hSC hZP hGL hBZ E Ω A w h a ha e rc H x α hα]
    exact (WD.unr_mk _).2 (WDRep.unr_diag _)
  · intro hu
    obtain ⟨α, hα⟩ := GlobalTheory.T.unramified_weilDeligne_eq_diagonal_inv E Ω A w h (rc x) hu
    obtain ⟨π, hπ⟩ := GlobalTheory.CuspRep.ParLaws.exists_hasSatake (k := w.adicCompletion E) α
    have φ := equivRep π
    have hπ' : HasSatake (cls π).rep α := ⟨IrrRep.irr _, fixed_ne_bot_of_equiv φ hπ.2.1,
      (IsSubquotient.of_surjective φ.toIntertwiningMap φ.toLinearEquiv.surjective).trans hπ.2.2⟩
    have e1 := GlobalTheory.T.epsilon_factor_rec_compatible hEx hMS hSC hZP hGL hBZ E Ω A w h a ha e rc H (cls π) α hπ'
    have e2 : cls π = x := H.bij.1 (e1.trans hα.symm)
    rw [← e2]
    exact hπ'.2.1
end GlobalTheory.LocLanglands
