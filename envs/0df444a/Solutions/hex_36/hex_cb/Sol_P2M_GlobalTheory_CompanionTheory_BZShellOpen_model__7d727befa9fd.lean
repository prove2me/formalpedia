-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BZShellOpen_model__7d727befa9fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:44.358039+00:00
-- url     : https://prove2.me/submissions/26f6324d-32ae-46e1-a7c9-891d9b9a70f7

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_10.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_41.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
import Theorems.hex_cc.hex_59.Thm_GlobalTheory_CompanionTheory_BZShellOpen_glCast_glCast
import Theorems.hex_21.hex_ca.Thm_GlobalTheory_CompanionTheory_BZShellOpen_model_H
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_CompanionTheory_BZShellOpen_pg_levi
import Theorems.hex_11.hex_c2.Thm_GlobalTheory_CompanionTheory_BZShellOpen_model_cast
import Theorems.hex_23.hex_9b.Thm_GlobalTheory_CompanionTheory_BZShellOpen_mcast_act
import Theorems.hex_9c.hex_49.Thm_GlobalTheory_CompanionTheory_BZShellOpen_exists_line_tensor
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_38.hex_d6.Thm_GlobalTheory_CompanionTheory_MirLevi_sm_mtw
import Theorems.hex_25.hex_7f.Thm_GlobalTheory_CompanionTheory_MirLevi_sm_tw
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_CompanionTheory_MirLevi_smooth_pg
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShellOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.LocGL GlobalTheory.BZSeg
open GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirLevi GlobalTheory.CompanionTheory.BZOnto.PerpSmall
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.BZShellOpen
theorem _root_.solution (t : ℕ) (c : 0 + t = t) (τ : MRep k 0) (σ : GRep k t) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ)
    (h1 : Module.finrank ℂ τ.V = 1) :
    ∃ e : SchF k t σ.V ≃ₗ[ℂ] (mcast c (prodPGn τ σ)).V,
      (∀ x f, e (shiftF x f) = (mcast c (prodPGn τ σ)).ρ (uM t x) (e f)) ∧
      ∀ g f, e (actF (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ g f) = (mcast c (prodPGn τ σ)).ρ (levi k t g) (e f) := by
  have hm : ∀ g, levi k (0 + t) g ∈ HPG k 0 t := fun g => by
    rw [HPG_zero t]
    exact ⟨g, rfl⟩
  have hsm := smooth_pg 0 t (mtw τ (((t : ℕ) : ℝ) / 2)).ρ (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ (sm_mtw hτ _) (sm_tw hσ _)
  obtain ⟨e, e1, e2⟩ := model_H (HPG k 0 t) (HPG_zero t) _ hsm hm
  obtain ⟨w, ι, hι⟩ := exists_line_tensor (W := (mtw τ (((t : ℕ) : ℝ) / 2)).V) (V := (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).V) h1
  obtain ⟨T, T1, T2⟩ := model_cast c ι (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ
    (((extTensor (mtw τ (((t : ℕ) : ℝ) / 2)).ρ (σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ).comp (pgProj k 0 t)).comp
      ((levi k (0 + t)).codRestrict (HPG k 0 t) hm)) (fun g v => by
    show _ = extTensor _ _ (pgProj k 0 t ⟨levi k (0 + t) (glCast c.symm g), hm _⟩) (ι v)
    rw [pg_levi t c, glCast_glCast]
    refine (hι _).trans (Eq.trans ?_ (congrArg _ (hι v)).symm)
    refine Eq.trans ?_ (extTensor_tmul _ _ _ _ _).symm
    have h2 : (mtw τ (((t : ℕ) : ℝ) / 2)).ρ (1 : Mir k 0) w = w := by
      rw [map_one]
      rfl
    exact (congrArg (fun z => z ⊗ₜ[ℂ] ((σ.tw (-((0 + 1 : ℕ) : ℝ) / 2)).ρ g v)) h2).symm)
  obtain ⟨E, E1, E2⟩ := mcast_act c (prodPGn τ σ)
  refine ⟨(T.trans e).trans E, fun x f => ?_, fun g f => ?_⟩
  · exact (congrArg (fun z => E (e z)) (T1 x f)).trans ((congrArg E (e1 _ (T f))).trans (E1 x _))
  · exact (congrArg (fun z => E (e z)) (T2 g f)).trans ((congrArg E (e2 _ (T f))).trans (E2 g _))
end GlobalTheory.CompanionTheory.BZShellOpen
