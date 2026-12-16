-- Prove2me | solution 1 for GlobalTheory.BaseChainTop.isItW_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:57.917665+00:00
-- url     : https://prove2.me/submissions/a8e82935-32dc-4cd0-b873-ded9beced3f4

import Mathlib
import Definitions.hex_f1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageY
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualFrameVacuumStepStatement
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_3f.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopStepVectorThetaStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopThetaFunctions
import Theorems.hex_19.hex_ad.Thm_GlobalTheory_BaseChainTop_comb_pureTensorO
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_68.hex_67.Thm_Formalism_IndefR_Eqv_Act_atTau_mem
import Theorems.hex_8a.hex_bd.Thm_Formalism_IndefR_Eqv_Act_oneP_mem
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_6c.hex_56.Thm_Formalism_MainNotions_Gaps_LevGap_comb_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_41.hex_ae.Thm_GlobalTheory_BoxSpan_comb_apply
import Theorems.hex_68.hex_f8.Thm_GlobalTheory_Chain_InnerSteps_theta_pureTensorO
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_36.hex_b4.Thm_GlobalTheory_FinTranslate_atTau_mem
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_FinTranslate_oneP_mem
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_FrComb_comb_apply
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FrComb_om_comb
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_76.hex_e1.Thm_GlobalTheory_GalLift_Vec_theta_pureTensorO
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_d3.hex_10.Thm_GlobalTheory_LastOpPf_comb_apply
import Theorems.hex_98.hex_5e.Thm_GlobalTheory_LastSteps_Good_const_mul
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BaseChainTop
variable {D : D7}
namespace GlobalTheory.BaseChainTop
theorem _root_.solution {V W : HSp D} {S S' : D.what₂.Tau → SPar} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    {M : DSModel V S} {M' : DSModel W S'} {χS χT : (AE D)ˣ →* Circle}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hω : IsWeilDatumO ψ V W χS χT ω) (hθ : IsInfFam θ)
    {f g : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) {b : WO V W →₀ ℂ} (hb : IsFinComb b) (hg : comb ψ V W b f = g)
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M}
    (hI : IsItW θ M M' ω (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') g) It) :
    IsItW θ M M' ω (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f) It := by
  have hψ : IsStdChar D ψ (-1) := hω.std
  have hpt : ∀ φ, IsThetaFunO ψ V W (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f φ) := fun φ =>
    GlobalTheory.Chain.InnerSteps.theta_pureTensorO hψ hθ _ _ _ _ hf φ
  have hrel : ∀ φ, comb ψ V W b (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f φ) =
      pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') g φ := fun φ => by
    rw [← hg]
    exact comb_pureTensorO hψ hθ _ _ _ _ hb hf φ
  have hcomm : ∀ a ∈ GinfC V, ∀ a' ∈ GinfC W, ∀ φ,
      ω (a, a') (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') g φ) =
        comb ψ V W b (ω (a, a') (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f φ)) := fun a ha a' ha' φ => by
    rw [← hrel, GlobalTheory.FrComb.om_comb hω ha ha' hb (hpt φ)]
  refine ⟨hI.ne, hI.bdd, fun τ x hx φ φ' h v => ?_, fun τ X hX φ φ' hd v => ?_, fun τ y hy φ φ' v v' h hv => ?_,
    fun τ X hX φ φ' v v' hd hD => ?_⟩
  · refine hI.eqK τ x hx φ φ' ?_ v
    rw [hcomm _ (Formalism.IndefR.Eqv.Act.atTau_mem θ τ x) 1 (one_mem _) φ, ← h, hrel]
  · refine hI.eqg τ X hX φ φ' (fun z => ?_) v
    have e1 : (fun t : ℝ => ω (oneP θ V τ X t, 1) (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') g φ) z) =
        fun t => ∑ x ∈ b.support, b x * (ψ (symplOH V W z x) *
          ω (oneP θ V τ X t, 1) (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f φ) (z + x)) := funext fun t => by
      rw [hcomm _ (Formalism.IndefR.Eqv.Act.oneP_mem θ τ X t) 1 (one_mem _) φ, GlobalTheory.FrComb.comb_apply]
    rw [e1, ← hrel φ', GlobalTheory.FrComb.comb_apply]
    exact HasDerivAt.fun_sum fun x _ => ((hd (z + x)).const_mul _).const_mul _
  · refine hI.invK τ y hy φ φ' v v' ?_ hv
    rw [hcomm 1 (one_mem _) _ (Formalism.IndefR.Eqv.Act.atTau_mem θ τ y) φ, ← h, hrel]
  · refine hI.invg τ X hX φ φ' v v' (fun z => ?_) hD
    have e1 : (fun t : ℝ => ω (1, oneP θ W τ X t) (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') g φ) z) =
        fun t => ∑ x ∈ b.support, b x * (ψ (symplOH V W z x) *
          ω (1, oneP θ W τ X t) (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f φ) (z + x)) := funext fun t => by
      rw [hcomm 1 (one_mem _) _ (Formalism.IndefR.Eqv.Act.oneP_mem θ τ X t) φ, GlobalTheory.FrComb.comb_apply]
    rw [e1, ← hrel φ', GlobalTheory.FrComb.comb_apply]
    exact HasDerivAt.fun_sum fun x _ => ((hd (z + x)).const_mul _).const_mul _
end GlobalTheory.BaseChainTop
