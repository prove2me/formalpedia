-- Prove2me | Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:09:42.498107+00:00
-- url     : https://prove2.me/theorems/671a099a-89b9-5cc2-be06-fc96fc297f88
-- title:
--   Sph Comm2
-- statement:
--   Definitions and structural lemmas for Sph Comm2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/SphComm2.lean

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CommStar
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_82.hex_48.Thm_GlobalTheory_CapelliCoef_IsCoef_top
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_Dec_GelfSepProof_gen
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_c7.hex_e0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_add
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
structure Alg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Q : Submodule ℂ H) [CompleteSpace Q]
    {Γ : Type} (op : Γ → (H →L[ℂ] H)) (v : Γ → ℂ) : Type 1 where
  B : Type
  [cr : CommRing B]
  [sr : StarRing B]
  [al : Algebra ℂ B]
  [sm : StarModule ℂ B]
  R : B →⋆ₐ[ℂ] (Q →L[ℂ] Q)
  P : B →⋆ₐ[ℂ] ℂ
  F : B →⋆ₐ[ℂ] (H →L[ℂ] H)
  ι : Γ → B
  hF : ∀ x, F (ι x) = op x
  hP : ∀ x, P (ι x) = v x
  hR : ∀ y (q : Q), (R y q : H) = F y q
  top : StarAlgebra.adjoin ℂ (Set.range ι) = ⊤
attribute [instance] Alg.cr Alg.sr Alg.al Alg.sm
def AlgEx : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Q : Submodule ℂ H)
  [CompleteSpace Q] (Γ : Type) (op : Γ → (H →L[ℂ] H)) (v : Γ → ℂ), (∀ x y, Commute (op x) (op y)) →
  (∀ x y, Commute (op x) (star (op y))) → (∀ x, ∀ f ∈ Q, op x f ∈ Q ∧ star (op x) f ∈ Q) → Nonempty (Alg Q op v)
def PeakAlg : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Q : Submodule ℂ H)
  [CompleteSpace Q] (Γ : Type) (op : Γ → (H →L[ℂ] H)) (v : Γ → ℂ) (𝔄 : Alg Q op v) (arch : Γ → Prop) (a₀ x : Γ) (ρ : ℝ),
  arch a₀ → v a₀ = 1 → 0 < ρ →
  (∀ s : 𝔄.B →⋆ₐ[ℂ] ℂ, (∀ y, ‖s y‖ ≤ ‖𝔄.R y‖) → (∀ γ, arch γ → s (𝔄.ι γ) = v γ) → ‖s (𝔄.ι x)‖ < ρ) →
  ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (w : J → List ({γ // arch γ} × Bool)),
    ∑ j, c j * wdVal (fun γ : {γ // arch γ} => v γ) (w j) = 1 ∧
      ‖(op x * ((∑ j, c j • wdVal (fun γ : {γ // arch γ} => op γ) (w j)) * op a₀)) ∘L Q.subtypeL‖ < ρ
def PowNorm : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Q : Submodule ℂ H) (U : H →L[ℂ] H) (ρ : ℝ),
  (∀ f ∈ Q, U f ∈ Q) → ‖U ∘L Q.subtypeL‖ ≤ ρ → ∀ k : ℕ, (∀ f ∈ Q, (U ^ k) f ∈ Q) ∧ ‖(U ^ k) ∘L Q.subtypeL‖ ≤ ρ ^ k
def ConvMul : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (f : B.I → H E B.a B.b → ℂ), (∀ i, Continuous (f i)) →
  (∀ t t' : PT B, t.Ok → t'.Ok → PositivityTheory.Rg.BcB.E.conv B.D.μ (t.mul t').Φ f =
    PositivityTheory.Rg.BcB.E.conv B.D.μ t.Φ (PositivityTheory.Rg.BcB.E.conv B.D.μ t'.Φ f)) ∧
  ∀ ψ ψ' : Matrix B.κ B.κ (Hf E B.a B.b → ℂ), IsFinM ψ → IsFinM ψ' →
    convF B.ν (mulF B.ν ψ ψ') f = convF B.ν ψ (convF B.ν ψ' f) ∧ convF B.ν (ψ + ψ') f = convF B.ν ψ f + convF B.ν ψ' f ∧
      ∀ c : ℂ, convF B.ν (c • ψ) f = c • convF B.ν ψ f ∧ convF B.ν ψ (c • f) = c • convF B.ν ψ f
def RealAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (Q : Submodule ℂ B.Hb) [CompleteSpace Q] (Γ : Type) [Countable Γ]
  (t : Γ → PT B) (v : Γ → ℂ) (𝔄 : Alg Q (fun x => (t x).op) v) (a₀ : Γ) (g : ℕ → B.Hb) (s : 𝔄.B →⋆ₐ[ℂ] ℂ), (∀ x, (t x).Ok) →
  Keeps B Q → Tests B Q g → (∀ y, ‖s y‖ ≤ ‖𝔄.R y‖) → s (𝔄.ι a₀) ≠ 0 → Realised t a₀ g fun x => s (𝔄.ι x)
def RepAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) χa χb,
  (∀ (C : Cmb B) ψ R, C.Ok ψ R → IsTestM C.Φ ∧ IsROp B.D C.Φ C.op) ∧
  (∀ t : PT B, t.Ok → Rep B χa χb t.ψ (t.val χa χb) (max t.T t.r) t.op) ∧
  (∀ ψ v R R' U, R ≤ R' → Rep B χa χb ψ v R U → Rep B χa χb ψ v R' U) ∧
  ∀ ψ ψ' v v' R R' U U', Rep B χa χb ψ v R U → Rep B χa χb ψ' v' R' U' →
    Rep B χa χb (mulF B.ν ψ ψ') (v * v') (R + R' + B.c) (U * U')
def WordRep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) χa χb (Γ : Type) (t : Γ → PT B) (t₀ : PT B) (J : Type) [Fintype J] (c : J → ℂ)
  (w : J → List (Γ × Bool)), (∀ v, IsHerm (χa v)) → (∀ v, IsHerm (χb v)) → t₀.Ok → (∀ x, (t x).Ok ∧ (t x).ψ = t₀.ψ) →
  mulF B.ν t₀.ψ t₀.ψ = t₀.ψ → adjF t₀.ψ = t₀.ψ → ∃ R, 0 ≤ R ∧
    Rep B χa χb t₀.ψ ((∑ j, c j * wdVal (fun x => (t x).val χa χb) (w j)) * t₀.val χa χb) R
      ((∑ j, c j • wdVal (fun x => (t x).op) (w j)) * t₀.op)
def PeakRun : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (Q : Submodule ℂ B.Hb) [CompleteSpace Q] χa χb (Γ : Type) [Countable Γ]
  (t : Γ → PT B) (arch : Γ → Prop) (a₀ x : Γ) (g : ℕ → B.Hb) (ρ : ℝ), GenOk t → Keeps B Q → Tests B Q g →
  (∀ v, IsHerm (χa v)) → (∀ v, IsHerm (χb v)) → arch a₀ → (t a₀).val χa χb = 1 → (∀ γ, arch γ → (t γ).ψ = (t a₀).ψ) →
  mulF B.ν (t a₀).ψ (t a₀).ψ = (t a₀).ψ → adjF (t a₀).ψ = (t a₀).ψ → 0 < ρ →
  (∀ s : Γ → ℂ, (∀ γ, arch γ → s γ = (t γ).val χa χb) → Realised t a₀ g s → ‖s x‖ < ρ) →
  ∃ V R, 0 ≤ R ∧ Rep B χa χb (t a₀).ψ 1 R V ∧ ‖((t x).op * V) ∘L Q.subtypeL‖ < ρ
def ArEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b), Nonempty (Ar l₁ l₂ D)
def LefL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D), VCAll A.blk (Tl l₁) (Tl l₂) ∧
  ∀ v k k' val val' T, IsMult A.μa (Ml l₁ v) k val T → IsMult A.μb (Ml l₂ v) k' val' T →
    LefAt A.μa A.μb (l₁ v) (l₂ v) (val (chi l₁ v) * val' (chi l₂ v))
      fun y => phiOf (Ml l₁ v) (Tl l₁ v) k y.1 * phiOf (Ml l₂ v) (Tl l₂ v) k' y.2
def PtOk : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D), (∀ v, IsHerm (chi l₁ v)) ∧ (∀ v, IsHerm (chi l₂ v)) ∧
  (∀ wa wb ψ, IsFinM ψ → (A.pt wa wb ψ).Ok) ∧ (∀ ψ, (A.ptB ψ).val (chi l₁) (chi l₂) = 1) ∧
  ∀ wa wb ψ χa χb, (A.pt wa wb ψ).val χa χb =
    (∏ v, zVal (wa v) (χa v)) * (∏ v, zVal (wb v) (χb v)) * (A.ptB ψ).val χa χb
def LvEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (Z : Finset (Pl E)) (φ : ∀ w : Pl E, LF a b w),
  (∀ w ∈ Z, Lc (K2 a b w) (φ w)) → ∃ L : Lv a b Z, L.Fix φ
def LocAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (Z : Finset (Pl E)) (L : Lv a b Z) (w : Pl E),
  IsHecke ((L.L₁ w).prod (L.L₂ w)) (L.ln w) ∧ lfStar (L.ln w) = L.ln w ∧ (w ∉ Z → L.ln w = (K2 a b w : Set _).indicator 1) ∧
  (∀ f : LF a b w, IsHecke ((L.L₁ w).prod (L.L₂ w)) f → PositivityTheory.Rg.BcN.F2.mconv f (L.ln w) = f ∧ PositivityTheory.Rg.BcN.F2.mconv (L.ln w) f = f) ∧
  ∀ f : LF a b w, IsHecke (K2 a b w) f → PositivityTheory.Rg.BcN.F2.mconv f ((K2 a b w : Set _).indicator 1) = f ∧
    PositivityTheory.Rg.BcN.F2.mconv ((K2 a b w : Set _).indicator 1) f = f ∧ IsHecke (K2 a b w) (lfStar f)
def SphComm2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E) (f f' : LF a b w), IsHecke (K2 a b w) f → IsHecke (K2 a b w) f' →
  PositivityTheory.Rg.BcN.F2.mconv f f' = PositivityTheory.Rg.BcN.F2.mconv f' f
def PositionTest : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), SplitIn S Z →
  L.Fix L.ln ∧ IsTestP L.ln ∧ ∀ φ, L.Fix φ → (∀ w ∈ Z, Lc (K2 a b w) (φ w)) ∧ ∀ T e, IsTestP (intersection_update_fsHerm_neg_one Z T φ e)
def FfAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)), IsSection S → A.blk.vol ≠ 0 ∧
  ∀ φ₁ φ₂ : ∀ w : Pl E, LF a b w, IsTestP φ₁ → IsTestP φ₂ → IsFinM (A.ff S φ₁ φ₂) ∧
    adjF (A.ff S φ₁ φ₂) = A.ff S (fun w => lfStar (φ₁ w)) (fun w => lfStar (φ₂ w)) ∧
    (IsTestP fun w => lfStar (φ₁ w)) ∧ (IsTestP fun w => lfStar (φ₂ w)) ∧
    ∀ φ₁' φ₂' : ∀ w : Pl E, LF a b w, IsTestP φ₁' → IsTestP φ₂' → mulF A.ν (A.ff S φ₁ φ₂) (A.ff S φ₁' φ₂') =
      A.ff S (fun w => PositivityTheory.Rg.BcN.F2.mconv (φ₁ w) (φ₁' w)) (fun w => PositivityTheory.Rg.BcN.F2.mconv (φ₂ w) (φ₂' w))
def HkMul : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  IsFinM (A.idm S L) ∧ mulF A.ν (A.idm S L) (A.idm S L) = A.idm S L ∧ adjF (A.idm S L) = A.idm S L ∧
  (∀ T, A.hk S L T (fun _ => .one) (fun _ => .one) = A.idm S L) ∧ (∀ e₁ e₂, A.hk S L ∅ e₁ e₂ = A.idm S L) ∧
  (∀ T φ e₁ e₂, L.Fix φ → IsFinM (A.fx S L T φ e₁ e₂) ∧ mulF A.ν (A.fx S L T φ e₁ e₂) (A.idm S L) = A.fx S L T φ e₁ e₂ ∧
    ∀ e₁' e₂', mulF A.ν (A.fx S L T φ e₁ e₂) (A.hk S L T e₁' e₂') =
      A.fx S L T φ (fun w => (e₁ w).mul (e₁' w)) (fun w => (e₂ w).mul (e₂' w))) ∧
  (∀ T e₁ e₂, IsFinM (A.hk S L T e₁ e₂) ∧ mulF A.ν (A.idm S L) (A.hk S L T e₁ e₂) = A.hk S L T e₁ e₂) ∧
  ∀ T w e₁ e₂, w ∉ T → A.hk S L (insert w T) e₁ e₂ = mulF A.ν (A.hk S L {w} e₁ e₂) (A.hk S L T e₁ e₂)
def HkComm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ T T' e₁ e₂ e₁' e₂', mulF A.ν (A.hk S L T e₁ e₂) (A.hk S L T' e₁' e₂') = mulF A.ν (A.hk S L T' e₁' e₂') (A.hk S L T e₁ e₂) ∧
    mulF A.ν (A.hk S L T e₁ e₂) (adjF (A.hk S L T' e₁' e₂')) = mulF A.ν (adjF (A.hk S L T' e₁' e₂')) (A.hk S L T e₁ e₂)
def HkLin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ w ∈ S, w ∉ Z → ∀ (x y z : Ex (Fin (a + 1) × Fin (b + 1))) (c : ℂ),
    A.hk S L {w} (fun _ => x.add y) (fun _ => z) = A.hk S L {w} (fun _ => x) (fun _ => z) + A.hk S L {w} (fun _ => y) (fun _ => z) ∧
    A.hk S L {w} (fun _ => .smul c x) (fun _ => z) = c • A.hk S L {w} (fun _ => x) (fun _ => z) ∧
    (IsSplitAt w →
      A.hk S L {w} (fun _ => z) (fun _ => x.add y) = A.hk S L {w} (fun _ => z) (fun _ => x) + A.hk S L {w} (fun _ => z) (fun _ => y) ∧
      A.hk S L {w} (fun _ => z) (fun _ => .smul c x) = c • A.hk S L {w} (fun _ => z) (fun _ => x)) ∧
    (¬ IsSplitAt w → A.hk S L {w} (fun _ => z) (fun _ => x) = A.hk S L {w} (fun _ => z) (fun _ => y))
def GenSt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ T e₁ e₂, GenOk (A.gen S L T e₁ e₂) ∧ Countable (Gam a b S Z)
def KgFacts : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : ∀ w : Pl E, Subgroup (GLw n w)),
  IsSection S → SplitIn S Z → (∀ w, IsOpen (L w : Set (GLw n w)) ∧ L w ≤ KGL w n) → (∀ w ∉ Z, L w = KGL w n) →
  IsOpen (Kg S L : Set (GL (Fin n) (Af E))) ∧ Kg S L ≤ Kf E n ∧ ∀ w, Off Z w → ∀ k ∈ KGL w n, locGL E n w k ∈ Kg S L
def IdmAct : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  (∀ x y, ∀ u₁ ∈ Kg S L.L₁, ∀ u₂ ∈ Kg S L.L₂, ∀ h, A.idm S L x y ((u₁, u₂) * h) = A.idm S L x y h) ∧
  (∀ T φ e₁ e₂, L.Fix φ → ∀ x y, ∀ u₁ ∈ Kg S L.L₁, ∀ u₂ ∈ Kg S L.L₂, ∀ h,
    A.fx S L T φ e₁ e₂ x y ((u₁, u₂) * h) = A.fx S L T φ e₁ e₂ x y h) ∧
  ∀ f : A.blk.I → H E a b → ℂ, LevelF (Kg S L.L₁) (Kg S L.L₂) f → convF A.ν (A.idm S L) f = f
def HkVal : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (f : A.blk.I → H E a b → ℂ) (t₁ t₂ : Pl E → Fin (a + 1) × Fin (b + 1) → ℂ) (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))),
    TEv S T e₂ → Disjoint T Z → (∀ i, Continuous (f i)) → LevelF (Kg S L.L₁) (Kg S L.L₂) f →
    (∀ w ∈ T, ∀ p, convF A.ν (A.hk1 S L w p false) f = t₁ w p • f ∧
      (IsSplitAt w → convF A.ν (A.hk1 S L w p true) f = t₂ w p • f)) →
    convF A.ν (A.hk S L T e₁ e₂) f = (∏ w ∈ T, (e₁ w).ev (t₁ w) * (e₂ w).ev (t₂ w)) • f
def SatRead₁ : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (f : A.blk.I → H E a b → ℂ), f ≠ 0 → (∀ i, Continuous (f i)) → LevelF (Kg S L.L₁) (Kg S L.L₂) f → SmSlices f →
    ∀ w ∈ S, w ∉ Z → ∀ t : Fin (a + 1) × Fin (b + 1) → ℂ, (∀ p, convF A.ν (A.hk1 S L w p false) f = t p • f) →
    ∃ B₁ B₂ : Multiset ℂˣ, B₁.card = a ∧ B₂.card = b ∧ (∀ p, t p = satEig (qV E w) a B₁ p.1 * satEig (qV E w) b B₂ p.2) ∧
      (∀ φ ∈ slices₁ f, φ ≠ 0 → IsSatVecGL w (UpperTheory.V.Cj.S.fL a w) φ B₁) ∧
      ∀ φ ∈ slices₂ f, φ ≠ 0 → IsSatVecGL w (UpperTheory.V.Cj.S.fL b w) φ B₂
def SatRead₂ : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (f : A.blk.I → H E a b → ℂ), f ≠ 0 → (∀ i, Continuous (f i)) → LevelF (Kg S L.L₁) (Kg S L.L₂) f → SmSlices f →
    ∀ w ∈ S, w ∉ Z → IsSplitAt w → ∀ t : Fin (a + 1) × Fin (b + 1) → ℂ, (∀ p, convF A.ν (A.hk1 S L w p true) f = t p • f) →
    ∃ B₁ B₂ : Multiset ℂˣ, B₁.card = a ∧ B₂.card = b ∧
      (∀ p, t p = satEig (qV E w) a (inv B₁) p.1 * satEig (qV E w) b (inv B₂) p.2) ∧
      (∀ φ ∈ slices₁ f, φ ≠ 0 → IsSatVecGL (cPl w) (UpperTheory.V.Cj.S.fL a (cPl w)) φ B₁) ∧
      ∀ φ ∈ slices₂ f, φ ≠ 0 → IsSatVecGL (cPl w) (UpperTheory.V.Cj.S.fL b (cPl w)) φ B₂
def PackStep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b),
  ∃ (W₁ : Submodule ℂ (Kinf E a → ℂ)) (W₂ : Submodule ℂ (Kinf E b → ℂ)), FiniteDimensional ℂ W₁ ∧ FiniteDimensional ℂ W₂ ∧
  ∀ (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
    ∀ T e₁ e₂ (s : Gam a b S Z → ℂ) (f : A.blk.I → H E a b → ℂ), s (.inl ()) ≠ 0 → Eig (A.gen S L T e₁ e₂) s f →
    ∃ (χa : InfinitePlace E → Inf a) (χb : InfinitePlace E → Inf b),
      (∀ v r m, GlobalTheory.Dec.gelfVal (χa v r) m = s (.inr (.inl (v, r, m, false))) / s (.inl ())) ∧
      (∀ v r m, GlobalTheory.Dec.gelfVal (χb v r) m = s (.inr (.inl (v, r, m, true))) / s (.inl ())) ∧
      LevelF (Kg S L.L₁) (Kg S L.L₂) f ∧ SmSlices f ∧
      (∀ φ ∈ slices₁ f, IsAutForm φ ∧ TypeB (Kg S L.L₁) W₁ φ ∧ UpperTheory.V.Cj.S.HasCap φ (mOf χa)) ∧
      (∀ φ ∈ slices₂ f, IsAutForm φ ∧ TypeB (Kg S L.L₂) W₂ φ ∧ UpperTheory.V.Cj.S.HasCap φ (mOf χb)) ∧
      ∀ y, convF A.ν (A.gen S L T e₁ e₂ (.inr (.inr y))).ψ f = (s (.inr (.inr y)) / s (.inl ())) • f
def ReadOne : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b),
  ∃ (W₁ : Submodule ℂ (Kinf E a → ℂ)) (W₂ : Submodule ℂ (Kinf E b → ℂ)), FiniteDimensional ℂ W₁ ∧ FiniteDimensional ℂ W₂ ∧
  ∀ (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
    ∀ T e₁ e₂ (s : Gam a b S Z → ℂ) (f : A.blk.I → H E a b → ℂ), TIn S T e₂ → Disjoint T Z → s (.inl ()) ≠ 0 →
    Eig (A.gen S L T e₁ e₂) s f →
    ∃ (χa : InfinitePlace E → Inf a) (χb : InfinitePlace E → Inf b) (φ₁ : Sm E a) (φ₂ : Sm E b) (B₁ B₂ : Pl E → Multiset ℂˣ),
      (∀ v r m, GlobalTheory.Dec.gelfVal (χa v r) m = s (.inr (.inl (v, r, m, false))) / s (.inl ())) ∧
      (∀ v r m, GlobalTheory.Dec.gelfVal (χb v r) m = s (.inr (.inl (v, r, m, true))) / s (.inl ())) ∧
      φ₁ ∈ slices₁ f ∧ φ₁ ≠ 0 ∧ IsAutForm φ₁ ∧ TypeB (Kg S L.L₁) W₁ φ₁ ∧ UpperTheory.V.Cj.S.HasCap φ₁ (mOf χa) ∧
      φ₂ ≠ 0 ∧ IsAutForm φ₂ ∧ TypeB (Kg S L.L₂) W₂ φ₂ ∧ UpperTheory.V.Cj.S.HasCap φ₂ (mOf χb) ∧
      (∀ w, Off Z w → (B₁ w).card = a ∧ (B₂ w).card = b ∧ IsSatVecGL w (UpperTheory.V.Cj.S.fL a w) φ₁ (B₁ w) ∧
        IsSatVecGL w (UpperTheory.V.Cj.S.fL b w) φ₂ (B₂ w)) ∧
      s (.inr (.inr (.inr ()))) / s (.inl ()) = val T e₁ e₂ B₁ B₂
def ValLim : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) (B₁ B₂ : ℕ → Pl E → Multiset ℂˣ)
  (C₁ C₂ : Pl E → Multiset ℂˣ),
  (∀ w, w ∈ T ∨ cPl w ∈ T → (C₁ w).card = a ∧ (C₂ w).card = b ∧ (∀ k, (B₁ k w).card = a ∧ (B₂ k w).card = b) ∧
    (∀ i : ℕ, Tendsto (fun k => satEig (qV E w) a (B₁ k w) i) atTop (𝓝 (satEig (qV E w) a (C₁ w) i))) ∧
    ∀ i : ℕ, Tendsto (fun k => satEig (qV E w) b (B₂ k w) i) atTop (𝓝 (satEig (qV E w) b (C₂ w) i))) →
  Tendsto (fun k => val T e₁ e₂ (B₁ k) (B₂ k)) atTop (𝓝 (val T e₁ e₂ C₁ C₂))
def SatCard : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (D : CD E n) (w : Pl E) (B : Multiset ℂˣ), D.Sat w B → B.card = n
def InfLimit : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z) T e₁ e₂
  (s : Gam a b S Z → ℂ) (sk : ℕ → Gam a b S Z → ℂ) (χa : ℕ → InfinitePlace E → Inf a) (χb : ℕ → InfinitePlace E → Inf b),
  (∀ γ, γ.arch → s γ = (A.gen S L T e₁ e₂ γ).val (chi l₁) (chi l₂)) → (∀ x, Tendsto (fun k => sk k x) atTop (𝓝 (s x))) →
  (∀ k v r m, GlobalTheory.Dec.gelfVal (χa k v r) m = sk k (.inr (.inl (v, r, m, false))) / sk k (.inl ())) →
  (∀ k v r m, GlobalTheory.Dec.gelfVal (χb k v r) m = sk k (.inr (.inl (v, r, m, true))) / sk k (.inl ())) →
  s (.inl ()) = 1 ∧
  (∀ τ (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, Multiset.Rel (fun x y => ‖x - y‖ ≤ ε) (mOf (χa k) τ) (mOf (chi l₁) τ)) ∧
    ∀ τ (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, Multiset.Rel (fun x y => ‖x - y‖ ≤ ε) (mOf (χb k) τ) (mOf (chi l₂) τ)
def TestsEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (l₁ : InfinitePlace E → DomWeight n) (l₂ : InfinitePlace E → DomWeight 0)
  (D : Dom E n 0) (A : Ar l₁ l₂ D) (π : CuspSub E n), ThetaFix π → ∀ (K : Subgroup (GL (Fin n) (Af E)))
  (W : Submodule ℂ (Kinf E n → ℂ)), IsOpen (K : Set (GL (Fin n) (Af E))) → K ≤ Kf E n → FiniteDimensional ℂ W →
  Keeps A.blk (piSp D π A.blk.I) ∧ Keeps A.blk (piSp D π A.blk.I)ᗮ ∧
    ∃ g : ℕ → A.blk.Hb, Tests A.blk (piSp D π A.blk.I)ᗮ g ∧ Sees A.blk g {π} K W
def RegS : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (S : Set (Pl E)) (u₁ : GL (Fin a) E) (u₂ : GL (Fin b) E), IsTransl u₁ → IsTransl u₂ →
  ∀ φ₁ φ₂ : ∀ w : Pl E, LF a b w, IsTestP φ₁ → IsTestP φ₂ →
  (∃ w ∈ S, IsSplitAt w ∧ ∀ y z, φ₁ w y ≠ 0 → φ₂ w z ≠ 0 → ((y * z).1.val.charpoly * (y * z).2.val.charpoly).Separable) →
  (∀ d x h₂, finFn S φ₁ φ₂ ((gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E a) x (ratGL E a d)), h₂) * (ratF E a u₁, ratF E b u₂)⁻¹) ≠ 0 →
    IsRegD d) ∧
  ∀ d x h₁, finFn S φ₁ φ₂ ((h₁, gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E b) x (ratGL E b d))) * (ratF E a u₁, ratF E b u₂)⁻¹) ≠ 0 →
    IsRegD d
def PowRep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (u₁ : GL (Fin a) E) (u₂ : GL (Fin b) E) φ T (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) U (R : ℝ), L.Fix φ → 0 ≤ R →
    Rep A.blk (chi l₁) (chi l₂) (A.hk S L T e₁ e₂) 1 R U →
    (A.ptB (A.fx S L T φ (fun _ => .one) fun _ => .one)).Ok ∧ (A.ptB (rt u₁ u₂ (A.idm S L))).Ok ∧
    ∃ r₀ r₁ : ℝ, 0 ≤ r₀ ∧ 0 ≤ r₁ ∧ ∀ k : ℕ, Rep A.blk (chi l₁) (chi l₂)
      (rt u₁ u₂ (A.fx S L T φ (fun w => (e₁ w).pow k) fun w => (e₂ w).pow k)) 1 (r₀ + k * r₁)
      ((A.ptB (A.fx S L T φ (fun _ => .one) fun _ => .one)).op * U ^ k * (A.ptB (rt u₁ u₂ (A.idm S L))).op)
def CmbTest : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (D : Dom E a b) (A : Ar l₁ l₂ D) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (u₁ : GL (Fin a) E) (u₂ : GL (Fin b) E), IsTransl u₁ → IsTransl u₂ → ∃ c : ℝ, 0 ≤ c ∧
  ∀ φ T (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) (C : Cmb A.blk) (R : ℝ), L.Fix φ → (∃ w ∈ Z, RegAt2 a b w (φ w)) → 0 ≤ R →
    C.Ok (rt u₁ u₂ (A.fx S L T φ e₁ e₂)) R →
    (∀ j ∈ C.s, D4.IsTest2J (trM (C.t j).Φ A.tw) (c * (1 + R))) ∧ D4.IsTest2J (trM C.Φ A.tw) (c * (1 + R))
def SeenFam : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), SplitIn S Z →
  ∀ φ T (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))), L.Fix φ → TIn S T e₂ → (∀ w ∈ Z, seen φ L.ln w = φ w) ∧
    ∀ k, TEv S T (fun w => (e₂ w).pow k) ∧ seen (intersection_update_fsHerm_neg_one Z T φ fun w => (e₁ w).pow k) (intersection_update_fsHerm_neg_one Z T L.ln fun w => (e₂ w).pow k) = fam Z T φ e₁ e₂ k ∧
      IsTestP (fam Z T φ e₁ e₂ k) ∧ val T (fun w => (e₁ w).pow k) (fun w => (e₂ w).pow k) = fun B₁ B₂ => val T e₁ e₂ B₁ B₂ ^ k
def CmbEll : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a)
  (l₂ : InfinitePlace E → DomWeight b) (D : Dom E a b) (A : Ar l₁ l₂ D) (μ₁ : Measure (GA E a)) (μ₂ : Measure (GA E b)),
  μ₁.IsHaarMeasure → μ₂.IsHaarMeasure → ∃ κ : ℂ, κ ≠ 0 ∧
  ∀ (S : Set (Pl E)) (Z : Finset (Pl E)) (L : Lv a b Z), IsSection S → SplitIn S Z →
  ∀ (u₁ : GL (Fin a) E) (u₂ : GL (Fin b) E), IsTransl u₁ → IsTransl u₂ →
  ∀ φ T (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) (k : ℕ) (C : Cmb A.blk) (R : ℝ), L.Fix φ → (∃ w ∈ Z, RegAt2 a b w (φ w)) → TIn S T e₂ → 0 ≤ R →
    C.Ok (rt u₁ u₂ (A.fx S L T φ (fun w => (e₁ w).pow k) fun w => (e₂ w).pow k)) R →
    ellSum2 μ₁ μ₂ (trM C.Φ A.tw) = κ * C.val (chi l₁) (chi l₂) * geomSt2 S l₁ l₂ (fam Z T φ e₁ e₂ k)
def CmbPi : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → ∃ l₁ : InfinitePlace E → DomWeight n,
    (∀ v, π.HasInfChar v.embedding (infOfWeight (l₁ v))) ∧
    ∀ (l₂ : InfinitePlace E → DomWeight 0) (D : Dom E n 0) (A : Ar l₁ l₂ D) (S : Set (Pl E)), IsSection S →
    ∀ Z : Finset (Pl E), SplitIn S Z → ∀ (B : Pl E → Multiset ℂˣ) (τ : ∀ w : Pl E, SmIrr (GLw n w)),
    (∀ w, Off Z w → (CG.mk π).HasSat w (B w)) → (∀ w ∈ Z, π.IsLocComp w (τ w)) →
    ∀ (u₁ : GL (Fin n) E) (u₂ : GL (Fin 0) E), IsTransl u₁ → ∃ c : ℂ, c ≠ 0 ∧
    ∀ (L : Lv n 0 Z) φ T (e₁ e₂ : Pl E → Ex (Fin (n + 1) × Fin (0 + 1))) (C : Cmb A.blk) (R : ℝ), L.Fix φ → TEv S T e₂ →
      Disjoint T Z → C.Ok (rt u₁ u₂ (A.fx S L T φ e₁ e₂)) R → IsTwTr D.μ π (trM C.Φ A.tw)
        (c * C.val (chi l₁) (chi l₂) * (∏ w ∈ Z, trc (τ w).ρ (KGL w n) fun g => φ w (g, 1)) * val T e₁ e₂ B 0)
def ValNil : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (Z T : Finset (Pl E)) (S : Set (Pl E)) (D : CD E 0) (B₁ B₂ : Pl E → Multiset ℂˣ)
  (e₁ e₂ : Pl E → Ex (Fin (n + 1) × Fin (0 + 1))), IsSection S → SplitIn S Z → (∀ w ∈ T, w ∈ S) → Disjoint T Z →
  (∀ w, Off Z w → D.Sat w (B₂ w)) → val T e₁ e₂ B₁ B₂ = val T e₁ e₂ B₁ 0
end UpperTheory.Zero.ConvolutionTheory.EB


