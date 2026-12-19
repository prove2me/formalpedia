-- Prove2me | Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:05:16.613196+00:00
-- url     : https://prove2.me/theorems/de493656-b41d-52df-891d-515db2700a15
-- title:
--   Exists Compositum With Prime Degree Galois
-- statement:
--   Definitions and structural lemmas for Exists Compositum With Prime Degree Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SignAgreement/ExistsCompositumWithPrimeDegreeGalois.lean

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_db.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_dual
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
namespace UpperTheory.V.Af.Sol
def RC (F : Type) [Field F] [NumberField F] : Prop := IsTotallyReal F ∨ IsCMField F
section Defs
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
omit [NumberField F] in

def SameSign (μ : G F Ω →* (Qbar l)ˣ) : Prop := ∀ c c' : G F Ω, IsConjEl c → IsConjEl c' → μ c = μ c'
omit [NumberField F] in

def Pol (ι : Qbar l ≃+* ℂ) (r : G F Ω →* GL (Fin n) (Qbar l)) : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀) (_ : Algebra F₀ F) (_ : Algebra F₀ Ω) (_ : IsScalarTower F₀ F Ω)
    (_ : IsAlgClosure F₀ Ω), IsTotallyReal F₀ ∧ ∃ (μ : G F₀ Ω →* (Qbar l)ˣ) (c : G F₀ Ω) (P : GL (Fin n) (Qbar l)),
      IsAlgChar ι μ ∧ SameSign μ ∧ IsConjEl c ∧ IsPairing c r (μ.comp (resG F₀ F Ω)) P
variable (F Ω) in

def Equi (M : Type) [Field M] [NumberField M] [Algebra F M] [Algebra M Ω] [IsScalarTower F M Ω] : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n → ∀ r : G F Ω →* GL (Fin n) (Qbar l), Continuous r →
    IsIrr (r.comp (resG F M Ω)) → Pol ι r → (IsAut ι r ↔ IsAut ι (r.comp (resG F M Ω)))
end Defs
def CycConj : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (c : G F Ω), IsConjEl c → cycBar F Ω l c = -1
def ToPolR : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ)
    (r : G F Ω →* GL (Fin n) (Qbar l)), Pol ι r → ∃ (θ : G F Ω →* (Qbar l)ˣ) (χ : HChar F), DualTw r θ ∧
      IsCharOf ι χ (θ * cycBar F Ω l ^ ((n : ℤ) - 1)) ∧ SameSign (θ * cycBar F Ω l ^ ((n : ℤ) - 1))
def ToPolC : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [IsCMField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ)
    (r : G F Ω →* GL (Fin n) (Qbar l)), Pol ι r → ∃ (μ : G (maximalRealSubfield F) Ω →* (Qbar l)ˣ) (χ : HChar (maximalRealSubfield F))
      (c : G (maximalRealSubfield F) Ω) (P : GL (Fin n) (Qbar l)), IsLAdicCharOf ι χ μ ∧ SameSign μ ∧ IsConjEl c ∧
        IsPairing c r (cycBar F Ω l ^ (1 - (n : ℤ)) * μ.comp (resG (maximalRealSubfield F) F Ω)) P
def Parallel : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (χ : HChar F) (a : (F →+* ℂ) → ℤ), IsAlgPos χ a → ∀ φ φ', a φ = a φ'
def SignOf : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (χ : HChar F) (μ : G F Ω →* (Qbar l)ˣ), IsCharOf ι χ μ → SameSign μ →
      ∀ v v' : InfinitePlace F, χ.locInf v (-1) = χ.locInf v' (-1)
def CharFrob : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (χ : HChar F) (μ : G F Ω →* (Qbar l)ˣ), IsCharOf ι χ μ → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      χ.UnrAt v ∧ CharEig ι μ v (χ.val v : ℂˣ)
def EigBasic : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)),
    (∀ (δ δ' : G F Ω →* (Qbar l)ˣ) (z z' : ℂˣ), CharEig ι δ v z → CharEig ι δ' v z' → CharEig ι (δ * δ'⁻¹) v ((z * z'⁻¹ : ℂˣ) : ℂ)) ∧
    (∀ (δ : G F Ω →* (Qbar l)ˣ) (z z' : ℂˣ), CharEig ι δ v z → CharEig ι δ v z' → z = z') ∧
    ∀ (n : ℕ) (r : G F Ω →* GL (Fin n) (Qbar l)) (B B' : Multiset ℂˣ),
      FrobEig ι r v (algSat n (normV v) B) → FrobEig ι r v (algSat n (normV v) B') → B = B'
def NormChar : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (η : HChar K), (η = 1 ∨ IsNormChar M η) → ∃ δ : G K Ω →* (Qbar l)ˣ, δ.comp (resG K M Ω) = 1 ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, CharEig ι δ v (η.val v : ℂˣ)
def FinChar : Prop :=
  (∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (δ : G F Ω →* (Qbar l)ˣ), IsOpen (δ.ker : Set (G F Ω)) → IsAlgChar ι δ) ∧
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime]
    (δ : G K Ω →* (Qbar l)ˣ), δ.comp (resG K M Ω) = 1 → IsOpen (δ.ker : Set (G K Ω))
def ConjAgree : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime], RC M →
    ∀ δ : G K Ω →* (Qbar l)ˣ, δ.comp (resG K M Ω) = 1 → SameSign δ
def ExtChar : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsCMField K] [IsCMField M] [IsGalois K M]
    (l : ℕ) [Fact l.Prime] (δ : G K Ω →* (Qbar l)ˣ), δ.comp (resG K M Ω) = 1 →
      ∃ δ' : G (maximalRealSubfield K) Ω →* (Qbar l)ˣ, δ'.comp (resG (maximalRealSubfield K) K Ω) = δ ∧
        (∀ c, IsConjEl c → δ' c = 1) ∧ IsOpen (δ'.ker : Set (G (maximalRealSubfield K) Ω))
def PolSatR : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ), 1 ≤ n → ∀ (π : TR.CuspSub F n) (ψ : HChar F),
    (∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ψ.UnrAt v ∧ ∃ B, π.HasSat v B ∧ B.map (·⁻¹) = B.map (· * (ψ.val v)⁻¹)) →
      π.IsSelfDualBy ψ
def FrobDualC : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [IsCMField F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ)
    (r : G F Ω →* GL (Fin n) (Qbar l)) (θ : G F Ω →* (Qbar l)ˣ) (c : G (maximalRealSubfield F) Ω) (P : GL (Fin n) (Qbar l)),
    IsConjEl c → IsPairing c r (cycBar F Ω l ^ (1 - (n : ℤ)) * θ) P →
    ∀ w : HeightOneSpectrum (𝓞 F), ((l : ℕ) : 𝓞 F) ∉ w.asIdeal → ∀ (B B' : Multiset ℂˣ) (z : ℂˣ),
      FrobEig ι r w (algSat n (normV w) B) → FrobEig ι r (cPl w) (algSat n (normV (cPl w)) B') → CharEig ι θ w z →
      B'.map (·⁻¹) = B.map (· * z⁻¹)
def ConjUnder : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsCMField K] [IsCMField M]
    (w : HeightOneSpectrum (𝓞 M)), (cPl w).under (𝓞 K) = cPl (w.under (𝓞 K)) ∧ normV (cPl w) = normV w ∧ cPl (cPl w) = w
def DualBcR : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsTotallyReal K] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)) (π : TR.CuspSub K n) (sat' : HeightOneSpectrum (𝓞 M) → Multiset ℂˣ → Prop),
    (∀ w B B', sat' w B → sat' w B' → B = B') → WeakBC π.HasSat sat' → AttachedSys ι (r.comp (resG K M Ω)) sat' →
    ∀ (θ : G K Ω →* (Qbar l)ˣ) (χ : HChar K), DualTw r θ → IsCharOf ι χ (θ * cycBar K Ω l ^ ((n : ℤ) - 1)) →
      WeakBC (π.dual.twist χ).HasSat sat'
def DualBcC : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsCMField K] [IsCMField M] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)) (π : CuspSub K n) (sat' : HeightOneSpectrum (𝓞 M) → Multiset ℂˣ → Prop),
    (∀ w B B', sat' w B → sat' w B' → B = B') → WeakBC (CG.mk π).HasSat sat' → AttachedSys ι (r.comp (resG K M Ω)) sat' →
    ∀ (μ : G (maximalRealSubfield K) Ω →* (Qbar l)ˣ) (χ : HChar (maximalRealSubfield K)) (c : G (maximalRealSubfield K) Ω)
      (P : GL (Fin n) (Qbar l)), IsLAdicCharOf ι χ μ → IsConjEl c →
      IsPairing c r (cycBar K Ω l ^ (1 - (n : ℤ)) * μ.comp (resG (maximalRealSubfield K) K Ω)) P →
      WeakBC (CG.mk ((GlobalTheory.ThetaPull.thetaSub π).twist (compNorm K χ))).HasSat sat'
def ExDownR : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M] [IsTotallyReal K],
    (Module.finrank K M).Prime → RC M → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n →
    ∀ (r : G K Ω →* GL (Fin n) (Qbar l)) (π : TR.CuspSub K n) sat' inf', Pol ι r → π.IsRegAlg → IsCusp (F := M) n sat' inf' →
      WeakBC π.HasSat sat' → AttachedSys ι (r.comp (resG K M Ω)) sat' →
      ∃ r₁ : G K Ω →* GL (Fin n) (Qbar l), Continuous r₁ ∧ AttR ι r₁ π
def ExDownC : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M] [IsCMField K] [IsCMField M],
    (Module.finrank K M).Prime → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n →
    ∀ (r : G K Ω →* GL (Fin n) (Qbar l)) (π : CuspSub K n) sat' inf', Pol ι r → (CG.mk π).IsRegAlg → IsCusp (F := M) n sat' inf' →
      WeakBC (CG.mk π).HasSat sat' → AttachedSys ι (r.comp (resG K M Ω)) sat' →
      ∃ r₁ : G K Ω →* GL (Fin n) (Qbar l), Continuous r₁ ∧ AttC ι r₁ π
def FrobConj : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)) (w w' : HeightOneSpectrum (𝓞 M)), w'.under (𝓞 K) = w.under (𝓞 K) →
      normV w' = normV w ∧ ∀ B, FrobEig ι (r.comp (resG K M Ω)) w B → FrobEig ι (r.comp (resG K M Ω)) w' B
def InvSat : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)) (sat' : HeightOneSpectrum (𝓞 M) → Multiset ℂˣ → Prop),
    AttachedSys ι (r.comp (resG K M Ω)) sat' → ∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite,
      ∀ w' : HeightOneSpectrum (𝓞 M), w'.under (𝓞 K) = w.under (𝓞 K) → ∃ B, sat' w B ∧ sat' w' B
def AttBc : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)) (sat : HeightOneSpectrum (𝓞 K) → Multiset ℂˣ → Prop)
    (sat' : HeightOneSpectrum (𝓞 M) → Multiset ℂˣ → Prop), (∀ v B B', sat v B → sat v B' → B = B') → WeakBC sat sat' →
    AttachedSys ι r sat → IsSSRep (r.comp (resG K M Ω)) → AttachedSys ι (r.comp (resG K M Ω)) sat'
def SsRes : Prop :=
  ∀ (Γ Γ' k : Type) [Group Γ] [Group Γ'] [Field k] (n : ℕ) (r : Γ →* GL (Fin n) k) (φ : Γ' →* Γ), φ.range.Normal →
    IsSSRep r → IsSSRep (r.comp φ)
def SchurExt : Prop :=
  ∀ (Γ Γ' k : Type) [Group Γ] [Group Γ'] [Field k] [IsAlgClosed k] (n : ℕ) (r r₁ : Γ →* GL (Fin n) k) (φ : Γ' →* Γ), φ.range.Normal →
    IsIrr (r.comp φ) → RepIso (r₁.comp φ) (r.comp φ) → ∃ δ : Γ →* kˣ, δ.comp φ = 1 ∧ RepIso (tw r₁ δ) r
def IrrPrime : Prop :=
  ∀ (Γ Γ' k : Type) [Group Γ] [Group Γ'] [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) (r : Γ →* GL (Fin n) k) (φ : Γ' →* Γ),
    φ.range.Normal → φ.range.index.Prime → n < φ.range.index → IsIrr r → IsIrr (r.comp φ)
def GalRange : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M],
    (resG K M Ω).range.Normal ∧ (resG K M Ω).range.index = Module.finrank K M
def CycQ : Prop :=
  ∀ N : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsGalois ℚ L ∧ IsTotallyReal L ∧ (Module.finrank ℚ L).Prime ∧
    N < Module.finrank ℚ L
def ExistsCompositumWithPrimeDegreeGalois : Prop :=
  ∀ (M Ω : Type) [Field M] [NumberField M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (Module.finrank ℚ L).Prime → Module.finrank ℚ M < Module.finrank ℚ L →
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (_ : Algebra M' Ω) (_ : IsScalarTower M M' Ω) (f : L →+* M'),
      IsGalois M M' ∧ Module.finrank M M' = Module.finrank ℚ L ∧ Algebra.adjoin M (Set.range f) = ⊤
def RCSup : Prop :=
  ∀ (L M M' : Type) [Field L] [NumberField L] [Field M] [NumberField M] [Field M'] [NumberField M'] [Algebra M M'] (f : L →+* M'),
    IsTotallyReal L → Algebra.adjoin M (Set.range f) = ⊤ → RC M → RC M'
def Tower : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M], IsSolvable (M ≃ₐ[F] M) →
    RC F → RC M → Module.finrank F M ≠ 1 → ¬ (Module.finrank F M).Prime →
    ∃ K : IntermediateField F M, K ≠ ⊥ ∧ K ≠ ⊤ ∧ IsGalois F K ∧ RC K
def Step : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M],
    (Module.finrank K M).Prime → RC K → RC M → Equi K Ω M
def DegOne : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω],
    Module.finrank K M = 1 → RC K → RC M → Equi K Ω M
def PolRes : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (n : ℕ) (r : G K Ω →* GL (Fin n) (Qbar l)), Pol ι r → Pol ι (r.comp (resG K M Ω))
def Soluble : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsAlgClosure M Ω] [IsGalois K M],
    IsSolvable (M ≃ₐ[K] M) → RC K → RC M → Equi K Ω M
end UpperTheory.V.Af.Sol


