-- Prove2me | Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:42:25.348926+00:00
-- url     : https://prove2.me/theorems/3fd3fd64-7895-5f80-bc41-daf7f42f2946
-- title:
--   Char Conj
-- statement:
--   Definitions and structural lemmas for Char Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CharConj.lean

import Mathlib
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
import Definitions.hex_98.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_InvPol
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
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
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Polynomial GlobalTheory.DefU GlobalTheory.UnitaryBC Formalism.BasicNotions
open UpperTheory.Gal.Schur (sch)
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap
def lamOf {E : Type} [Field E] {n : ℕ} (W : InfinitePlace E → DomWeight n) (m : InfinitePlace E → ℕ) (τ : E →+* ℂ) (i : Fin n) : ℕ :=
  if τ = (InfinitePlace.mk τ).embedding then m (InfinitePlace.mk τ) else ((W (InfinitePlace.mk τ)).w i + m (InfinitePlace.mk τ)).toNat
def TrRho : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (W : Wt E n) (g : InfinitePlace E → GL (Fin n) ℂ),
  LinearMap.trace ℂ _ (Formalism.L2.DIV.rhoK (K := ℂ) (ι := InfinitePlace E) W g) = ∏ v, LinearMap.trace ℂ _ (GlobalTheory.Branching.sqRep ℂ n (W v) (g v))
def TrSch : Prop := ∀ (n : ℕ) (lam : DomWeight n) (m : ℕ), (∀ i, 0 ≤ lam.w i + m) → ∀ (g : GL (Fin n) ℂ) (t : Fin n → ℂ),
  Function.Injective t → g.val.charpoly = ∏ i, (X - C (t i)) →
  LinearMap.trace ℂ _ (GlobalTheory.Branching.sqRep ℂ n lam g) * (∏ i, t i) ^ m = sch (fun i => (lam.w i + m).toNat) t
def SchHom : Prop := ∀ (n : ℕ) (t : Fin n → ℂ), Function.Injective t →
  (∀ (lam : Fin n → ℕ) (c : ℂ), c ≠ 0 → sch lam (fun i => c * t i) = c ^ (∑ i, lam i) * sch lam t) ∧
    ∀ m : ℕ, sch (fun _ => m) t = (∏ i, t i) ^ m
def CharConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (y P : GL (Fin n) E) (s : ℚˣ),
  (y.val.map (IsCMField.complexConj E))ᵀ * P.val * y.val = ((s : ℚ) : E) • P.val → ∀ (φ : E →+* ℂ) (t : Fin n → ℂ),
  y.val.charpoly.map φ = ∏ i, (X - C (t i)) →
  (∀ i, t i ≠ 0) ∧ y.val.charpoly.map (ComplexEmbedding.conjugate φ) = ∏ i, (X - C (((s : ℚ) : ℂ) / t i))
def WtCore : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (W : Wt E n) (m : InfinitePlace E → ℕ),
  (∀ v i, 0 ≤ (W v).w i + m v) → ∀ (y P y' : GL (Fin n) E) (s : ℚˣ),
  (y.val.map (IsCMField.complexConj E))ᵀ * P.val * y.val = ((s : ℚ) : E) • P.val → y.val.charpoly.Separable → y'.val = (y⁻¹).valᵀ →
  LinearMap.trace ℂ _ (xi W (∑ v, ((∑ i, (W v).w i) + n * m v)) (y', s⁻¹)) = LocalSmoothExtension.schW (lamOf W m) (LocalSmoothExtension.invPol y.val.charpoly)
def AutEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (τ τ₀ : E →+* ℂ), ∃ σ : ℂ ≃+* ℂ, ∀ y, σ (τ y) = τ₀ y
def WtAt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 0 < n → ∀ π : AutSub E n, (∃ W : Wt E n, π.finPart W ≠ ⊥) ∧
  ∀ W : Wt E n, π.finPart W ≠ ⊥ → ∀ τ lam, HasWeightAt π.V τ lam → lam = W.at τ
def EpsIff : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (d : ℕ) (x ω : E), 0 < d → x ^ 2 = -(d : E) →
  ω ∈ IntermediateField.adjoin ℚ {x} → x ∈ IntermediateField.adjoin ℚ {ω} → ∀ τ φ : E →+* ℂ,
  (φ ω = (starRingEnd ℂ) (τ ω) ↔ φ x = -τ x)
def ExpSum : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n d : ℕ) (x : E), 0 < d → x ^ 2 = -(d : E) →
  ∀ (W : Wt E n) (m : InfinitePlace E → ℕ), (∀ v i, 0 ≤ (W v).w i + m v) → ∀ τ : E →+* ℂ,
  ((∑ φ ∈ (Finset.univ.erase τ).erase (ComplexEmbedding.conjugate τ), (if φ x = -τ x then 1 else 0) * ∑ j, lamOf W m φ j : ℕ) : ℤ) +
      (n * m (InfinitePlace.mk τ) + if τ = (InfinitePlace.mk τ).embedding then ∑ i, (W (InfinitePlace.mk τ)).w i else 0) =
    mOf x W (∑ v, ((∑ i, (W v).w i) + n * m v)) τ
def ExpCore : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n d : ℕ) (x : E), 0 < d → x ^ 2 = -(d : E) →
  ∀ (W : Wt E n) (m : InfinitePlace E → ℕ), (∀ v i, 0 ≤ (W v).w i + m v) → (∀ τ, Antitone (lamOf W m τ)) ∧
  ∀ (τ τ₀ : E →+* ℂ) (σ : ℂ ≃+* ℂ), (∀ y, σ (τ y) = τ₀ y) → ∀ ε : (E →+* ℂ) → ℕ,
    (∀ φ : E →+* ℂ, ε ((σ : ℂ →+* ℂ).comp φ) = if φ x = -τ x then 1 else 0) → ∀ k : Fin n, ∃ (h : Fin n → ℕ) (i : Fin n),
      LocalSmoothExtension.IsHExp τ₀ ε (LocalSmoothExtension.conjWt σ (lamOf W m)) h ∧
        (h i : ℤ) = (((k : ℕ) : ℤ) - (W.at τ).w k) + mOf x W (∑ v, ((∑ i, (W v).w i) + n * m v)) τ
end UpperTheory.Gal.CertificateRingHomMap
end


