-- Prove2me | Definitions.hex_7e.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:28:55.921657+00:00
-- url     : https://prove2.me/theorems/7e6c3a92-7fe6-521b-956a-bd2326be17c5
-- title:
--   Sph Conj
-- statement:
--   Definitions and structural lemmas for Sph Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/SphConj.lean

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C GlobalTheory.CuspRep Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Published UpperTheory.CBC
namespace UpperTheory.ConvolutionTheory.Sph
def CBCsph : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    (Module.finrank K M).Prime → IsTotallyComplex K → ∀ n : ℕ, 1 ≤ n → ∀ (π : Cusp K n) (P : Cusp M n), WeakBC π.sat P.sat →
    ∀ v : HeightOneSpectrum (𝓞 K), (∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) = v → Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) →
      (∀ B, π.sat v B → ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) = v → ∀ f : ℕ, normV w = normV v ^ f →
        P.sat w (B.map (· ^ f))) ∧
      ((∃ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) = v ∧ ∃ B', P.sat w B') → ∃ B, π.sat v B)
def PowSat : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K) (s : ℂ), T.IsPow χ s → ∀ v : Pl K,
    χ.UnrAt v ∧ ((χ.val v : ℂˣ) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
def SmoEq : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ), 1 ≤ n → ∀ P P' : CuspSub K n,
    (∀ᶠ w in cofinite, ∃ B, (Cusp.cx P).sat w B ∧ (Cusp.cx P').sat w B) → P = P'
def NormUnr : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (η : HChar F),
    IsNormChar E η → ∀ v : Pl F, GM.Unr E v → η.UnrAt v
def SphConj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (θ : Twist μ), IsGalTwist σ θ → ∀ V : Submodule ℂ (LL μ),
      V.map (θ.U : LL μ →ₗ[ℂ] LL μ) = V → ∀ w w' : Pl E, w.under (𝓞 F) = w'.under (𝓞 F) →
      V ⊓ fixL μ w (GLnLocal.integralGL (w.adicCompletion E) n) ≠ ⊥ →
      V ⊓ fixL μ w' (GLnLocal.integralGL (w'.adicCompletion E) n) ≠ ⊥
def Norm : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μE : Measure (normOneGL E n)) [μE.IsHaarMeasure] (μF : Measure (normOneGL F n)) [μF.IsHaarMeasure]
      (π : CuspSub F n) (P : CuspSub E n), WeakBC (Cusp.cx π).sat (Cusp.cx P).sat →
      ∃ (s : ℂ) (χ : HChar F) (χ' : HChar E) (V : Submodule ℂ (LL μF)) (V' : Submodule ℂ (LL μE)) (θ : Twist μE),
        T.IsPow χ s ∧ T.IsPow χ' s ∧ Dp.Carries μF (π.twist χ) V ∧ Dp.Carries μE (P.twist χ') V' ∧ IsGalTwist σ θ ∧
        V'.map (θ.U : LL μE →ₗ[ℂ] LL μE) = V' ∧ WeakBC (Cusp.cx (π.twist χ)).sat (Cusp.cx (P.twist χ')).sat ∧
        (∀ Λ t, T.AtAE μF V Λ t → T.OffAll F n (bcInf (K := E) Λ) (bcSat t)) ∧ ∀ Λ t, T.AtAE μE V' Λ t → T.OffAll F n Λ t
def Up : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (π : CuspSub F n) (P : CuspSub E n), WeakBC (Cusp.cx π).sat (Cusp.cx P).sat → ∀ v : Pl F, GM.Unr E v →
      ∀ B, (Cusp.cx π).sat v B → ∀ w : Pl E, w.under (𝓞 F) = v → ∀ f : ℕ, normV w = normV v ^ f →
        (Cusp.cx P).sat w (B.map (· ^ f))
def Down : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (π : CuspSub F n) (P : CuspSub E n), WeakBC (Cusp.cx π).sat (Cusp.cx P).sat → ∀ v : Pl F, GM.Unr E v →
      (∃ w : Pl E, w.under (𝓞 F) = v ∧ ∃ B', (Cusp.cx P).sat w B') → ∃ B, (Cusp.cx π).sat v B
end UpperTheory.ConvolutionTheory.Sph


