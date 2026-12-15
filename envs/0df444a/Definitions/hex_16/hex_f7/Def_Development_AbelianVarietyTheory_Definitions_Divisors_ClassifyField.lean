-- Prove2me | Definitions.hex_16.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ClassifyField
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ClassifyField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:38.840645+00:00
-- url     : https://prove2.me/theorems/16f7a8d4-f7ad-540b-8997-8f7714197b9d
-- title:
--   Classify Field
-- statement:
--   Definitions and structural lemmas for Classify Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ClassifyField.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsCyclicClassPolynomial
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.HT
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LKP
structure Raw (K R : Type) [Field K] [Ring R] [Algebra ℚ R] where

  A : AbVar K

  ia : R →ₐ[ℚ] End0 A

  L : LB A.X.left
  hL : L.IsLB
section General
variable {K R : Type} [Field K] [Ring R] [Algebra ℚ R]
def Raw.c (X : Raw K R) : Pic X.A.X.left := cls X.L X.hL
def IsPol (σ : R → R) (X : Raw K R) : Prop :=
  IsAmpleCls X.c ∧ ∀ r : End0 X.A →ₗ[ℚ] End0 X.A, IsRosati X.c r → ∀ x, r (X.ia x) = X.ia (σ x)
def Intertw {A B : AbVar K} (f : A ⟶ B) (a : End0 A) (b : End0 B) : Prop :=
  ∀ (n : ℤ) (g : End A) (h : End B), n • a = toEnd0 A g → n • b = toEnd0 B h →
    (show A ⟶ A from g) ≫ f = f ≫ (show B ⟶ B from h)
def IsRIsog {A B : AbVar K} (a : R →ₐ[ℚ] End0 A) (b : R →ₐ[ℚ] End0 B) (f : A ⟶ B) : Prop :=
  IsIsogeny f ∧ ∀ x, Intertw f (a x) (b x)
def PolIsog (X Y : Raw K R) : Prop :=
  ∃ (f : X.A ⟶ Y.A) (m n : ℕ), IsRIsog X.ia Y.ia f ∧ 0 < m ∧ 0 < n ∧
    m • AbVar.lam X.c (fst X.A.X X.A.X) (snd X.A.X X.A.X) =
      n • AbVar.lam Y.c (fst X.A.X X.A.X ≫ f.hom) (snd X.A.X X.A.X ≫ f.hom)
def Betti (X : Raw K R) {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : R → W → W) (ψ : W → W → ℚ) : Prop :=
  ∃ (Λ : Submodule ℤ W) (s : ℚ), Λ.FG ∧ Submodule.span ℚ (Λ : Set W) = ⊤ ∧ 0 < s ∧
    (∀ v ∈ Λ, ∀ w ∈ Λ, ∃ a : ℤ, s * ψ v w = a) ∧
    ∀ (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 →
      ∃ (β : Λ →ₗ[ℤ] Tl l X.A) (ζ : Tate l (AlgebraicClosure K)ˣ),
        Function.Bijective (β.liftBaseChange ℤ_[l]) ∧ Submodule.span ℤ_[l] {ζ} = ⊤ ∧
        (∀ (x : R) (n : ℤ) (g : End X.A) (v w : Λ), n • X.ia x = toEnd0 X.A g → n • ρ x v = (w : W) →
          tend l X.A g (β v) = β w) ∧
        ∀ E : Tl l X.A →ₗ[ℤ_[l]] Tl l X.A →ₗ[ℤ_[l]] Tate l (AlgebraicClosure K)ˣ, IsWeilForm l X.L E →
          ∀ (v w : Λ) (a : ℤ), s * ψ v w = a → E (β v) (β w) = a • ζ
def Link {K' : Type} [Field K'] (X : Raw K R) (Y : Raw K' R) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], (l : K') ≠ 0 →
    ∃ (e : Tl l X.A ≃ₗ[ℤ_[l]] Tl l Y.A)
      (u : Tate l (AlgebraicClosure K)ˣ ≃ₗ[ℤ_[l]] Tate l (AlgebraicClosure K')ˣ),
      (∀ (x : R) (n : ℤ) (g : End X.A) (h : End Y.A), n • X.ia x = toEnd0 X.A g → n • Y.ia x = toEnd0 Y.A h →
        ∀ t, e (tend l X.A g t) = tend l Y.A h (e t)) ∧
      ∀ (E : Tl l X.A →ₗ[ℤ_[l]] Tl l X.A →ₗ[ℤ_[l]] Tate l (AlgebraicClosure K)ˣ)
        (E' : Tl l Y.A →ₗ[ℤ_[l]] Tl l Y.A →ₗ[ℤ_[l]] Tate l (AlgebraicClosure K')ˣ),
        IsWeilForm l X.L E → IsWeilForm l Y.L E' → ∀ s t, E' (e s) (e t) = u (E s t)
def IsTwist {A : AbVar K} (c d : Pic A.X.left) (h : End0 A) : Prop :=
  ∃ (n m : ℕ) (g : End A), 0 < n ∧ 0 < m ∧ (m : ℤ) • h = toEnd0 A g ∧
    IsAdj (A := A) (B := A) c d (𝟙 A) n g
def IsFrobModel (q : ℕ) (A : AbVar K) (φ : End A) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : Algebra k K) (A₀ : AbVar k) (e : baseChange K A₀ ≅ A),
    Fintype.card k = q ∧ (show A ⟶ A from φ) = e.inv ≫ bcMap K (A := A₀) (B := A₀) (frob A₀) ≫ e.hom
def PInt (p : ℕ) {D : Type} [Ring D] (x : D) : Prop := ∃ N : ℕ, ¬ p ∣ N ∧ IsIntegral ℤ (N • x)
def PUnit (p : ℕ) {D : Type} [Ring D] (x : D) : Prop := ∃ u : Dˣ, (u : D) = x ∧ PInt p x ∧ PInt p ((u⁻¹ : Dˣ) : D)
def FrobLike (p r : ℕ) (A : AbVar K) (π : End0 A) : Prop :=
  ∃ (m : ℕ) (φ : End A) (u : End0 A), 0 < m ∧ IsFrobModel (p ^ (r * m)) A φ ∧ Commute π (toEnd0 A φ) ∧
    PUnit p u ∧ π ^ m = u * toEnd0 A φ
end General
abbrev Fb (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)
abbrev Zb : Type := integralClosure ℤ ℂ
section CM
variable {M : Type} [Field M] [NumberField M]
def intEmb (φ : M →+* ℂ) : 𝓞 M →+* Zb :=
  (φ.comp (algebraMap (𝓞 M) M)).codRestrict (integralClosure ℤ ℂ) fun x =>
    (RingOfIntegers.isIntegral_coe x).map_of_comp_eq (RingHom.id ℤ) φ (RingHom.ext_int _ _)
def IsCMType (Φ : Finset (M →+* ℂ)) : Prop := ∀ φ, φ ∈ Φ ↔ ComplexEmbedding.conjugate φ ∉ Φ
def Matches (p r : ℕ) {k : Type} [Field k] (j : Zb →+* k) (Φ : Finset (M →+* ℂ)) (π : M) : Prop :=
  π ≠ 0 ∧ ∀ (w : HeightOneSpectrum (𝓞 M)) (m : ℤ), (p : 𝓞 M) ∈ w.asIdeal →
    w.valuation M π = WithZero.exp (-m) →
      (Ideal.absNorm w.asIdeal : ℚ) ^ m =
        (p : ℚ) ^ (r * Nat.card {φ : Φ // RingHom.ker (j.comp (intEmb φ.1)) = w.asIdeal})
def HasInt {K : Type} [Field K] (X : Raw K M) (a : OAct (𝓞 M) X.A.X) : Prop :=
  ∀ x : 𝓞 M, ∃ g : End X.A, AbVar.Hom.hom g = a.act x ∧ X.ia x = toEnd0 X.A g
def IsCMLie {K : Type} [Field K] (X : Raw K M) {I : Type} [Fintype I] [DecidableEq I]
    (φ : I → 𝓞 M →+* K) : Prop :=
  2 * X.A.dim = Module.finrank ℚ M ∧ ∃ a : OAct (𝓞 M) X.A.X, HasInt X a ∧ IsLieType a φ
variable [IsCMField M]
def cj (x : M) : M := IsCMField.complexConj M x
def TotPos (h : M) : Prop := cj h = h ∧ ∀ φ : M →+* ℂ, 0 < (φ h).re
def PosXi (Φ : Finset (M →+* ℂ)) (ξ : M) : Prop := cj ξ = -ξ ∧ ∀ φ ∈ Φ, 0 < (φ ξ).im
def sigH {d : ℕ} (H : Fin d → M) (x : Matrix (Fin d) (Fin d) M) : Matrix (Fin d) (Fin d) M :=
  Matrix.of fun i j => (H i)⁻¹ * cj (x j i) * H j
def psiH {d : ℕ} (H : Fin d → M) (ξ : M) (v w : Fin d → M) : ℚ :=
  Algebra.trace ℚ M (ξ * ∑ i, H i * v i * cj (w i))
def psi1 (ξ v w : M) : ℚ := Algebra.trace ℚ M (ξ * (v * cj w))
def XiEquiv (ξ ξ' : M) : Prop := ∃ (c : ℚ) (x : M), 0 < c ∧ x ≠ 0 ∧ ξ' = c * (x * cj x) * ξ
def admitted (p r : ℕ) {K : Type} [Field K] {d : ℕ} (H : Fin d → M) (π : M)
    (X : Raw K (Matrix (Fin d) (Fin d) M)) : Prop :=
  IsPol (sigH H) X ∧ 2 * X.A.dim = d * Module.finrank ℚ M ∧
    FrobLike p r X.A (X.ia (Matrix.scalar (Fin d) π))
end CM
def ClassifyField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (M : Type) [Field M] [NumberField M] [IsCMField M] (d : ℕ) (H : Fin d → M)
    (Φ : Finset (M →+* ℂ)) (j : Zb →+* Fb p) (π : M), 0 < r → 0 < d → (∀ i, TotPos (H i)) → IsCMType Φ →
    Matches p r j Φ π →
    ∃ X : {ξ : M // PosXi Φ ξ} → Raw (Fb p) (Matrix (Fin d) (Fin d) M),
      (∀ ξ, admitted p r H π (X ξ) ∧ Betti (X ξ) Matrix.mulVec (psiH H ξ.1)) ∧
      (∀ Y, admitted p r H π Y → ∃ ξ, PolIsog Y (X ξ)) ∧
      ∀ ξ ξ', PolIsog (X ξ) (X ξ') ↔ XiEquiv ξ.1 ξ'.1
end GlobalTheory.LKP


