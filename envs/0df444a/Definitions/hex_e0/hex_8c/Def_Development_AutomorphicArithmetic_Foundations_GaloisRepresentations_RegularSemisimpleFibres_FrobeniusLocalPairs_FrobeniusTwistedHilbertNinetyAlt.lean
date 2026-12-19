-- Prove2me | Definitions.hex_e0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobeniusTwistedHilbertNinetyAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobeniusTwistedHilbertNinetyAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:47:10.901107+00:00
-- url     : https://prove2.me/theorems/e08cceea-4355-5b4f-9ed6-f6c2cf99ea52
-- title:
--   Frobenius Twisted Hilbert Ninety Alt
-- statement:
--   Definitions and structural lemmas for Frobenius Twisted Hilbert Ninety Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/FrobeniusTwistedHilbertNinetyAlt.lean

import Definitions.hex_56.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobFactsAlt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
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
open ValuativeRel Matrix Polynomial GlobalTheory.DZA GlobalTheory.LBC
open scoped Classical
namespace UpperTheory.Gal.InertialTypesAlt.L
def itN {A : Type} [CommRing A] (τ : A ≃+* A) (d : ℕ) (x : A) : A := ∏ i ∈ Finset.range d, τ^[i] x
def IntEl {k : Type} [Field k] [ValuativeRel k] {n : ℕ} (γ : GL (Fin n) k) : Prop :=
  (∀ i, valuation k ((γ : Matrix (Fin n) (Fin n) k).charpoly.coeff i) ≤ 1) ∧ valuation k (γ : Matrix (Fin n) (Fin n) k).det = 1
def FrobeniusTwistedHilbertNinety : Prop :=
  ∀ (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁] (sb : F₁ ≃ₐ[F₀] F₁),
    (∀ z : F₁, sb z = z ^ Fintype.card F₀) → ∀ (A : Type) [CommRing A] [Algebra F₁ A] [Finite A] (τ : A ≃+* A), (∀ z, τ (algebraMap F₁ A z) = algebraMap F₁ A (sb z)) →
      (∀ x, τ^[Module.finrank F₀ F₁] x = x) → ∀ c : A, itN τ (Module.finrank F₀ F₁) c = 1 → ∃ y : Aˣ, c * τ y = y
def NormFin : Prop :=
  ∀ (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁] (sb : F₁ ≃ₐ[F₀] F₁),
    (∀ z : F₁, sb z = z ^ Fintype.card F₀) → ∀ (A : Type) [CommRing A] [Algebra F₁ A] [Finite A] (τ : A ≃+* A), (∀ z, τ (algebraMap F₁ A z) = algebraMap F₁ A (sb z)) →
      (∀ x, τ^[Module.finrank F₀ F₁] x = x) → ∀ x : A, IsUnit x → τ x = x → ∃ y : A, itN τ (Module.finrank F₀ F₁) y = x
def NormAdic : Prop :=
  ∀ (A : Type) [CommRing A] (I : Ideal A) [IsAdicComplete I A] (τ : A ≃+* A) (d : ℕ), (∀ x, τ^[d] x = x) → (∀ x ∈ I, τ x ∈ I) →
    ∀ a : A, ∑ i ∈ Finset.range d, τ^[i] a = 1 → ∀ x y : A, IsUnit x → τ x = x → itN τ d y - x ∈ I → ∃ y', itN τ d y' = x
def NormPoly : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra k K] [ValuativeExtension k K] [FiniteDimensional k K] [IsGalois k K]
    (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁]
    (rk : 𝒪[k] →+* F₀) (rK : 𝒪[K] →+* F₁) (s : K ≃ₐ[k] K) (sb : F₁ ≃ₐ[F₀] F₁), IsRes rk rK s sb →
    ∀ χ : k[X], χ.Monic → (∀ i, valuation k (χ.coeff i) ≤ 1) → valuation k (χ.coeff 0) = 1 →
      ∃ p : K[X], (∀ i, valuation K (p.coeff i) ≤ 1) ∧
        χ.map (algebraMap k K) ∣ ∏ i ∈ Finset.range (Module.finrank k K), p.map ((s ^ i : K ≃ₐ[k] K) : K →+* K) - X
def GoodDelta : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra k K] [ValuativeExtension k K] [FiniteDimensional k K] [IsGalois k K]
    (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁]
    (rk : 𝒪[k] →+* F₀) (rK : 𝒪[K] →+* F₁) (s : K ≃ₐ[k] K) (sb : F₁ ≃ₐ[F₀] F₁), IsRes rk rK s sb →
    ∀ (n : ℕ) (γ : GL (Fin n) k), IntEl γ → ∃ δ : GL (Fin n) K, GlobalTheory.LBC.norm k s δ = incl K n γ ∧
      (∀ x : GL (Fin n) K, Commute x (incl K n γ) → Commute x δ) ∧
      ∀ g : GL (Fin n) K, g⁻¹ * incl K n γ * g ∈ KO K n → g⁻¹ * δ * g ∈ KO K n
def LatDesc : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra k K] [ValuativeExtension k K] [FiniteDimensional k K] [IsGalois k K]
    (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁]
    (rk : 𝒪[k] →+* F₀) (rK : 𝒪[K] →+* F₁) (s : K ≃ₐ[k] K) (sb : F₁ ≃ₐ[F₀] F₁), IsRes rk rK s sb →
    ∀ (n : ℕ) (g : GL (Fin n) K), g⁻¹ * galAct s n g ∈ KO K n → ∃ h : GL (Fin n) k, ∃ κ ∈ KO K n, g = incl K n h * κ
def LiftVal : Prop :=
  ∀ (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁] (sb : F₁ ≃ₐ[F₀] F₁),
    (∀ z : F₁, sb z = z ^ Fintype.card F₀) → ∀ (n : ℕ) (fb : GL (Fin n) F₀ → ℂ), (∀ a b, fb (b⁻¹ * a * b) = fb a) →
      (∀ δ γ, IsFinNorm sb δ γ → normLift sb fb δ = fb γ) ∧
      ∀ δ x : GL (Fin n) F₁, normLift sb fb (x⁻¹ * δ * galAct sb n x) = normLift sb fb δ
def RedNorm : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra k K] [ValuativeExtension k K] [FiniteDimensional k K] [IsGalois k K]
    (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁]
    (rk : 𝒪[k] →+* F₀) (rK : 𝒪[K] →+* F₁) (s : K ≃ₐ[k] K) (sb : F₁ ≃ₐ[F₀] F₁), IsRes rk rK s sb →
    ∀ n : ℕ, (∀ h : GL (Fin n) k, incl K n h ∈ KO K n ↔ h ∈ KO k n) ∧ (∀ β ∈ KO K n, GlobalTheory.LBC.norm k s β ∈ KO K n) ∧
      (∀ β g : GL (Fin n) K, GlobalTheory.LBC.norm k s (g⁻¹ * β * galAct s n g) = g⁻¹ * GlobalTheory.LBC.norm k s β * g) ∧
      (∀ (γ : GL (Fin n) k) (g : GL (Fin n) K), g⁻¹ * incl K n γ * g ∈ KO K n → IntEl γ) ∧
      ∀ fb : GL (Fin n) F₀ → ℂ, (∀ a b, fb (b⁻¹ * a * b) = fb a) →
        (∀ β ∈ KO K n, ∀ γ : GL (Fin n) k, GlobalTheory.LBC.norm k s β = incl K n γ → infl rK (normLift sb fb) β = infl rk fb γ) ∧
        ∀ κ ∈ KO K n, ∀ y, infl rK (normLift sb fb) (κ⁻¹ * y * galAct s n κ) = infl rK (normLift sb fb) y
def OrbTransfer : Prop :=
  ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (j : H →* G), Topology.IsClosedEmbedding j → ∀ (θ : G →* G) (K : Subgroup G) (K₀ : Subgroup H),
    (∀ h, j h ∈ K ↔ h ∈ K₀) → ∀ (δ : G) (γ : H), GlobalTheory.BCT.twCent θ δ = (GlobalTheory.BCT.twCent (MonoidHom.id H) γ).map j →
    ∀ (φ : G → ℂ) (f : H → ℂ), (∀ κ ∈ K, ∀ y, φ (κ⁻¹ * y * θ κ) = φ y) →
      (∀ x, φ (x⁻¹ * δ * θ x) ≠ 0 → ∃ h, ∃ κ ∈ K, x = j h * κ) → (∀ h, φ ((j h)⁻¹ * δ * θ (j h)) = f (h⁻¹ * γ * h)) →
      (∀ h, θ (j h) = j h) → GlobalTheory.BCT.twOrb θ K δ φ = GlobalTheory.BCT.twOrb (MonoidHom.id H) K₀ γ f
def Derive : Prop :=
  ∀ (k K : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra k K], Continuous (algebraMap k K) →
    ∀ (F₀ F₁ : Type) [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁]
      (rk : 𝒪[k] →+* F₀) (rK : 𝒪[K] →+* F₁) (s : K ≃ₐ[k] K) (sb : F₁ ≃ₐ[F₀] F₁), IsRes rk rK s sb →
      ValuativeExtension k K ∧ FiniteDimensional k K ∧ IsGalois k K
end UpperTheory.Gal.InertialTypesAlt.L


