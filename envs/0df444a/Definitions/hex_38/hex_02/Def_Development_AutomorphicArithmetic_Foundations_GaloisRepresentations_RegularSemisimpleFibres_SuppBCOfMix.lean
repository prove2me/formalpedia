-- Prove2me | Definitions.hex_38.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_SuppBCOfMix
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_SuppBCOfMix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T03:25:42.040105+00:00
-- url     : https://prove2.me/theorems/3802f2c1-af94-5e39-811a-41257cff6320
-- title:
--   Supp BCOf Mix
-- statement:
--   Definitions and structural lemmas for Supp BCOf Mix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/SuppBCOfMix.lean

import Definitions.hex_98.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_BaseCase
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_6d.hex_54.Thm_Formalism_ELL_QuadraticDifferenceHypotheses_expand
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_29.hex_e7.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_levelZero
import Theorems.hex_8c.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_expand
import Theorems.hex_16.hex_5a.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_expand
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_01.hex_1f.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_expand
import Theorems.hex_54.hex_c9.Thm_Formalism_FourierDecayAlt_P_PBA_expand
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_a5.Thm_Formalism_HermitianLattices_Ext_L3_HU_Cell_expand
import Theorems.hex_9b.hex_7e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_MinorDeterminantBasis_expand
import Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Col_FrameAt_expand
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a2.hex_e4.Thm_Formalism_L2_G_Triv_expand
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_f6.hex_79.Thm_Formalism_MainNotions_TestSideCounting_expand
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_ConjNorm_Line_expand
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_69.hex_28.Thm_GlobalTheory_LocGL_InertEquiv_levelZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_e1.hex_f3.Thm_GlobalTheory_ThetaLine_expand
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_27.hex_09.Thm_PI_ComplexConjugateDerivative_expand
import Theorems.hex_17.hex_05.Thm_PI_SlopeSteps_expand
import Theorems.hex_33.hex_27.Thm_PI_UnitaryGroupMassFormula_UsCompose_expand
import Theorems.hex_10.hex_37.Thm_PI_Witt_expand
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_e6.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_expand
import Theorems.hex_16.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_expand
import Theorems.hex_e9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_expand
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.InertialTypesAlt
def expand (D : List (ℕ × ℕ)) : List (ℕ × ℕ) := D.flatMap fun p => List.replicate p.1 (1, p.2)
def Pairs {G : Type} (Y T : G → ℂ) : Prop := ∑ᶠ g, star (Y g) * T g ≠ 0
def Lbl.Apart (a : Lbl) : Prop :=
  (∀ p ∈ a.D, p.2 < a.q - 1) ∧ (a.D.map Prod.snd).Nodup ∧ (∀ p ∈ a.L, 2 ≤ p.1) ∧
    a.L.Pairwise fun p r => p.1 = r.1 → ∀ i : ℕ, ¬ r.2 ≡ p.2 * a.q ^ i [MOD a.q ^ p.1 - 1]
def MixType : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (n : ℕ), 0 < n →
    ∀ (π : CuspSub E n) (Y : Pt E Ω n), Lifts (Pt.base Ω π) Y →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 Y.K)), IsPlaceOver A v →
      IsPlaceOver A w → ∀ (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    (∀ t ∈ Ine (F := E) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ τ τ', π.IsLocComp v τ → Y.π.IsLocComp w τ' → Mixed (IrrGL.of τ.ρ τ.smooth τ.irred) →
    ∀ f : ℕ, normV w = g ^ f → (∀ s, HasSupport τ.ρ s → ∀ y ∈ s, y.1 ∣ f) →
      ∃ (c : ℕ) (d : Fin c → ℕ) (hd : ∑ b, d b = n) (θ : Fin c → 𝓀[w.adicCompletion Y.K]ˣ →* ℂˣ), (∀ b, 0 < d b) ∧
        Function.Injective θ ∧ UpperTheory.Gal.TypesAndIwahori.HasTypeVec τ'.ρ (stdBlocks d hd) θ
def MixUnlinked : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (n : ℕ), 0 < n →
    ∀ (π : CuspSub E n) (Y : Pt E Ω n), Lifts (Pt.base Ω π) Y →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 Y.K)), IsPlaceOver A v →
      IsPlaceOver A w → ∀ (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    (∀ t ∈ Ine (F := E) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes Y.K t) →
    ∀ τ τ', π.IsLocComp v τ → Y.π.IsLocComp w τ' → Mixed (IrrGL.of τ.ρ τ.smooth τ.irred) →
    ∀ f : ℕ, normV w = g ^ f → (∀ s, HasSupport τ.ρ s → ∀ y ∈ s, y.1 ∣ f) →
      ∀ s, HasSupport τ'.ρ s → GlobalTheory.RoadU.Unlinked s
def JAppend : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (L L' : List (ℕ × ℕ)) (n : ℕ), n = deg L + deg L' →
    J θ (L ++ L') n = hc (deg L) (deg L') (J θ L (deg L)) (J θ L' (deg L')) n
def SepOf : Prop := ∀ (a : Lbl) (Q : ℕ), a.Ok → a.Apart → a.Splits Q → a.Sep Q
def Group1 : Prop :=
  ∀ L₀ : List (ℕ × ℕ), (∀ p ∈ L₀, 0 < p.1) → ∃ D : List (ℕ × ℕ), (∀ p ∈ D, 0 < p.1 ∧ (1, p.2) ∈ L₀) ∧ (D.map Prod.snd).Nodup ∧
    (expand D ++ L₀.filter fun p => 2 ≤ p.1).Perm L₀
def HcPair : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (a b n : ℕ), n = a + b → ∀ (α A : GL (Fin a) F → ℂ) (β B : GL (Fin b) F → ℂ),
    GlobalTheory.BI.IsChar ℂ ℂ α → GlobalTheory.BI.IsChar ℂ ℂ A → GlobalTheory.BI.IsChar ℂ ℂ β → GlobalTheory.BI.IsChar ℂ ℂ B → Pairs A α → Pairs B β →
    Pairs (hc a b A B n) (hc a b α β n)
def HcOne : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ),
    α 1 ≠ 0 → β 1 ≠ 0 → hc a b α β n 1 ≠ 0
def DetPair : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (t c : ℕ),
    Pairs (J θ (List.replicate t (1, c)) t) (detc θ t c)
def JDPair : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), Inj θ → ∀ a : Lbl, a.Ok → a.q = Nat.card F →
    deg (expand a.D ++ a.L) = a.rk ∧ Pairs (J θ (expand a.D ++ a.L) a.rk) (JD θ a.D a.L a.rk)
def CuspFrob : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), Inj θ → ∀ m c c' i : ℕ, 0 < m →
    c' ≡ c * Nat.card F ^ i [MOD Nat.card F ^ m - 1] → cusp θ m c' = cusp θ m c
def AvgMap : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (U Z W X : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G U) (κ : Representation ℂ H Z)
    (η : Representation ℂ G X) (Φ : Z →ₗ[ℂ] U) (ev : U →ₗ[ℂ] W) (ψ : X →ₗ[ℂ] Z),
    (∀ (h : H) z, Φ (κ h z) = ρ h (Φ z)) → (∀ g ∉ H, ∀ z, ev (ρ g (Φ z)) = 0) → (∀ z, ev (Φ z) = 0 → z = 0) →
    (∀ (h : H) x, ψ (η h x) = κ h (ψ x)) → ψ ≠ 0 → ∃ Ψ : X →ₗ[ℂ] U, Ψ ≠ 0 ∧ ∀ g x, Ψ (η g x) = ρ g (Ψ x)
def IndMap : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (W Z : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) (κ : Representation ℂ (Levi 𝓀[k] fun a => Fin (d a)) Z) (j : Z →ₗ[ℂ] W),
    Function.Injective j →
    (∀ (x : leviK k fun a => Fin (d a)) (z : Z), j (κ (redLevi k _ x) z) = ρ (x : Levi k fun a => Fin (d a)) (j z)) →
    ∃ (Φ : Z →ₗ[ℂ] fixed (parInd (stdBlocks d hd) ρ) (KOne k (Fin N)))
      (ev : fixed (parInd (stdBlocks d hd) ρ) (KOne k (Fin N)) →ₗ[ℂ] W),
      (∀ (p : parab 𝓀[k] (stdBlocks d hd)) z,
        Φ (κ (leviProj 𝓀[k] (stdBlocks d hd) p) z) = levelZero (parInd (stdBlocks d hd) ρ) p (Φ z)) ∧
      (∀ γ ∉ parab 𝓀[k] (stdBlocks d hd), ∀ z, ev (levelZero (parInd (stdBlocks d hd) ρ) γ (Φ z)) = 0) ∧
      ∀ z, ev (Φ z) = 0 → z = 0
def TensInc : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s : ℕ) (d : Fin s → ℕ) (V : Fin s → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (V a)),
    ∃ j : (PiTensorProduct ℂ fun a => fixed (σ a) (KOne k (Fin (d a)))) →ₗ[ℂ] PiTensorProduct ℂ V, Function.Injective j ∧
      ∀ (x : leviK k fun a => Fin (d a)) z, j (piTensor (fun a => levelZero (σ a)) (redLevi k _ x) z) =
        piTensor σ (x : Levi k fun a => Fin (d a)) (j z)
def UnlFull : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (s : ℕ) (x : Fin s → IrrGL k) (hd : ∑ a, (x a).1 = N), HasSupport π (Finset.univ.val.map x) →
    GlobalTheory.RoadU.Unlinked (Finset.univ.val.map x) → Nonempty (π.Equiv (prodIrr x hd))
def LblFull : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (θ : AlgebraicClosure 𝓀[k] →* ℂ) (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ (s : ℕ) (x : Fin s → IrrGL k) (c : Fin s → ℕ) (hd : ∑ a, (x a).1 = N), Nonempty (π.Equiv (prodIrr x hd)) →
    (∀ a γ, LinearMap.trace ℂ _ (levelZero (x a).rep γ) = cusp θ (x a).1 (c a) γ) →
    ∀ T : GL (Fin N) 𝓀[k] → ℂ, GlobalTheory.BI.IsChar ℂ ℂ T → Pairs (J θ (List.ofFn fun a => ((x a).1, c a)) N) T → Meets (levelZero π) T
def InertOf : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)), IsPlaceOver A v → ∀ (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    ∀ (m : ℕ) (x y : IrrCl (GL (Fin m) (v.adicCompletion E))), IrrGL.IsCusp ⟨m, x⟩ → IrrGL.IsCusp ⟨m, y⟩ →
      UpperTheory.Zero.LLC.DZ ⟨m, x⟩ → UpperTheory.Zero.LLC.DZ ⟨m, y⟩ →
      (∀ γ, LinearMap.trace ℂ _ (levelZero x.rep.ρ γ) = LinearMap.trace ℂ _ (levelZero y.rep.ρ γ)) →
      IrrGL.Inert ⟨m, x⟩ ⟨m, y⟩
def LblMixed : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 E)), IsPlaceOver A v → ∀ (g : ℕ) [Fact g.Prime] (i : ℚ_[g] ≃+* v.adicCompletion E), Continuous i →
    ∀ (θ : AlgebraicClosure 𝓀[v.adicCompletion E] →* ℂ), Inj θ → ∀ (n : ℕ) (τ : SmIrr (GL (Fin n) (v.adicCompletion E))),
      Mixed (IrrGL.of τ.ρ τ.smooth τ.irred) →
      ∃ (a : Lbl) (s : Multiset (IrrGL (v.adicCompletion E))), HasLbl θ τ.ρ a ∧ a.Apart ∧ HasSupport τ.ρ s ∧
        ∀ p ∈ a.L, ∃ y ∈ s, y.1 = p.1
def LblOfType : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (θ : AlgebraicClosure 𝓀[k] →* ℂ), Inj θ → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ (s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (ω : Fin s → 𝓀[k]ˣ →* ℂˣ), (∀ a, 0 < d a) →
    UpperTheory.Gal.TypesAndIwahori.HasTypeVec π (stdBlocks d hd) ω →
    ∃ c : Fin s → ℕ, (∀ a u, (ω a u : ℂ) = θ (algebraMap _ _ (u : 𝓀[k])) ^ c a) ∧
      HasLbl θ π ⟨Nat.card 𝓀[k], List.ofFn fun a => (d a, c a), []⟩
def LeDet : Prop :=
  ∀ a b : Lbl, 2 ≤ a.q → a.L = [] → a.Le b → ∃ f : ℕ, 0 < f ∧ b.q = a.q ^ f ∧ b.L = [] ∧
    b.D = a.D.map fun p => (p.1, p.2 * ∑ i ∈ Finset.range f, a.q ^ i)
def NormRes : Prop :=
  ∀ (E M Ω : Type) [Field E] [NumberField E] [Field M] [NumberField M] [Field Ω] [Algebra E M] [Algebra E Ω] [Algebra M Ω]
    [IsScalarTower E M Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 E))
    (w : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal], IsPlaceOver A v → IsPlaceOver A w →
    (∀ t ∈ Ine (F := E) A, UpperTheory.Gal.UnramifiedFromSplittingCriterion.Fixes M t) → ∀ e e', ResEmb A v e → ResEmb A w e' →
    ∀ f : ℕ, normV w = normV v ^ f → ∀ u : 𝒪[w.adicCompletion M]ˣ, ∃ u₀ : 𝒪[v.adicCompletion E]ˣ,
      unitIncl _ u₀ = GlobalTheory.BCChar.normU v w (unitIncl _ u) ∧
      e (algebraMap _ _ ((unitRes _ u₀ : 𝓀[v.adicCompletion E]ˣ) : 𝓀[v.adicCompletion E])) =
        e' (algebraMap _ _ ((unitRes _ u : 𝓀[w.adicCompletion M]ˣ) : 𝓀[w.adicCompletion M])) ^ ∑ i ∈ Finset.range f, normV v ^ i
end UpperTheory.Gal.InertialTypesAlt


