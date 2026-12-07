-- Prove2me | Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:11:28.104995+00:00
-- url     : https://prove2.me/theorems/74bf31f4-ca1d-5ced-9908-1699a39cec0c
-- title:
--   Nil To Phi Alt
-- statement:
--   Definitions and structural lemmas for Nil To Phi Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/NilToPhiAlt.lean

import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_fe.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qp7_summable_absNorm_rpow_inv__1131da3fa2ce
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module Matrix
open GlobalTheory.GalV (HTower)
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo
def InCrys {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type}
    [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (f q n : ℕ) (ϑ : ℕ → Om l) {a : ℕ}
    (r₀ : ↥Gw →* GL (Fin a) (Om l)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[l] V) (_ : Module.Finite ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK Bw.Kw) V)
    (T : ℕ → End ℚ_[l] V) (b : (Fin a → Om l) →ₗ[Om l] Om l ⊗[ℚ_[l]] V), IsCrys (P.PD Bw.Kw) ρ ∧ AnnD (σCr P Bw.Kw) (ψCr P f) q n ρ T ∧
    Function.Injective b ∧ (∀ g x, b ((r₀ g : Matrix (Fin a) (Fin a) (Om l)) *ᵥ x) = (ρ (Bw.e g)).baseChange (Om l) (b x)) ∧
    ∀ j ≤ n, ∀ x, (T j).baseChange (Om l) (b x) = ϑ j • b x
def GeoSide : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (H : HTower E) (θ : H.Γ → Om l), Nice H → ∀ (a : ℕ) (ρ₀ : G E Ω →* GL (Fin a) (Om l)), IsMat l H Ω (Om l) θ ρ₀ →
    ∀ w : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → ∀ (n : ℕ) (ϑ : ℕ → Om l), CongAt H θ w n ϑ →
    ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
      InCrys P Bw (resDeg l w) (normV w) n ϑ (ρ₀.comp (Dec (F := E) A).subtype)
def JoinQ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (f q n : ℕ) (ϑ : ℕ → Om l) (a : ℕ) (r₀ r : ↥Gw →* GL (Fin a) (Om l)),
    Continuous r → IsGr r₀ r → InCrys P Bw f q n ϑ r₀ →
    ∃ (LL : FinExt l) (r' : ↥Gw →* GL (Fin a) ↥LL.1) (ϑ' : ℕ → ↥LL.1), IsModel Bw r LL r' ∧ Bw.IsCrysE P LL r' ∧
      (∀ j ≤ n, algebraMap ↥LL.1 (Om l) (ϑ' j) = ϑ j) ∧ NilD (σSt P Bw.Kw) (ψSt P f) (Bw.repE LL r') (heckePol q n ϑ')
def NilToPhi : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Om l ≃+* ℂ)
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (a : ℕ)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (LL : FinExt l) (r' : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL.1),
    IsModel Bw r LL r' → Bw.IsCrysE P LL r' → ∀ (Q : Polynomial ↥LL.1), NilD (σSt P Bw.Kw) (ψSt P (resDeg l w)) (Bw.repE LL r') Q →
    ∀ (s : Multiset ℂ) (u : ℂ), u ≠ 0 → Q.map (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))) = Polynomial.C u * rootPol s →
    IsCrysAt P Bw r ∧ ∃ g : ↥(Weil h), deg g = -1 ∧ ∃ m : ℕ, (wdAt P ι Bw h hj r).charPol g ∣ rootPol s ^ m
def PtIdBC : Prop :=
  ∀ (l q n : ℕ) (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (φ : O →+* O') (ϖ : O), Irreducible ϖ → Irreducible (φ ϖ) → (∀ x : O', φ ϖ ∣ x ^ q - x) →
    ∀ (Y Y' : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of O)) (p' : Y' ⟶ Spec (CommRingCat.of O')) (g : Y' ⟶ Y),
    IsPullback g p' p (Spec.map (CommRingCat.ofHom φ)) → ∀ T : Fin (n + 1) → Corr l Y, (∀ j, (T j).r ≫ p = (T j).p ≫ p) →
    PtId l q n (fn p ϖ) T → ∃ (T' : Fin (n + 1) → Corr l Y') (κ : ∀ j, (T' j).Z ⟶ (T j).Z),
      (∀ j, IsPullback (κ j) (T' j).p (T j).p g ∧ κ j ≫ (T j).r = (T' j).r ≫ g ∧ (T' j).r ≫ p' = (T' j).p ≫ p') ∧ PtId l q n (fn p' (φ ϖ)) T'
def AnnPi : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (I : Type) [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ_[l] (V i)] [∀ i, Module.Finite ℚ_[l] (V i)] (ρ : ∀ i, Representation ℚ_[l] ↥(GK K) (V i)) (f q n : ℕ)
    (T : ∀ i, ℕ → End ℚ_[l] (V i)) (ρ' : Representation ℚ_[l] ↥(GK K) (∀ i, V i)) (T' : ℕ → End ℚ_[l] (∀ i, V i)),
    (∀ g x i, ρ' g x i = ρ i g (x i)) → (∀ j x i, T' j x i = T i j (x i)) →
    ((∀ i, IsCrys (P.PD K) (ρ i)) → IsCrys (P.PD K) ρ') ∧
      ((∀ i, AnnD (σCr P K) (ψCr P f) q n (ρ i) (T i)) → AnnD (σCr P K) (ψCr P f) q n ρ' T')
end UpperTheory.Ru.crystallineComparison


