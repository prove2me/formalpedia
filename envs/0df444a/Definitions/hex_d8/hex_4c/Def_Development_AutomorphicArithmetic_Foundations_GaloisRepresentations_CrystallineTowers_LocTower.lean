-- Prove2me | Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:08:58.377795+00:00
-- url     : https://prove2.me/theorems/d84c87a7-b646-5e8b-b482-16530b8dc242
-- title:
--   Loc Tower
-- statement:
--   Definitions and structural lemmas for Loc Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/LocTower.lean

import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
import Definitions.hex_c1.hex_7e.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SplitsSelfOfIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC TensorProduct
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.Pst CrystallineSemistableComparison UpperTheory.Gal.Int.Geo
open GlobalTheory.GalV (HTower Htot hop galV galTot pullTot IsCorrOp)
namespace UpperTheory.Gal.Seam
def kOf {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) : E →+* ↥Bw.Kw.1 :=
  (Bw.j.comp (algebraMap E Ω)).codRestrict Bw.Kw.1 Bw.j_E
def mod {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {L : Type} [Field L] {H : HTower ↥K} {θ : H.Γ → L}
    (C : Cover H θ ↥(OK l K)) : Model l K := ⟨C.Y, C.p⟩
def toMod {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {L : Type} [Field L] {H : HTower ↥K} {θ : H.Γ → L}
    (C : Cover H θ ↥(OK l K)) : H.geomZ (PadicAlgCl l) ⟶ GlobalTheory.Et.geom (PadicAlgCl l) (mod C).q :=
  GlobalTheory.Et.geomMap (PadicAlgCl l) H.q (pullback.lift C.π H.q C.ov) (pullback.lift_snd _ _ _)
def HopEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CharZero Ω] (H : HTower k),
  Nice H → ∀ g, IsCorrOp l (H.sΩ Ω g) (H.tΩ Ω g) (hop l H Ω g)
def NiceBc : Prop := ∀ (k K : Type) [Field k] [Field K] (τ : k →+* K) (H : HTower k), Nice H → Nice (bcAlong H τ)
def LocTower : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K Ω Ω' : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Field Ω'] [Algebra k Ω]
  [IsAlgClosure k Ω] [Algebra K Ω'] [IsAlgClosed Ω'] (τ : k →+* K) (j : Ω →+* Ω'), (∀ x, j (algebraMap k Ω x) = algebraMap K Ω' (τ x)) →
  ∀ (H : HTower k), Nice H → ∀ (L : Type) [Field L] [Algebra ℚ_[l] L] (θ : H.Γ → L) (d : ℕ) (ρ₀ : (Ω ≃ₐ[k] Ω) →* GL (Fin d) L),
    IsMat l H Ω L θ ρ₀ → ∃ ρ₁ : (Ω' ≃ₐ[K] Ω') →* GL (Fin d) L, IsMat l (bcAlong H τ) Ω' L θ ρ₁ ∧
      ∀ σ σ', (∀ x, σ' (j x) = j (σ x)) → ρ₁ σ' = ρ₀ σ
def BcCover : Prop := ∀ (k K O O' L : Type) [Field k] [Field K] [CommRing O] [CommRing O'] [Algebra O k] [Algebra O' K] [Field L]
  (τ : k →+* K) (φ : O →+* O'), (∀ x, algebraMap O' K (φ x) = τ (algebraMap O k x)) →
  ∀ (H : HTower k) (θ : H.Γ → L) (C : Cover H θ O), ∃ (C' : Cover (bcAlong H τ) θ O') (u : C'.Y ⟶ C.Y),
    IsPullback u C'.p C.p (Spec.map (CommRingCat.ofHom φ)) ∧
    C'.π ≫ u = pullback.fst H.q (Spec.map (CommRingCat.ofHom τ)) ≫ C.π ∧ (C.Onto → C'.Onto) ∧ (C.Good → C'.Good) ∧
    ∀ g (T : Scheme.{0}) (s t : T ⟶ C.Y) (m : ℕ), t ≫ C.p = s ≫ C.p → C.Lies g s t m →
      ∀ (T' : Scheme.{0}) (v : T' ⟶ T) (s' t' : T' ⟶ C'.Y), IsPullback v s' s u → t' ≫ u = v ≫ t → t' ≫ C'.p = s' ≫ C'.p →
        C'.Lies g s' t' m
def IntMap : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
  ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
    ∃ φ : Ow w →+* ↥(OK l Bw.Kw.1), (∀ x, algebraMap ↥(OK l Bw.Kw.1) ↥Bw.Kw.1 (φ x) = kOf Bw (algebraMap (Ow w) E x)) ∧
      ∀ ϖ, Irreducible ϖ → Irreducible (φ ϖ)
def PieceIn : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (L : Type) [Field L] [Algebra ℚ_[l] L]
  (H : HTower ↥K) (θ : H.Γ → L), Nice H → ∀ C : Cover H θ ↥(OK l K), C.Onto →
    Function.Injective ((pullTot l (sch.map (toMod C))).baseChange L) ∧
    piece l H (PadicAlgCl l) L θ ≤ LinearMap.range ((pullTot l (sch.map (toMod C))).baseChange L) ∧
    ∀ σ, galTot l (PadicAlgCl l) H.q σ ∘ₗ pullTot l (sch.map (toMod C)) =
      pullTot l (sch.map (toMod C)) ∘ₗ galTot l (PadicAlgCl l) (mod C).q σ
def NegVan : Prop := ∀ (l : ℕ) [Fact l.Prime] (X : Scheme.{0}) (n : ℤ), n < 0 → Subsingleton (HQ l (sch.obj X) n 0)
def GoodOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (M : Model l K),
  Smooth M.p → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver M.p → M.Good
def MatIn : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (H : HTower ↥K.1) (θ : H.Γ → Om l), Nice H →
  ∀ C : Cover H θ ↥(OK l K.1), C.Onto → ∀ (d : ℕ) (ρ₁ : (PadicAlgCl l ≃ₐ[↥K.1] PadicAlgCl l) →* GL (Fin d) (Om l)),
    IsMat l H (PadicAlgCl l) (Om l) θ ρ₁ → ∃ (N : ℕ) (a : Fin N → ℕ) (b : ∀ n : Fin N, Module.Basis (Fin (a n)) ℚ_[l] ((mod C).V n))
      (M : Matrix (Σ n, Fin (a n)) (Fin d) (Om l)), Function.Injective M.mulVec ∧ ∀ σ : ↥(GK K),
        (Matrix.blockDiagonal' fun n : Fin N => (mod C).mat n (b n) σ).map (algebraMap ℚ_[l] (Om l)) * M =
          M * (ρ₁ (IntermediateField.fixingSubgroupEquiv K.1 σ) : Matrix (Fin d) (Fin d) (Om l))
def SubAdm : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
  ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (N d : ℕ) (a : Fin N → ℕ)
    (R : ∀ n, ↥(GK Bw.Kw) → Matrix (Fin (a n)) (Fin (a n)) ℚ_[l]) (r : ↥Gw →* GL (Fin d) (Om l)),
    (∀ n, R n 1 = 1 ∧ (∀ σ σ', R n (σ * σ') = R n σ * R n σ') ∧ IsAdmP P (GK Bw.Kw) (R n)) →
    ∀ M : Matrix (Σ n, Fin (a n)) (Fin d) (Om l), Function.Injective M.mulVec →
    (∀ g : ↥Gw, (Matrix.blockDiagonal' fun n => R n (Bw.e g)).map (algebraMap ℚ_[l] (Om l)) * M =
      M * (r g : Matrix (Fin d) (Fin d) (Om l))) → IsCrysAt P Bw r
def GrCrys : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
  ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (d : ℕ) (r₀ r : ↥Gw →* GL (Fin d) (Om l)),
    IsGr r₀ r → IsCrysAt P Bw r₀ → IsCrysAt P Bw r
end UpperTheory.Gal.Seam


