-- Prove2me | Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:12:39.455494+00:00
-- url     : https://prove2.me/theorems/3950f176-4cd7-569b-9ff6-b7f8d1e61967
-- title:
--   Place Data
-- statement:
--   Definitions and structural lemmas for Place Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PlaceData.lean

import Definitions.hex_c0.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_OpCover
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Mem_PosDirichlet_const
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et NumberField IsDedekindDomain TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois pullTot)
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ)
open UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.Gal.Mod
def piG {k L : Type} [Field k] [Field L] {H : HTower k} {θ : H.Γ → L} {O : Type} [CommRing O] [Algebra O k] (C : Cover H θ O)
    (Ω : Type) [Field Ω] [Algebra k Ω] : H.geomZ Ω ⟶ geom Ω (pullback.snd C.p (sp (algebraMap O k))) :=
  geomMap Ω H.q (pullback.lift C.π H.q C.ov) (pullback.lift_snd _ _ _)
def GalEx : Prop := ∀ {Y S : Scheme.{0}} (s : Y ⟶ S) (d : ℕ), FEt s d →
  ∃ (W : Scheme.{0}) (c : W ⟶ S) (G : Type) (_ : Group G) (_ : Finite G) (a : G → (W ⟶ W)) (σ : Fin d → (W ⟶ Y)),
    IsGalois c G a ∧ Splits s c σ
def HopOp : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] (H : HTower k) (Ω : Type) [Field Ω] [Algebra k Ω], IsUnit (l : Ω) →
  ∀ g d, FEt (H.s g) d → hop l H Ω g =
    DirectSum.lmap fun n : ℤ => trHQ l (H.sΩ Ω g) (Wt.const _ 1) n 0 ∘ₗ pullHQ l (sch.map (H.tΩ Ω g)) n 0
def BCEx : Prop := ∀ (p : ℕ) (O k Ω : Type) [CommRing O] [Field k] [Algebra O k] [Field Ω] [Algebra k Ω], (p : k) ≠ 0 →
  ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of O)) (T : crystallineComparison.Corr p Y), T.r ≫ g = T.p ≫ g →
    ∃ c : TranscendenceTraces.Corr (geom Ω (pullback.snd g (sp (algebraMap O k)))) (geom Ω (pullback.snd g (sp (algebraMap O k)))),
      IsBC T (Wt.const _ 1) (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) c
def LiesOp : Prop := ∀ (l : ℕ) [Fact l.Prime] (p : ℕ) (k L : Type) [Field k] [Field L] (H : HTower k) (θ : H.Γ → L) (O : Type)
  [CommRing O] [Algebra O k] (C : Cover H θ O) (Ω : Type) [Field Ω] [Algebra k Ω], IsUnit (l : Ω) →
  ∀ (T : crystallineComparison.Corr p C.Y) (g : H.Γ) (d m : ℕ), FEt (H.s g) d → C.Lies g T.p T.r m →
  ∀ c : TranscendenceTraces.Corr (geom Ω (pullback.snd C.p (sp (algebraMap O k)))) (geom Ω (pullback.snd C.p (sp (algebraMap O k)))),
    IsBC T (Wt.const _ 1) (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) c →
    hop l H Ω g ∘ₗ pullTot l (sch.map (piG C Ω)) =
      (m : ℚ_[l]) • (pullTot l (sch.map (piG C Ω)) ∘ₗ DirectSum.lmap fun n : ℤ => c.opQ l n 0)
def FixDesc : Prop := ∀ (l : ℕ) [Fact l.Prime] (k L : Type) [Field k] [Field L] [Algebra ℚ_[l] L] (H : HTower k) (θ : H.Γ → L) (O : Type)
  [CommRing O] [Algebra O k] (C : Cover H θ O) (Ω : Type) [Field Ω] [Algebra k Ω], IsUnit (l : Ω) →
  ∀ x ∈ piece l H Ω L θ, ∃ y, x = (pullTot l (sch.map (piG C Ω))).baseChange L y
def TowES : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (p f n : ℕ), p.Prime →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ¬ IsUnit (p : O) →
  ∀ (K : Type) [Field K] [Algebra O K], (p : K) ≠ 0 → (∀ a : IsLocalRing.ResidueField O, a ^ p ^ f = a) →
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (V : ValuationSubring Ω)
    (hV : ∀ a : O, algebraMap K Ω (algebraMap O K a) ∈ V),
    (∀ a ∈ IsLocalRing.maximalIdeal O, V.valuation (algebraMap K Ω (algebraMap O K a)) < 1) → V.valuation (l : Ω) = 1 →
  ∀ (L : Type) [Field L] [Algebra ℚ_[l] L] (H : HTower K) (θ : H.Γ → L), Nice H → ∀ (C : Cover H θ O) (ϑ : ℕ → L), C.Cong p f n ϑ →
  (∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ piece l H Ω L θ, galV l H Ω L σ x ∈ piece l H Ω L θ) →
  ∀ σ : Ω ≃ₐ[K] Ω, (∀ v ∈ V, σ v ∈ V) → ∀ x ∈ piece l H Ω L θ,
    ((∀ v ∈ V, V.valuation (σ v - v) < 1) → galV l H Ω L σ x = x) ∧
    ((∀ v ∈ V, V.valuation (σ v - v ^ p ^ f) < 1) → ∑ j : Fin (n + 1), (((co (p ^ f) j : ℤ) : L) * ϑ j) •
      (galV l H Ω L σ⁻¹)^[n - j] x = 0)
def PlaceData : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
  (∀ a : Ow w, algebraMap E Ω (algebraMap (Ow w) E a) ∈ A) ∧
  (∀ a ∈ IsLocalRing.maximalIdeal (Ow w), A.valuation (algebraMap E Ω (algebraMap (Ow w) E a)) < 1) ∧
  (∀ a : IsLocalRing.ResidueField (Ow w), a ^ Ideal.absNorm w.asIdeal = a) ∧ normV w = Ideal.absNorm w.asIdeal ∧
  (∀ m : ℕ, (m : 𝓞 E) ∉ w.asIdeal → A.valuation (m : Ω) = 1) ∧ (∀ m : ℕ, (m : 𝓞 E) ∈ w.asIdeal → ¬ IsUnit (m : Ow w)) ∧
  (∀ s ∈ Ine (F := E) A, (∀ v ∈ A, s v ∈ A) ∧ ∀ v ∈ A, A.valuation (s v - v) < 1) ∧
  ∀ (q : ℕ) (σ : G E Ω), IsFrob A q σ → (∀ v ∈ A, σ v ∈ A) ∧ ∀ v ∈ A, A.valuation (σ v - v ^ q) < 1
def GrPass : Prop := ∀ (Γ L : Type) [Group Γ] [Field L] (d : ℕ) (ρ₀ ρ : Γ →* GL (Fin d) L), IsGr ρ₀ ρ → ∀ (g : Γ) (P : Polynomial L),
  Polynomial.aeval (ρ₀ g : Matrix (Fin d) (Fin d) L) P = 0 → Polynomial.aeval (ρ g : Matrix (Fin d) (Fin d) L) P = 0
end UpperTheory.Gal.Mod
end


