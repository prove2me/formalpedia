-- Prove2me | Definitions.hex_36.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExtAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExtAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:13:19.783653+00:00
-- url     : https://prove2.me/theorems/36a53355-18e4-539d-8da2-ff3c77a8d305
-- title:
--   Clopen Ext Alt
-- statement:
--   Definitions and structural lemmas for Clopen Ext Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FiniteEtaleClopen/ClopenExtAlt.lean

import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open GlobalTheory.GalV (HTower)
namespace UpperTheory.Gal.Int.Geo.Cut
structure Part {Y' Y : Scheme.{0}} (j : Y' ⟶ Y) : Prop where
  op : IsOpenImmersion j
  cl : IsClosed (Set.range j)
structure Res {Y' Y T' T : Scheme.{0}} (j : Y' ⟶ Y) (s t : T ⟶ Y) (i : T' ⟶ T) (s' t' : T' ⟶ Y') : Prop where
  op : IsOpenImmersion i
  rng : Set.range i = s ⁻¹' Set.range j ∩ t ⁻¹' Set.range j
  es : s' ≫ j = i ≫ s
  et : t' ≫ j = i ≫ t
def StalkDom : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Y : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of O)), Smooth p →
    ∀ y : Y, IsDomain (Y.presheaf.stalk y)
def GenDense : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (Y : Scheme.{0}) (p : Y ⟶ Spec (CommRingCat.of O)), Flat p →
    Dense {y : Y | (p y).asIdeal = ⊥}
def GenRange : Prop :=
  ∀ (O k : Type) [CommRing O] [IsDomain O] [Field k] [Algebra O k] [IsFractionRing O k] (Y : Scheme.{0})
    (p : Y ⟶ Spec (CommRingCat.of O)), Set.range (pullback.fst p (gen O k)) = {y : Y | (p y).asIdeal = ⊥} ∧
      Topology.IsEmbedding (pullback.fst p (gen O k))
def ClopenExt : Prop :=
  ∀ (O k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field k] [Algebra O k] [IsFractionRing O k] (Y : Scheme.{0})
    (p : Y ⟶ Spec (CommRingCat.of O)), Smooth p → ∀ U : Set ↥(pullback p (gen O k)), IsClopen U →
    ∃ V : Y.Opens, IsClosed (V : Set Y) ∧ pullback.fst p (gen O k) ⁻¹' V = U
def CoverCut : Prop :=
  ∀ (k L O : Type) [Field k] [Field L] [CommRing O] [Algebra O k] (H : HTower k) (θ : H.Γ → L) (C : Cover H θ O) (V : C.Y.Opens),
    IsClosed (V : Set C.Y) → pullback.fst C.p (gen O k) ⁻¹' V = Set.range (pullback.lift C.π H.q C.ov) →
    ∃ (C' : Cover H θ O) (j : C'.Y ⟶ C.Y), Part j ∧ Set.range j = V ∧ C'.p = j ≫ C.p ∧ C'.π ≫ j = C.π ∧ C'.Onto
def ResEx : Prop :=
  ∀ (Y' Y T : Scheme.{0}) (j : Y' ⟶ Y) (s t : T ⟶ Y), Part j → ∃ (T' : Scheme.{0}) (i : T' ⟶ T) (s' t' : T' ⟶ Y'), Res j s t i s' t'
def LiesCut : Prop :=
  ∀ (k L O : Type) [Field k] [Field L] [CommRing O] [Algebra O k] (H : HTower k) (θ : H.Γ → L) (C C' : Cover H θ O) (j : C'.Y ⟶ C.Y),
    Part j → C'.π ≫ j = C.π → ∀ (g : H.Γ) (T : Scheme.{0}) (s t : T ⟶ C.Y) (m : ℕ), C.Lies g s t m →
    (∀ x : T, s x ∈ Set.range C.π → t x ∈ Set.range C.π) ∧
      ∀ (T' : Scheme.{0}) (i : T' ⟶ T) (s' t' : T' ⟶ C'.Y), Res j s t i s' t' → C'.Lies g s' t' m
def FEtCut : Prop :=
  ∀ (Y' Y T' T : Scheme.{0}) (j : Y' ⟶ Y) (s t : T ⟶ Y) (i : T' ⟶ T) (s' t' : T' ⟶ Y') (d : ℕ), Part j → Res j s t i s' t' →
    (∀ x : T, s x ∈ Set.range j → t x ∈ Set.range j) → FEt s d → FEt s' d
def CorrCut : Prop :=
  ∀ (l : ℕ) (Y' Y T' : Scheme.{0}) (j : Y' ⟶ Y) (T : crystallineComparison.Corr l Y) (i : T' ⟶ T.Z) (s' t' : T' ⟶ Y'), Part j → Res j T.p T.r i s' t' →
    (∀ x : T.Z, T.p x ∈ Set.range j → T.p x ∈ Y.basicOpen (l : Γ(Y, ⊤)) → T.r x ∈ Set.range j) →
    IsFinite s' ∧ Etale (s' ∣_ Y'.basicOpen (l : Γ(Y', ⊤))) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K], (l : K) ≠ 0 → ∀ y : Spec (CommRingCat.of K) ⟶ Y',
        Nat.card {z : Spec (CommRingCat.of K) ⟶ T' // z ≫ s' = y} = T.d
def PtIdCut : Prop :=
  ∀ (l q n : ℕ) (Y' Y : Scheme.{0}) (j : Y' ⟶ Y) (π : Γ(Y, ⊤)) (T : Fin (n + 1) → crystallineComparison.Corr l Y) (T' : Fin (n + 1) → crystallineComparison.Corr l Y')
    (i : ∀ a, (T' a).Z ⟶ (T a).Z), Part j → (∀ a, Res j (T a).p (T a).r (i a) (T' a).p (T' a).r) →
    (∀ a (x : (T a).Z), (T a).p x ∈ Set.range j → (T a).p x ∈ Y.basicOpen (l : Γ(Y, ⊤)) → (T a).r x ∈ Set.range j) →
    crystallineComparison.PtId l q n π T → crystallineComparison.PtId l q n (j.appTop π) T'
end UpperTheory.Gal.Int.Geo.Cut


