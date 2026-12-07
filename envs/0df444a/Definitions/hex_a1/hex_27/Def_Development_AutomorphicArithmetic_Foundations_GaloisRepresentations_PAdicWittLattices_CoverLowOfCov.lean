-- Prove2me | Definitions.hex_a1.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_CoverLowOfCov
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_CoverLowOfCov
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:27.102486+00:00
-- url     : https://prove2.me/theorems/a127feb5-972c-5362-9a79-fcaca03445b1
-- title:
--   Cover Low Of Cov
-- statement:
--   Definitions and structural lemmas for Cover Low Of Cov, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/CoverLowOfCov.lean

import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitDesc
import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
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
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Int.Geo PositivityTheory.AutomorphicGaloisHodgeTate.G8
universe u
namespace UpperTheory.Gal.G3
def TrBc : Prop := ∀ {B B' : Scheme.{0}} {R : Type} [Field R] (T : Th.{u} B R) (g : B ⟶ B') {Z Y : Scheme.{0}} (p : Z ⟶ B')
  (q : Y ⟶ B') (s : Y ⟶ Z) [IsFinite s] [Etale s] (hs : s ≫ p = q) (tr : T.H (pullback.snd q g) →ₗ[R] T.H (pullback.snd p g)),
  T.IsTr (pullback.snd p g) (pullback.snd q g) (bcMap g s hs) tr → (T.bc g).IsTr p q s tr
def HodgeOpBc : Prop := ∀ (k F : Type) [Field k] [Field F] (φ : k →+* F) (H : HTower k) (g : H.Γ) [IsFinite (H.s g)] [Etale (H.s g)]
  (a b : ℕ), IsFinite ((bcAlong H φ).s g) ∧ Etale ((bcAlong H φ).s g) ∧
  ∃ tr, ((hodge F a b).bc (Spec.map (CommRingCat.ofHom φ))).IsTr H.q (H.s g ≫ H.q) (H.s g) tr ∧
    ∀ (_ : IsFinite ((bcAlong H φ).s g)) (_ : Etale ((bcAlong H φ).s g)) (x : hodgeH (bcAlong H φ).q a b),
      hodgeTrace (s := (bcAlong H φ).q) (s' := (bcAlong H φ).s g ≫ (bcAlong H φ).q) (f := (bcAlong H φ).s g) rfl a b
        (hodgePull (s := (bcAlong H φ).q) (s' := (bcAlong H φ).s g ≫ (bcAlong H φ).q) ((bcAlong H φ).comm g) a b x) =
      tr (((hodge F a b).bc (Spec.map (CommRingCat.ofHom φ))).pull (H.t g) (H.comm g) x)
def HopLies : Prop := ∀ (l : ℕ) [Fact l.Prime] {k L O : Type} [Field k] [Field L] [CommRing O] [Algebra O k], (l : k) ≠ 0 →
  ∀ {H : HTower k} {θ : H.Γ → L} (C : Cover H θ O) (D : LowData C), Nice H → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (g : H.Γ),
  hop l H Ω g ∘ₗ (etG l k Ω).pull (piK C) (piK_snd C) =
    (D.m g : ℚ_[l]) • ((etG l k Ω).pull (piK C) (piK_snd C) ∘ₗ hop l (low D) Ω g)
def GenIso : Prop := ∀ {O O' k K : Type} [CommRing O] [CommRing O'] [Field k] [Field K] [Algebra O k] [Algebra O' K]
  (φ : O →+* O') (τ : k →+* K), (∀ x, algebraMap O' K (φ x) = τ (algebraMap O k x)) → ∀ {X : Scheme.{0}} (p : X ⟶ sp O),
  ∃ e : pullback (pullback.snd p (Spec.map (CommRingCat.ofHom φ))) (gen O' K) ≅
      pullback (pullback.snd p (gen O k)) (Spec.map (CommRingCat.ofHom τ)),
    e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    e.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _
def ModBc : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) {O : Type} [CommRing O] [IsNoetherianRing O]
  (φ : O →+* ↥(CrystallineSemistableComparison.OK l K.1)) {Y W : Scheme.{0}} (p : Y ⟶ sp O) (d : ℕ), SmoothOfRelativeDimension d p → IsProjOver p →
  ∀ (c : W ⟶ Y) [IsFinite c] [Etale c],
    (⟨_, pullback.snd (c ≫ p) (Spec.map (CommRingCat.ofHom φ))⟩ : CrystallineSemistableComparison.Model l K.1).Sm ∧
      SmoothOfRelativeDimension d (pullback.snd (c ≫ p) (Spec.map (CommRingCat.ofHom φ)))
def LowCov : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (l : ℕ) [Fact l.Prime] (H : HTower E) (θ : H.Γ → Qbar l) (w : HeightOneSpectrum (𝓞 E))
    (C : Cover H θ (Ow w)) (D : LowData C) (K : FinExt l) (τK : E →+* ↥K.1),
    (∀ x : Ow w, ‖(τK (x : E) : Qbar l)‖ ≤ 1) → HasGoodCovers (bcAlong (low D) τK) id
end UpperTheory.Gal.G3
end


