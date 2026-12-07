-- Prove2me | Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:10:12.800424+00:00
-- url     : https://prove2.me/theorems/6424234c-5c63-50fa-879f-93ccd16e27e5
-- title:
--   Jump Step Of
-- statement:
--   Definitions and structural lemmas for Jump Step Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/JumpStepOf.lean

import Definitions.hex_36.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_Leaves
import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
section Low
variable {k L : Type} [Field k] [Field L] {H : HTower k} {θ : H.Γ → L} {O : Type} [CommRing O] [Algebra O k]
structure LowData (C : Cover H θ O) : Type 1 where
  T : H.Γ → Scheme.{0}
  s : ∀ g, T g ⟶ C.Y
  t : ∀ g, T g ⟶ C.Y
  d : H.Γ → ℕ
  m : H.Γ → ℕ
  fet : ∀ g, FEt (s g) (d g)
  comm : ∀ g, t g ≫ C.p = s g ≫ C.p
  lies : ∀ g, C.Lies g (s g) (t g) (m g)
def low {C : Cover H θ O} (D : LowData C) : HTower k where
  Γ := H.Γ
  Z := pullback C.p (gen O k)
  q := pullback.snd _ _
  Y g := pullback (D.s g ≫ C.p) (gen O k)
  s g := pullback.lift (pullback.fst _ _ ≫ D.s g) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  t g := pullback.lift (pullback.fst _ _ ≫ D.t g) (pullback.snd _ _) (by rw [Category.assoc, D.comm, pullback.condition])
  comm g := by rw [pullback.lift_snd, pullback.lift_snd]
end Low
def LowNice : Prop := ∀ (k L : Type) [Field k] [Field L] (H : HTower k) (θ : H.Γ → L) (O : Type) [CommRing O] [Algebra O k]
  (C : Cover H θ O) (D : LowData C), Nice (low D)
def LowHodge : Prop := ∀ (k L F : Type) [Field k] [Field L] [Field F] [CharZero F] (φ : k →+* F) (ψ : L →+* F) (H : HTower k)
  (θ : H.Γ → L) (O : Type) [CommRing O] [Algebra O k] (C : Cover H θ O) (D : LowData C), Nice H → C.Onto → ∀ a : ℕ,
  HOcc (bcAlong H φ) (fun g => ψ (θ g)) a → HOcc (bcAlong (low D) φ) (fun g => ψ (θ g / D.m g)) a
def LowPiece : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (H : HTower E) (θ : H.Γ → Qbar l) (O : Type) [CommRing O] [Algebra O E] (C : Cover H θ O) (D : LowData C), Nice H → C.Onto →
  ∀ (d₁ d₀ : ℕ) (ρ₁ : (Ω ≃ₐ[E] Ω) →* GL (Fin d₁) (Qbar l)) (ρ₀ : (Ω ≃ₐ[E] Ω) →* GL (Fin d₀) (Qbar l)),
    IsMat l (low D) Ω (Qbar l) (fun g => θ g / D.m g) ρ₁ → IsMat l H Ω (Qbar l) θ ρ₀ →
    ∃ A : Matrix (Fin d₀) (Fin d₁) (Qbar l), Function.Injective A.mulVec ∧ ∀ σ, (ρ₀ σ).val * A = A * (ρ₁ σ).val
def MatEx : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (H : HTower E) (θ : H.Γ → Qbar l), Nice H → ∃ (d : ℕ) (ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) (Qbar l)), IsMat l H Ω (Qbar l) θ ρ
def IsMatF {k : Type} [Field k] {l : ℕ} [Fact l.Prime] (H : HTower k) (Ω : Type) [Field Ω] [Algebra k Ω] (θ : H.Γ → Qbar l) {d : ℕ}
    (ρ : (Ω ≃ₐ[k] Ω) → Matrix (Fin d) (Fin d) (Qbar l)) : Prop :=
  ∃ b : Module.Basis (Fin d) (Qbar l) (piece l H Ω (Qbar l) θ), ∀ σ j, galV l H Ω (Qbar l) σ (b j).1 = ∑ i, ρ σ i j • (b i).1
def LocalMat : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (H : HTower E) (θ : H.Γ → Qbar l), Nice H →
  ∀ (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)
    (τK : E →+* ↥Bw.Kw.1), (∀ x, (τK x : Qbar l) = Bw.j (algebraMap E Ω x)) →
    HasOps l (bcAlong H τK) (Qbar l) id ∧ ∀ (d : ℕ) (ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) (Qbar l)), IsMat l H Ω (Qbar l) θ ρ →
      IsMatF (bcAlong H τK) (Qbar l) θ fun σ => (ρ (Bw.e.symm ((IntermediateField.fixingSubgroupEquiv Bw.Kw.1).symm σ) : Gw)).val
def CoverLow : Prop := CrystallineSemistableComparison.HTSpecB.HTSpecGood →
  ∀ (E : Type) [Field E] [NumberField E] (l : ℕ) [Fact l.Prime] (H : HTower E) (θ : H.Γ → Qbar l) (w : HeightOneSpectrum (𝓞 E))
    (C : Cover H θ (Ow w)) (D : LowData C) (K : FinExt l) (τK : E →+* ↥K.1),
    (∀ x : Ow w, ‖(τK (x : E) : Qbar l)‖ ≤ 1) → ∀ n, HTCover (bcAlong (low D) τK) id n
def BridgeInt : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
  ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
  ∀ (γ : GQ l) (x : Ow w), ‖γ (Bw.j (algebraMap E Ω (x : E)))‖ ≤ 1
def BCTower : Prop := ∀ (k K F : Type) [Field k] [Field K] [Field F] (τ : k →+* K) (φ : K →+* F) (H : HTower k), Nice H →
  Nice (bcAlong H τ) ∧ Nonempty (TowerBC φ (bcAlong H τ) (bcAlong H (φ.comp τ)) id id)
def LocE : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (ιC : Qbar l ≃+* ℂ) (H : HTower ↥K.1) (H' : HTower ℂ) (ι' : H.Γ → H'.Γ)
    (_ : TowerBC (ιC.toRingHom.comp (algebraMap ↥K.1 (Qbar l))) H H' id ι') (θ : H.Γ → Qbar l) (θ' : H'.Γ → ℂ) (a : ℕ),
    (∀ g, θ' (ι' g) = ιC (θ g)) → Nice H → HasOps l H (Qbar l) id → (∀ n, HTCover H id n) → HOcc H' θ' a →
    ∀ (d : ℕ) (ρ : (Qbar l ≃ₐ[↥K.1] Qbar l) → Matrix (Fin d) (Fin d) (Qbar l)), IsMatF H (Qbar l) θ ρ →
      HTOcc (K := K) (fun σ => ρ (IntermediateField.fixingSubgroupEquiv K.1 σ)) a
def LocEOf : Prop := HodgeBC → TraceSplit → CoverOp → LocE
def OccMove : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (a : ℤ),
  (∀ (d₁ d₀ : ℕ) (ρ₁ : ↥(GK K) → Matrix (Fin d₁) (Fin d₁) (Qbar l)) (ρ₀ : ↥(GK K) → Matrix (Fin d₀) (Fin d₀) (Qbar l))
    (A : Matrix (Fin d₀) (Fin d₁) (Qbar l)), Function.Injective A.mulVec → (∀ σ, ρ₀ σ * A = A * ρ₁ σ) → HTOcc ρ₁ a → HTOcc ρ₀ a) ∧
  ∀ (d : ℕ) (ρ₀ ρ : ↥(GK K) → Matrix (Fin d) (Fin d) (Qbar l)) (c : Fin d → ℕ),
    (∀ σ, (ρ₀ σ).BlockTriangular c ∧ ∀ i j, ρ σ i j = if c i = c j then ρ₀ σ i j else 0) → HTOcc ρ₀ a → HTOcc ρ a
def JumpsEx : Prop := ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
  (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
  ∀ (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)
    (d : ℕ) (r : ↥Gw →* GL (Fin d) (Qbar l)), IsCrysAt P Bw r →
    ∀ (τ : E →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' → ∃ J, IsJumpsAt P Bw r τ J
def JumpCore : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (H : HTower E) (θ : H.Γ → Qbar l), Nice H → ∀ (dd : ℕ) (ρ₀ ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin dd) (Qbar l)),
    IsMat l H Ω (Qbar l) θ ρ₀ → IsGr ρ₀ ρ → ∀ w : HeightOneSpectrum (𝓞 E), GoodAt H θ w →
    ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
      IsCrysAt P Bw (ρ.comp (Dec (F := E) A).subtype) →
      ∀ (τ : E →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' →
        ∃ J : Multiset ℤ, IsJumpsAt P Bw (ρ.comp (Dec (F := E) A).subtype) τ J ∧
          ∀ b : ℕ, HOcc (bcAlong H (ι.toRingHom.comp τ)) (fun g => ι (θ g)) b → (b : ℤ) ∈ J
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
end


