-- Prove2me | Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:54:56.549122+00:00
-- url     : https://prove2.me/theorems/792dbd0c-5286-5b6c-811a-5c68fcd6bf51
-- title:
--   Bilinear Statement With Descent Hypotheses
-- statement:
--   Definitions and structural lemmas for Bilinear Statement With Descent Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_26.hex_94.Thm_GlobalTheory_CatCoh_CoefMap_restrict_pull1_injective_of_sep_glue
import Theorems.hex_79.hex_d4.Thm_GlobalTheory_CatCoh_Desc_Basis_oneCocycle_vanishing_comma_of_basis
import Theorems.hex_d5.hex_e3.Thm_GlobalTheory_CatCoh_Desc_glue_comma_of_basis
import Theorems.hex_fa.hex_b9.Thm_GlobalTheory_CatCoh_pull1_restrict_surjective_of_comma
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4a.hex_de.Thm_GlobalTheory_CechDR_hasLoc_OAff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_02.hex_55.Thm_GlobalTheory_ZM_SegreCoord_le_fst
import Theorems.hex_d3.hex_43.Thm_GlobalTheory_ZM_SegreCoord_le_snd
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_sep_of_factoring_cover
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.GroupLaw
section Bas
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Sp R) {C : Type} [Category.{0} C]
def Bas (G : C ⥤ AffOp X) : Prop :=
  (∀ T : AffOp X, ∃ (n : ℕ) (b : Fin n → (OAff s).obj T),
      Ideal.span (Set.range b) = ⊤ ∧ ∀ (i : Fin n) (S : AffOp X) (u : T ⟶ S),
        IsUnit (mp (OAff s) u (b i)) →
          ∃ (t : C) (v : T ⟶ G.obj t) (w : G.obj t ⟶ S), v ≫ w = u) ∧
    ∀ (t₁ t₂ : C) (S : AffOp X), (G.obj t₁ ⟶ S) → (G.obj t₂ ⟶ S) →
      ∃ (n : ℕ) (b : Fin n → (OAff s).obj S), Ideal.span (Set.range b) = ⊤ ∧
        ∀ (i : Fin n) (S' : AffOp X) (u : S ⟶ S'), IsUnit (mp (OAff s) u (b i)) →
          ∃ t₃, Nonempty (t₁ ⟶ t₃) ∧ Nonempty (t₂ ⟶ t₃) ∧ Nonempty (G.obj t₃ ⟶ S')
variable {s} {G : C ⥤ AffOp X}
theorem Bas.pull1 [Quiver.IsThin C] (h : Bas s G) :
    Function.Bijective (CoefMap.restrict (OAff s) G).pull1 := by
  have H := _root_.GlobalTheory.CechDR.hasLoc_OAff s
  have hs := _root_.GlobalTheory.sep_of_factoring_cover (OAff s) G H h.1
  have hg := _root_.GlobalTheory.CatCoh.Desc.glue_comma_of_basis (OAff s) G H h.1 h.2
  have hv := _root_.GlobalTheory.CatCoh.Desc.Basis.oneCocycle_vanishing_comma_of_basis (OAff s) G H h.1 h.2
  exact ⟨_root_.GlobalTheory.CatCoh.CoefMap.restrict_pull1_injective_of_sep_glue _ _ hs hg,
    _root_.GlobalTheory.CatCoh.pull1_restrict_surjective_of_comma _ _ hs hg hv⟩
end Bas
section Fam
variable {X Y : Scheme.{0}} {J : Type} (φ : J → (Y ⟶ X))
abbrev Fam : Type :=
  {q : Y.affineOpens × (J → X.affineOpens) // ∀ i, q.1.1 ≤ φ i ⁻¹ᵁ (q.2 i).1}
variable {φ}
theorem Fam.le_fst {p q : Fam φ} (h : p ≤ q) : p.1.1 ≤ q.1.1 :=
  (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).1
theorem Fam.le_snd {p q : Fam φ} (h : p ≤ q) (i : J) : p.1.2 i ≤ q.1.2 i :=
  (Prod.le_def.1 (Subtype.coe_le_coe.2 h)).2 i
def Fam.pr (q : Fam φ) (i : J) : Pair (φ i) := ⟨(q.1.1, q.1.2 i), q.2 i⟩
variable (φ)
def famFst : (Fam φ)ᵒᵖ ⥤ AffOp Y :=
  (Monotone.functor (f := fun p : Fam φ ↦ p.1.1) fun _ _ h ↦ Fam.le_fst h).op
def famPair (i : J) : (Fam φ)ᵒᵖ ⥤ (Pair (φ i))ᵒᵖ :=
  (Monotone.functor (f := fun p : Fam φ ↦ p.pr i) fun _ _ h ↦
    Subtype.coe_le_coe.1 (Prod.le_def.2 ⟨Fam.le_fst h, Fam.le_snd h i⟩)).op
variable {φ}
variable {R : Type} [CommRing R] {s : X ⟶ Sp R} {t : Y ⟶ Sp R}
def famPull (h : ∀ i, φ i ≫ s = t ≫ spMap (RingHom.id R)) (i : J) :
    CoefMap (RingHom.id R) (OAff s) (famFst φ ⋙ OAff t) where
  G := famPair φ i ⋙ pairSnd (φ i)
  α T := (pairPull (h i)).α ((famPair φ i).obj T)
  naturality a b := (pairPull (h i)).naturality ((famPair φ i).map a) b
  smul T := (pairPull (h i)).smul ((famPair φ i).obj T)
def famRes (t : Y ⟶ Sp R) (i : J) : CoefMap (RingHom.id R) (OPair (φ i) t) (famFst φ ⋙ OAff t) where
  G := famPair φ i
  α _ := RingHom.id _
  naturality _ _ := rfl
  smul _ _ _ := rfl
variable (h : ∀ i, φ i ≫ s = t ≫ spMap (RingHom.id R))
end Fam
section Comp
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {X X' X'' : Scheme.{0}}
  {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {σ : R →+* R'} {τ : R' →+* R''}
  {φ : X' ⟶ X} {ψ : X'' ⟶ X'}
end Comp
section Base
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Sp R) [IsIso s]
omit [IsIso s] in
theorem base_affine (s : X ⟶ Sp R) [IsIso s] : IsAffine X := IsAffine.of_isIso s
def topAff : AffOp X :=
  haveI := base_affine s
  op ⟨⊤, isAffineOpen_top X⟩
def topInitial : Limits.IsInitial (topAff s) :=
  Limits.IsInitial.ofUniqueHom (fun U ↦ (homOfLE (show U.unop ≤ (topAff s).unop from
    le_top (a := U.unop.1))).op) fun _ _ ↦ Subsingleton.elim _ _
end Base
section Over
variable {R : Type} [CommRing R]
abbrev PO {Y Z : Over (Sp R)} (f : Y ⟶ Z) : HO1 Z.hom →ₗ[R] HO1 Y.hom := pullHO1 (wOver f)
abbrev PF {Y Z : Over (Sp R)} (f : Y ⟶ Z) : GlobForm Z.hom →ₗ[R] GlobForm Y.hom := pullForm (wOver f)
abbrev PH {Y Z : Over (Sp R)} (f : Y ⟶ Z) : HH1 Z.hom →ₗ[R] HH1 Y.hom := pullHH1 (wOver f)
variable {Y Z W : Over (Sp R)}
instance : IsIso (𝟙_ (Over (Sp R))).hom := inferInstanceAs (IsIso (𝟙 (Sp R)))
end Over
section Abstract
variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (a b : M →ₗ[R] N) (u v : N →ₗ[R] M)
end Abstract
section Main
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
abbrev ax₁ : A ⟶ A ⊗ A := lift (𝟙 A) 1
abbrev ax₂ : A ⟶ A ⊗ A := lift 1 (𝟙 A)
variable {A}
end Main
end GlobalTheory.CompanionTheory.GroupLaw


