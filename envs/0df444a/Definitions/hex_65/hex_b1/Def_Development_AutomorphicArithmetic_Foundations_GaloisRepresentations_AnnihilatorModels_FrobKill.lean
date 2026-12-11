-- Prove2me | Definitions.hex_65.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_FrobKill
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T06:38:12.800242+00:00
-- url     : https://prove2.me/theorems/65b14467-b98f-5440-a527-ba55bc54a8b6
-- title:
--   Frob Kill
-- statement:
--   Definitions and structural lemmas for Frob Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/FrobKill.lean

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_84.hex_38.Thm_GlobalTheory_CompRat_Acts_corr
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_60.hex_08.Thm_GlobalTheory_PolFan_IsFine_smul
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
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
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
attribute [local instance] Ideal.Quotient.field
namespace UpperTheory.Gal.crystallineComparison.Mod
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
def Univ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ) (M : Model b N) {Y : Scheme.{0}} (s : Y ⟶ M.X) (o o' : Obj b N (s ≫ M.s))
    (ψ : o.A ⟶ o'.A) : Prop :=
  ∀ (S : Scheme.{0}) (x : S ⟶ M.X) (o₁ o₁' : Obj b N (x ≫ M.s)) (_ : ObjMap o₁ M.univ x) (ψ₁ : o₁.A ⟶ o₁'.A),
    IsUnit ((p : ℕ) : Γ(S, ⊤)) → IsPIsog c o₁ o₁' ψ₁ → IsTj r w j o₁ o₁' ψ₁ →
    ∃! y : S ⟶ Y, y ≫ s = x ∧ ∃ (m₀ : ObjMap o₁ o y) (m₁ : ObjMap o₁' o' y), m₀.φ ≫ ψ.left = ψ₁.left ≫ m₁.φ
structure TjD (M : Model b N) (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ) : Type 1 where
  Y : Scheme.{0}
  s : Y ⟶ M.X
  t : Y ⟶ M.X
  st : s ≫ M.s = t ≫ M.s
  o : Obj b N (s ≫ M.s)
  o' : Obj b N (s ≫ M.s)
  ms : ObjMap o M.univ s
  mt : ObjMap o' M.univ t
  ψ : o.A ⟶ o'.A
  fin : IsFinite s
  et : Etale (s ∣_ M.X.basicOpen ((p : ℕ) : Γ(M.X, ⊤)))
  isog : IsPIsog c o o' ψ
  tj : IsTj r w j o o' ψ
  univ : Univ r w j c M s o o' ψ
variable {M : Model b N} {r : ℤ} {w : Ideal (𝓞 D.F)} {j c : ℕ}
def TjD.ksP (T : TjD M r w j c) (k : ℕ) : (GlobalTheory.KS.pow T.o.A k).left ⟶ (GlobalTheory.KS.pow M.univ.A k).left :=
  GlobalTheory.KS.powMap T.s T.ms.φ T.ms.cart.1.w k
def TjD.ksR (T : TjD M r w j c) (k : ℕ) : (GlobalTheory.KS.pow T.o.A k).left ⟶ (GlobalTheory.KS.pow M.univ.A k).left :=
  (Limits.Pi.map fun _ : Fin k => T.ψ).left ≫ GlobalTheory.KS.powMap T.t T.mt.φ T.mt.cart.1.w k
structure KSOK (T : TjD M r w j c) (k d : ℕ) : Prop where
  fin : IsFinite (T.ksP k)
  et : Etale (T.ksP k ∣_ (GlobalTheory.KS.pow M.univ.A k).left.basicOpen ((p : ℕ) : Γ((GlobalTheory.KS.pow M.univ.A k).left, ⊤)))
  deg : ∀ (K : Type) [Field K] [IsAlgClosed K], (p : K) ≠ 0 → ∀ y : Spec (CommRingCat.of K) ⟶ (GlobalTheory.KS.pow M.univ.A k).left,
    Nat.card {z : Spec (CommRingCat.of K) ⟶ (GlobalTheory.KS.pow T.o.A k).left // z ≫ T.ksP k = y} = d
def KSOK.corr {T : TjD M r w j c} {k d : ℕ} (h : KSOK T k d) : Corr p (GlobalTheory.KS.pow M.univ.A k).left :=
  ⟨(GlobalTheory.KS.pow T.o.A k).left, T.ksP k, T.ksR k, d, h.fin, h.et, h.deg⟩
def TjD.img (T : TjD M r w j c) {X : Scheme.{0}} (z : X ⟶ T.Y) (a : X ⟶ M.univ.A.left) (h : a ≫ M.univ.A.hom = z ≫ T.s) :
    X ⟶ M.univ.A.left := T.ms.cart.1.lift a z h ≫ T.ψ.left ≫ T.mt.φ
structure Pulled (T : TjD M r w j c) {S : Scheme.{0}} {x : S ⟶ M.X} {σ : S ⟶ Sp R} {o₁ : Obj b N σ} (m₁ : ObjMap o₁ M.univ x)
    (y : S ⟶ T.Y) : Type 1 where
  o' : Obj b N σ
  ψ : o₁.A ⟶ o'.A
  m₀ : ObjMap o₁ T.o y
  m' : ObjMap o' T.o' y
  sq : m₀.φ ≫ T.ψ.left = ψ.left ≫ m'.φ
  tri : m₀.φ ≫ T.ms.φ = m₁.φ
  isog : IsPIsog c o₁ o' ψ
  tj : IsTj r w j o₁ o' ψ
def UKer (r : ℤ) {S : Scheme.{0}} {s : S ⟶ Sp R} (o : Obj b N s) {A' : Over S} [GrpObj A'] (ψ : o.A ⟶ A') (T : Over S)
    (g : T ⟶ o.A) : Prop := g ≫ ψ = 1 ∧ ∃ e : ℕ, KilledBy o (uIdeal D r ^ e) g
structure WMod {S : Scheme.{0}} {s : S ⟶ Sp R} (o : Obj b N s) (w : Ideal (𝓞 D.F)) (T : Over S) : Type 1 where
  H : Type
  [grp : AddCommGroup H]
  [md : Module (𝓞 D.F ⧸ w) H]
  pt : H → (T ⟶ o.A)
  inj : Function.Injective pt
  range : ∀ g, (∃ h, pt h = g) ↔ KilledBy o w g
  add : ∀ x y, pt (x + y) = pt x * pt y
  smul : ∀ (a : 𝓞 D.F) x, pt (Ideal.Quotient.mk w a • x) = pt x ≫ o.act.act (algebraMap (𝓞 D.F) D.O a)
attribute [instance] WMod.grp WMod.md
end
structure Std {p : ℕ} [Fact p.Prime] {D : Datum p} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) : Prop where
  pmem : (p : O) ∈ IsLocalRing.maximalIdeal O
  card : Nat.card (IsLocalRing.ResidueField O) = p ^ f
  three : 3 ≤ N
  cop : N.Coprime p
  m1 : D.m = 1
  a1 : D.a = 1
  ule : uIdeal D r ≤ w
  norm : Ideal.absNorm w = p ^ f
  tw : ∀ i, ∀ x ∈ w, b.t i x ∈ IsLocalRing.maximalIdeal O
abbrev algPt (V B : Type) [CommRing V] [CommRing B] [Algebra V B] : Over (Sp V) := Over.mk (spMap (algebraMap V B))
def RepFF {S : Scheme.{0}} (A : Over S) (P : ∀ T : Over S, (T ⟶ A) → Prop) : Prop :=
  ∃ (K : Over S) (i : K ⟶ A), Mono i ∧ IsFinite K.hom ∧ Flat K.hom ∧ ∀ (T : Over S) (g : T ⟶ A), InSub i g ↔ P T g
def RepAlg {V : Type} [CommRing V] (A : Over (Sp V)) (P : ∀ T : Over (Sp V), (T ⟶ A) → Prop) (d : ℕ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra V B), Module.Finite V B ∧ Module.Free V B ∧ Module.finrank V B = d ∧
    ∃ i : algPt V B ⟶ A, Mono i ∧ ∀ (T : Over (Sp V)) (g : T ⟶ A), InSub i g ↔ P T g
def IsSub {S : Scheme.{0}} (A : Over S) [GrpObj A] (P : ∀ T : Over S, (T ⟶ A) → Prop) : Prop :=
  ∀ T : Over S, P T 1 ∧ ∀ g h : T ⟶ A, P T g → P T h → P T (g * h⁻¹)
def Inf {κ Λ : Type} [Field κ] [CommRing Λ] [Algebra κ Λ] (ε : Λ →ₐ[κ] κ) {A : Over (Sp κ)} [GrpObj A] (g : algPt κ Λ ⟶ A) : Prop :=
  spMap ε.toRingHom ≫ g.left = (1 : 𝟙_ (Over (Sp κ)) ⟶ A).left
def FrobKill (p f : ℕ) (hp : p.Prime) {S : Scheme.{0}} {A T : Over S} [GrpObj A] (g : T ⟶ A) : Prop :=
  ∀ h : (p : Γ(T.left, ⊤)) = 0,
    GlobalTheory.SS.FrobField.absFrob T.left p f hp h ≫ g.left = GlobalTheory.SS.FrobField.absFrob T.left p f hp h ≫ (1 : T ⟶ A).left
def TanLe {κ : Type} [Field κ] (A : Over (Sp κ)) [GrpObj A] (P : ∀ T : Over (Sp κ), (T ⟶ A) → Prop) : Prop :=
  ∃ v₀ : algPt κ (DualNumber κ) ⟶ A, P _ v₀ ∧ Inf (TrivSqZeroExt.fstHom κ κ κ) v₀ ∧ ∀ v : algPt κ (DualNumber κ) ⟶ A, P _ v →
    Inf (TrivSqZeroExt.fstHom κ κ κ) v → ∃ c : κ, v.left = spMap (epsScale c) ≫ v₀.left
def EsNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → (p : R) ∈ IsLocalRing.maximalIdeal R → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ), w.IsMaximal → uIdeal D r ≤ w → j ≤ D.n → (∃ e : ℕ, c = p ^ e ∧ (0 < j → 0 < e)) → D.m = 1 → ∀ M : Model b N, ∃ (Y : Scheme.{0}) (s t : Y ⟶ M.X) (o o' : Obj b N (s ≫ M.s)) (_ : ObjMap o M.univ s) (_ : ObjMap o' M.univ t) (ψ : o.A ⟶ o'.A), s ≫ M.s = t ≫ M.s ∧ IsFinite s ∧ IsFinite t ∧ (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧ Flat (s ≫ M.s) ∧ IsPIsog c o o' ψ ∧ IsTj r w j o o' ψ ∧ Univ r w j c M s o o' ψ
def EsGen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → (p : R) ∈ IsLocalRing.maximalIdeal R → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ), w.IsMaximal → uIdeal D r ≤ w → j ≤ D.n → (∃ e : ℕ, c = p ^ e ∧ (0 < j → 0 < e)) → D.m = 1 → ∀ M : Model b N, ∃ (Y₀ : Scheme.{0}) (s₀ t₀ : Y₀ ⟶ M.X) (gs gt : Y₀ ⟶ (M.X.basicOpen ((p : ℕ) : Γ(M.X, ⊤))).toScheme) (o₀ o₀' : Obj b N (s₀ ≫ M.s)) (_ : ObjMap o₀ M.univ s₀) (_ : ObjMap o₀' M.univ t₀) (ψ₀ : o₀.A ⟶ o₀'.A), s₀ ≫ M.s = t₀ ≫ M.s ∧ gs ≫ (M.X.basicOpen ((p : ℕ) : Γ(M.X, ⊤))).ι = s₀ ∧ gt ≫ (M.X.basicOpen ((p : ℕ) : Γ(M.X, ⊤))).ι = t₀ ∧ IsFinite gs ∧ Etale gs ∧ IsFinite gt ∧ Etale gt ∧ IsPIsog c o₀ o₀' ψ₀ ∧ IsTj r w j o₀ o₀' ψ₀ ∧ Univ r w j c M s₀ o₀ o₀' ψ₀
def OrdGen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → (p : R) ∈ IsLocalRing.maximalIdeal R → D.m = 1 → ∀ (i : Fin D.a) (w : Ideal (𝓞 D.F)), (IsLocalRing.maximalIdeal R).comap (b.t i) = w → ∀ (M : Model b N) (z : M.X), M.s.base z = IsLocalRing.closedPoint R → (∀ z' : M.X, M.s.base z' = IsLocalRing.closedPoint R → z' ⤳ z → z' = z) → ∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ M.X), (∀ q, y.base q = z) → IsWOrd M.univ w y
def QuotObj : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → D.m = 1 → ∀ (r : ℤ) (w : Ideal (𝓞 D.F)) (j c : ℕ), w.IsMaximal → uIdeal D r ≤ w → j ≤ D.n → (∃ e : ℕ, c = p ^ e ∧ (0 < j → 0 < e)) → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp R), IsUnit ((p : ℕ) : Γ(S, ⊤)) → ∀ (o : Obj b N s) (K : Over S) [GrpObj K] (i : K ⟶ o.A), IsMonHom i → Mono i → IsFinite K.hom → Etale K.hom → (∀ (T : Over S) (x : T ⟶ o.A), InSub i x → KilledBy o w x) → (∀ a : D.O, ∃ g : K ⟶ K, g ≫ i = i ≫ o.act.act a) → IsIsogDeg (toUnit K) (Ideal.absNorm w ^ j) → ∃ (o' : Obj b N s) (ψ : o.A ⟶ o'.A), IsPIsog c o o' ψ ∧ IsTj r w j o o' ψ ∧ ∀ (T : Over S) (x : T ⟶ o.A), (x ≫ ψ = 1 ∧ ∃ e : ℕ, KilledBy o (uIdeal D r ^ e) x) ↔ InSub i x
def TjEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N) (j : ℕ), j ≤ D.n →
    Nonempty (TjD M r w j (p ^ (f * j)))
def EW : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (f : ℕ)
    (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N)
    (T : ∀ j : Fin (D.n + 1), TjD M r w j (p ^ (f * j)))
    (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] [IsAlgClosed (IsLocalRing.ResidueField V)],
    (p : V) ≠ 0 → ∀ x : Sp V ⟶ M.X, M.s (x (IsLocalRing.closedPoint V)) = IsLocalRing.closedPoint O → IsWOrd M.univ w (resPt V ≫ x) →
    ∀ φ : IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField V, (∀ a, φ a = a ^ p ^ f) →
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module (𝓞 D.F ⧸ w) H) (_ : Module.Finite (𝓞 D.F ⧸ w) H) (C : Submodule (𝓞 D.F ⧸ w) H)
      (e : ∀ j, {z : Sp V ⟶ (T j).Y // z ≫ (T j).s = x} ≃ Gr (𝓞 D.F ⧸ w) H j),
      Module.finrank (𝓞 D.F ⧸ w) H = D.n ∧ Module.finrank (𝓞 D.F ⧸ w) C = 1 ∧
      (∀ j z z', ¬ C ≤ (e j z).1 → ¬ C ≤ (e j z').1 → (e j z).1.map C.mkQ = (e j z').1.map C.mkQ →
        resPt V ≫ z.1 ≫ (T j).t = resPt V ≫ z'.1 ≫ (T j).t ∧
          ∀ a h h', (T j).img (resPt V ≫ z.1) a h = (T j).img (resPt V ≫ z'.1) a h') ∧
      ∀ (j j' : Fin (D.n + 1)) z z', (j : ℕ) = j' + 1 → C ≤ (e j z).1 → ¬ C ≤ (e j' z').1 → (e j z).1.map C.mkQ = (e j' z').1.map C.mkQ →
        resPt V ≫ z.1 ≫ (T j).t = spMap φ ≫ resPt V ≫ z'.1 ≫ (T j').t ∧
          ∀ a h h', (T j).img (resPt V ≫ z.1) a h = spMap φ ≫ (T j').img (resPt V ≫ z'.1) a h'
def OrdKS : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (ϖ : O),
    Irreducible ϖ → ∀ (f : ℕ) (b : Base D O) (N : ℕ) (r : ℤ) (w : Ideal (𝓞 D.F)) [w.IsMaximal], Std f b N r w → ∀ (M : Model b N)
    (T : ∀ j : Fin (D.n + 1), TjD M r w j (p ^ (f * j))) (k : ℕ),
    ∃ (d : Fin (D.n + 1) → ℕ) (h : ∀ j, KSOK (T j) k (d j)),
      (∀ j, (h j).corr.r ≫ (GlobalTheory.KS.pow M.univ.A k).hom ≫ M.s = (h j).corr.p ≫ (GlobalTheory.KS.pow M.univ.A k).hom ≫ M.s) ∧
      OrdPt p (p ^ f) D.n (fn ((GlobalTheory.KS.pow M.univ.A k).hom ≫ M.s) ϖ) fun j => (h j).corr
end UpperTheory.Gal.crystallineComparison.Mod


