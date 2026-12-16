-- Prove2me | Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:03:35.352307+00:00
-- url     : https://prove2.me/theorems/59ec2561-d72b-574f-baa9-29873cfdde38
-- title:
--   Per Val Ne Zero
-- statement:
--   Definitions and structural lemmas for Per Val Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PerValNeZero.lean

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam.Pad
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Hor
section Lin
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
def horVal (K : Matrix (m ⊕ n) m ℂ) (C : Matrix n (m ⊕ n) ℂ) : ℂ :=
  (Matrix.fromRows (Classical.epsilon fun R : Matrix m (m ⊕ n) ℂ => R * K = 1) C).det
variable {K : Matrix (m ⊕ n) m ℂ} {C : Matrix n (m ⊕ n) ℂ} {R : Matrix m (m ⊕ n) ℂ} {S : Matrix (m ⊕ n) n ℂ}
end Lin
section Hol
def HolTan {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Scheme.{0}} (B : Set V)
    (v : V → (Sp (DualNumber ℂ) ⟶ X)) : Prop :=
  ∀ (U : X.Opens) (f : Γ(X, U)), DifferentiableOn ℂ
    (fun b => (ReciprocityTheory.ChartRestriction.G.Geo.Tor.valR (A := DualNumber ℂ) (v b) U f).snd) {b ∈ B | ⊤ ≤ v b ⁻¹ᵁ U}
def HolAlong {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} (N : Set (CxPts p σ))
    (φ : CxPts p σ → ℂ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (B : Set V) (x : V → CxPts p σ),
    IsOpen B → IsHolTo B (fun b => (x b).1) → Set.MapsTo x B N → DifferentiableOn ℂ (fun b => φ (x b)) B
def logDom (n a : ℕ) : Set (Fin n → ℂ) := {s | ∀ k : Fin n, if (k : ℕ) < a then (s k).re < 0 else ‖s k‖ < 1}
def logExp (a : ℕ) {n : ℕ} (s : Fin n → ℂ) : Fin n → ℂ := fun k => if (k : ℕ) < a then Complex.exp (s k) else s k
end Hol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
section Lattice
scoped instance decEqLetter : DecidableEq (Letter Dw) := Classical.decEq _
abbrev Idx (Dw : Datum H) (τ : E →+* ℂ) : Type := Fin (Dw.mult (conjEmb τ)) ⊕ Fin (Dw.mult τ)
def IsPerBasis (Di : Datum H) {J : Type} [Fintype J] [DecidableEq J] (x : J → Di.La) (hm : Matrix J J E) : Prop :=
  LinearIndependent (𝓞 E) x ∧ (∀ v, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Submodule.span (𝓞 E) (Set.range x)) ∧
    (∀ (a : 𝓞 E) k k', ((Di.EF (a • x k) (x k') : ℤ) : ℚ) = Algebra.trace ℚ E ((a : E) * hm k k')) ∧ hm.det ≠ 0
def IsIsom (Di : Datum H) (gm : Di.La ≃ₗ[𝓞 E] Di.La) : Prop := ∀ a b, Di.EF (gm a) (gm b) = Di.EF a b
def IsLev (l : Level H) (Di : Datum H) (gm : Di.La ≃ₗ[𝓞 E] Di.La) : Prop :=
  ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Di.La), ∃ e, gm a = a + l.M • e
variable {Di : Datum H}
def perMat {J : Type} (x : J → Di.La) (Q : Di.La →+ (Letter Dw → ℂ)) (ρ : E →+* ℂ) : Matrix (Fin (Dw.mult ρ)) J ℂ :=
  Matrix.of fun i k => Q (x k) ⟨ρ, i⟩
variable (c : Coeff l) (σ : c.F →+* ℂ) (τ : E →+* ℂ) (x : Idx Dw τ → Di.La) (hm : Matrix (Idx Dw τ) (Idx Dw τ) E)
def kerMat (Q : Di.La →+ (Letter Dw → ℂ)) : Matrix (Idx Dw τ) (Fin (Dw.mult (conjEmb τ))) ℂ :=
  ((hm.map (Formalism.L2.PjFree.relab c σ τ))ᵀ)⁻¹ * (perMat x Q (conjEmb τ))ᵀ
def perVal (Q : Di.La →+ (Letter Dw → ℂ)) : ℂ := horVal (kerMat c σ τ x hm Q) (perMat x Q τ)
def GoodPer (Q : Di.La →+ (Letter Dw → ℂ)) : Prop :=
  (∀ (a : 𝓞 E) v (z : Letter Dw), Q (a • v) z = Formalism.L2.PjFree.relab c σ z.1 (a : E) * Q v z) ∧
    perMat x Q τ * kerMat c σ τ x hm Q = 0 ∧
    (∃ R : Matrix (Fin (Dw.mult (conjEmb τ))) (Idx Dw τ) ℂ, R * kerMat c σ τ x hm Q = 1) ∧
    ∃ S : Matrix (Idx Dw τ) (Fin (Dw.mult τ)) ℂ, perMat x Q τ * S = 1
variable {c σ τ x hm}
end Lattice
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β) (σ : c.F →+* ℂ)
abbrev CxFr : Type := Σ x : CxPts (genStr Z) σ, EigFrame Z σ (x.1 ≫ genι Z)
variable {Z σ}
def Inner (x : CxPts (genStr Z) σ) : Prop := x.1 (IsLocalRing.closedPoint ℂ) ∉ genBd Z
def Chg (a a' : CxFr Z σ) (ρ : E →+* ℂ) (M : Matrix (Fin (Dw.mult ρ)) (Fin (Dw.mult ρ)) ℂ) : Prop :=
  a.1 = a'.1 ∧ ∀ i, IsCombAtG Z.t (a'.1.1 ≫ genι Z) (a.2.v ρ) (M i) (a'.2.v ρ i)
def HolFam {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (B : Set V) (a : V → CxFr Z σ) : Prop :=
  IsHolTo B (fun b => (a b).1.1) ∧ ∀ ρ i, HolTan B fun b => (a b).2.v ρ i
def Dirs {g : ℕ} (a : CxFr Z σ) (e : (Fin g → ℂ) → (Sp ℂ ⟶ Z.t.G.left)) (W : Letter Dw → Fin g → ℂ) : Prop :=
  ∀ z : Letter Dw, IsDerivAt0 e (W z) (a.2.v z.1 z.2)
abbrev Fam (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) {g : ℕ} (e : Fin g ≃ Letter Dw) : Type 1 :=
  FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) fun j => Formalism.L2.PjFree.relab c σ (e j).1
def Per {g : ℕ} {e : Fin g ≃ Letter Dw} (Fu : Fam Xo c σ e) (a : CxFr Z σ) (i : Fin Fu.n)
    (Q : (Fu.Di i).La →+ (Letter Dw → ℂ)) : Prop :=
  ∃ (P : (Fu.Di i).La →+ (Fin g → ℂ)) (W : Letter Dw → Fin g → ℂ) (y : Sp ℂ ⟶ Xo.XF c),
    IsPeriod (Fu.Di i) (fun j => Formalism.L2.PjFree.relab c σ (e j).1) P ∧ y ≫ pullback.fst _ _ = Fu.u i P ∧
    y ≫ Z.jQ = a.1.1 ∧
    (∀ z : Letter Dw, ∃ v₀ : Sp (DualNumber ℂ) ⟶ Z.oF.t.G.left,
      v₀ ≫ Z.oF.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ y ∧ v₀ ≫ Z.m.φ = a.2.v z.1 z.2 ∧
      IsDerivAt0 (fun w => (Fu.ex i P w).left) (W z) (v₀ ≫ Z.m0.toSABMap.φ)) ∧
    ∀ v, P v = ∑ z, Q v z • W z
open Classical in

def horOf {g : ℕ} {e : Fin g ≃ Letter Dw} (Fu : Fam Xo c σ e) (τ : E →+* ℂ) (x : ∀ i, Idx Dw τ → (Fu.Di i).La)
    (hm : Fin Fu.n → Matrix (Idx Dw τ) (Idx Dw τ) E) (a : CxFr Z σ) : ℂ :=
  if h : ∃ iQ : Σ i : Fin Fu.n, (Fu.Di i).La →+ (Letter Dw → ℂ), Per Fu a iQ.1 iQ.2 then
    perVal c σ τ (x h.choose.1) (hm h.choose.1) h.choose.2 else 0
def LogGrowth (h : CxFr Z σ → ℂ) : Prop :=
  ∀ x₀ : CxPts (genStr Z) σ, ∃ (N : Set (CxPts (genStr Z) σ)) (φ : CxPts (genStr Z) σ → ℂ), IsOpen N ∧ x₀ ∈ N ∧
    HolAlong N φ ∧ (∀ x ∈ N, φ x ≠ 0 ↔ Inner x) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (B : Set V) (a : V → CxFr Z σ),
      IsOpen B → HolFam B a → (∀ b ∈ B, (a b).1 ∈ N) → ∀ b₀ ∈ B, ∃ (C : ℝ) (k : ℕ), ∀ᶠ b in 𝓝 b₀, Inner (a b).1 →
        ‖h (a b)‖ ≤ C * (1 + |Real.log ‖φ (a b).1‖|) ^ k ∧ ‖(h (a b))⁻¹‖ ≤ C * (1 + |Real.log ‖φ (a b).1‖|) ^ k
def HorFn (τ : E →+* ℂ) (h : CxFr Z σ → ℂ) : Prop :=
  (∀ a, Inner a.1 → h a ≠ 0) ∧
  (∀ a a' M N, Inner a.1 → Chg a a' τ M → Chg a a' (conjEmb τ) N → h a' * M.det = h a * N.det) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (B : Set V) (a : V → CxFr Z σ),
    IsOpen B → HolFam B a → (∀ b ∈ B, Inner (a b).1) → DifferentiableOn ℂ (fun b => h (a b)) B) ∧
  LogGrowth h
abbrev ExpMaps (Z : Model Xo c β) (σ : c.F →+* ℂ) (g : ℕ) : Type :=
  ∀ x : CxPts (genStr Z) σ, (Fin g → ℂ) → (Over.mk (x.1 ≫ genι Z) ⟶ Z.t.G)
def IsExpChart {n g : ℕ} (e : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)) (ex : ExpMaps Z σ g) : Prop :=
  e.target = Metric.ball 0 1 ∧ (∀ k, HolAlong e.source fun x => e x k) ∧ IsHolTo e.target (fun z => (e.symm z).1) ∧
  (∀ x ∈ e.source, ∀ v w, ex x (v + w) = ex x v * ex x w) ∧
  IsHolTo (e.target ×ˢ (Set.univ : Set (Fin g → ℂ))) (fun zw => (ex (e.symm zw.1) zw.2).left) ∧
  ∀ x ∈ e.source, (∀ w, ∃! v, IsTanAtG Z.t (x.1 ≫ genι Z) v ∧ IsDerivAt0 (fun u => (ex x u).left) w v) ∧
    ∀ v, IsTanAtG Z.t (x.1 ≫ genι Z) v → ∃! w, IsDerivAt0 (fun u => (ex x u).left) w v
def IsLogChart {n g r : ℕ} (a : ℕ) (e : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)) (ex : ExpMaps Z σ g)
    (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) : Prop :=
  IsExpChart e ex ∧ (∀ x ∈ e.source, Inner x ↔ ∀ k : Fin n, (k : ℕ) < a → e x k ≠ 0) ∧
  ContinuousOn lam (logDom n a) ∧
  (∀ s ∈ logDom n a, LinearIndependent ℤ (lam s) ∧
    (∀ w, ex (e.symm (logExp a s)) w = 1 ↔ ∃ m : Fin r → ℤ, w = ∑ j, m j • lam s j) ∧
    ∀ j, ∑ m, ρ j m • lam s m = Pi.single j 1) ∧
  ∃ (C : ℝ) (k : ℕ), ∀ s ∈ logDom n a, ‖logExp a s‖ ≤ 1 / 2 → (∀ j : Fin n, (j : ℕ) < a → |(s j).im| ≤ Real.pi) →
    ‖lam s‖ ≤ C * (1 + ‖s‖) ^ k
end GlobalTheory.ShFam.Hor


