-- Prove2me | Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostUnitAddConjEqOne
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostUnitAddConjEqOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:03:15.90458+00:00
-- url     : https://prove2.me/theorems/48370be2-fdc0-51b3-8a48-cb0d4208bc3f
-- title:
--   Cm Host Unit Add Conj Eq One
-- statement:
--   Definitions and structural lemmas for Cm Host Unit Add Conj Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmHostUnitAddConjEqOne.lean

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d3.hex_92.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueTransUnit
import Definitions.hex_22.hex_23.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InjectiveOfFlatLocal
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_81.Thm_Formalism_MainNotions_BoundaryLocalData_one_sub_halfSqrt_eq_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_03.hex_ee.Thm_GlobalTheory_ConvFE_noeth
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_LocM_Bdy_IsReading_pos
import Theorems.hex_99.hex_dc.Thm_GlobalTheory_LocM_Bdy_IsReading_pos_max
import Theorems.hex_c9.hex_bb.Thm_GlobalTheory_LocM_Bdy_coef_spec
import Theorems.hex_fa.hex_e4.Thm_GlobalTheory_LocM_Bdy_existsUnique_transUnit
import Theorems.hex_c1.hex_68.Thm_GlobalTheory_LocM_Bdy_exists_reading
import Theorems.hex_92.hex_36.Thm_GlobalTheory_LocM_Bdy_expand_bijective
import Theorems.hex_8b.hex_b2.Thm_GlobalTheory_LocM_Bdy_nonempty_bdat
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ac.hex_84.Thm_GlobalTheory_PelPrim_cmHostUnit_add_conj_eq_one
import Theorems.hex_1e.hex_11.Thm_GlobalTheory_PelTangent_cmHostUnit_add_conj_eq_one
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_8e.hex_8a.Thm_GlobalTheory_QuadDeriv_add_left
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_SemiAbelianTripleChecks_cmHostUnit_add_conj_eq_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c0.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_complete
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam GlobalTheory.FieldBaseChange GlobalTheory.ConstFam
namespace GlobalTheory.LocM
namespace Bdy
section Reg
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (U : Unif (maximalIdeal R) D A G) (hR : AdmBase R (maximalIdeal R)) [GeometricallyConnected G.hom]
theorem exists_coef_zero (x : FractionRing R) : ∃ s, coef U hR s 0 = x := by
  obtain ⟨Φ, hΦ, -⟩ := FamFree.exists_fam_single (F := FractionRing R) GlobalTheory.globalFns_holds D.tau_bimult le_rfl 0
    (x • secGenK D 0)
  obtain ⟨s, rfl⟩ := (expand_bijective U hR).2 Φ
  exact ⟨s, smul_left_injective _ (secGenK_ne D 0) ((coef_spec U hR s 0).symm.trans hΦ)⟩
end Reg
namespace BDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t₀ : SAB H X} {x : X} (B : BDat t₀ x)
abbrev Ylat : Type := B.U.D.toPre.X
def chX : Type := B.Ylat
instance : AddCommGroup B.chX := inferInstanceAs (AddCommGroup B.Ylat)
instance : Module (𝓞 E) B.chX := Module.compHom B.Ylat (H.bar : 𝓞 E →+* 𝓞 E)
def phi : B.Ylat ≃+ B.chX := AddEquiv.refl _
def tau : B.Ylat → B.Ylat → (FractionRing B.R)ˣ :=
  letI := H.starRing
  (exists_reading B.U.D B.U.oD).choose
theorem tau_spec : letI := H.starRing; IsReading B.U.D (𝓞 E) B.tau :=
  letI := H.starRing
  (exists_reading B.U.D B.U.oD).choose_spec
theorem adm : AdmBase B.R (maximalIdeal B.R) := ⟨B.noeth, B.dom, B.normal, B.complete⟩
instance : GeometricallyConnected B.t.G.hom := B.t.semi.geomConnected
def fc : SecGK B.U.U →ₗ[FractionRing B.R] (B.chX → FractionRing B.R) := coef B.U.U B.adm
def trU {w : 𝓞 E} (hw : w + H.bar w = 1) (a : B.Ylat) (χ : B.chX) : B.Rˣ :=
  letI := H.starRing
  (existsUnique_transUnit B.U.oD B.tau_spec hw a χ).choose
end BDat
end Bdy
open Bdy
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
theorem bar_eq_of_conj (A : Amb D) {c c' : 𝓞 D.host.E} (hc : (c' : D.host.E) = D.host.conj (c : D.host.E)) :
    c' = A.H.bar c := by
  apply RingOfIntegers.ext
  rw [hc, A.H.bar_eq]
  apply D.host.φ₀.injective
  rw [NumberField.IsCMField.complexEmbedding_complexConj, Formalism.HC.HostAx.conjE_apply]
theorem cmHostUnit_add_conj_eq_one (A : Amb D) : w0 D + A.H.bar (w0 D) = 1 := by
  rw [← bar_eq_of_conj A (one_sub_halfSqrt_eq_conj D), add_sub_cancel]
namespace At
variable (ct : At S κ p)
def BPt : Type :=
  {x : ct.Xm.X // IsClosed ({x} : Set ct.Xm.X) ∧ ¬ ct.Xm.abP x ∧ IsDomain (Cpl ct.Xm.X x) ∧ IsIntegrallyClosed (Cpl ct.Xm.X x)}
theorem nonempty_bdat (z : ct.BPt) : Nonempty (BDat ct.Xm.t z.1) :=
  haveI := z.2.2.2.1
  haveI := z.2.2.2.2
  Bdy.nonempty_bdat ct.hp.ne_zero ct.hW ct.Xm ((S.sys.clauses p ct.W ct.hp ct.hW).2 _).1
    ((S.sys.clauses p ct.W ct.hp ct.hW).2 _).2.1 z.1
def bdat (z : ct.BPt) : BDat ct.Xm.t z.1 := pick (ct.nonempty_bdat z)
end At
def bdyTrue (ct : At S κ p) : BdySt ct where
  BPt := ct.BPt
  Rl z := (ct.bdat z).R
  Yb z := (ct.bdat z).Ylat
  Xb z := (ct.bdat z).chX
  phib z := (ct.bdat z).phi
  phib_conj z c c' hc a := by
    obtain rfl := bar_eq_of_conj A hc
    rfl
  taub z := (ct.bdat z).tau
  taub_add_left z := letI := A.H.starRing; (ct.bdat z).tau_spec.add_left
  taub_add_right z a χ χ' := by
    letI := A.H.starRing
    have h := (ct.bdat z).tau_spec
    exact (h.symm _ _).trans ((h.add_left χ χ' a).trans (congrArg₂ (· * ·) (h.symm _ _) (h.symm _ _)))
  taub_symm z := letI := A.H.starRing; (ct.bdat z).tau_spec.symm
  taub_smul z := letI := A.H.starRing; (ct.bdat z).tau_spec.bal
  taub_pos z := letI := A.H.starRing; (ct.bdat z).tau_spec.pos
  Sg z := SecGK (ct.bdat z).U.U
  Sreg z := secReg (ct.bdat z).U.U
  fc z := (ct.bdat z).fc
  trU z := (ct.bdat z).trU (cmHostUnit_add_conj_eq_one A)
example (A : Amb D) : w0 D = A.H.w0 := by
  apply RingOfIntegers.ext
  have h := congrArg (algebraMap (𝓞 D.host.E) D.host.E) A.H.two_weight_eq_one_add_root
  rw [map_mul, map_add, map_one, map_ofNat] at h
  have h' : algebraMap (𝓞 D.host.E) D.host.E A.H.rt = D.host.sqrtMinusD := A.rt_eq
  change (1 + D.host.sqrtMinusD) / 2 = algebraMap (𝓞 D.host.E) D.host.E A.H.w0
  rw [← h', ← h]
  ring
example (ct : At S κ p) (z : (bdyTrue ct).BPt) (a : (bdyTrue ct).Yb z) (ha : a ≠ 0) :
    ∃ r ∈ maximalIdeal ((bdyTrue ct).Rl z), algebraMap _ (FractionRing ((bdyTrue ct).Rl z)) r =
      (bdyTrue ct).taub z a ((bdyTrue ct).phib z a) :=
  letI := A.H.starRing
  (ct.bdat z).tau_spec.pos_max ha
example (ct : At S κ p) (z : (bdyTrue ct).BPt) : ∃ s, (bdyTrue ct).fc z s 0 = 1 :=
  exists_coef_zero (ct.bdat z).U.U (ct.bdat z).adm 1
end GlobalTheory.LocM


