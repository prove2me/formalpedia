-- Prove2me | Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:18:53.393806+00:00
-- url     : https://prove2.me/theorems/89fe21e5-acf8-559b-91a3-1d529d87097c
-- title:
--   Exists Unique Is Weil Char
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Weil Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueIsWeilChar.lean

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_ed.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueIsAl
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsGenericPointHom
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLim
import Definitions.hex_91.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharacterExtAndExistsOfIntegralPoints
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_AbTorsionAnyBase_isFinite_and_flat_torsion
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_73.hex_18.Thm_GlobalTheory_AdicPt_existsUnique_lim
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_a6.hex_9f.Thm_GlobalTheory_ChTor_exists_genericPoint_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_GmPoints_unitOf_bijective
import Theorems.hex_59.hex_42.Thm_GlobalTheory_GmPoints_unitOf_mul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_57.hex_af.Thm_GlobalTheory_HTLat_Tate_map_smul_of_isHausdorff
import Theorems.hex_3b.hex_1a.Thm_GlobalTheory_HodgeTateImage_existsUnique_isAl
import Theorems.hex_6f.hex_8e.Thm_GlobalTheory_HodgeTateImage_isAl_iff
import Theorems.hex_38.hex_d5.Thm_GlobalTheory_HodgeTateImage_pow_quot
import Theorems.hex_42.hex_20.Thm_GlobalTheory_HodgeTateImage_unitAt_fst
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_b2.hex_a3.Thm_GlobalTheory_TangentPow_ptMap_comp_ptMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_69.hex_b4.Thm_GlobalTheory_isFinite_flat_torsion_of_isGt
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_58.hex_85.Thm_GlobalTheory_torsionCharacter_ext_and_exists_of_integral_points
import Theorems.hex_87.hex_67.Thm_P2M_GlobalTheory_KernelNoTorsion_torsion__pow_0f791edbd64c
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_b1.hex_d3.Thm_ReciprocityTheory_PGsh_Up_DeterminantValuationBounds_exists_generic
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateImage
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLat
structure Point (p : ℕ) [Fact p.Prime] {C : Type} [Field C] (v : Valuation C ℝ≥0) (O : Type)
    [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] [StarRing Λ] where
  integers : v.Integers O

  eps : Eps p C

  A : Out.PolAV (Sp C)

  oA : A.OAct Λ

  G : Over (Sp O)
  [grpG : GrpObj G]
  [commG : IsCommMonObj G]
  semi : IsSemiAbelian G

  gen : A.A.left ⟶ G.left
  gen_pull : IsGrpPullback A.A G (spMap (algebraMap O C)) gen

  oG : Out.RingAct G Λ
  gen_act : ∀ a, (oA.act a).left ≫ gen = gen ≫ (oG.act a).left

  Ext : SplitExt (Sp O)

  Gt : Over (Sp O)
  [grpGt : GrpObj Gt]
  [commGt : IsCommMonObj Gt]

  D : Ext.GtDatum Gt

  oGt : Out.RingAct Gt Λ

  cmp : ∀ (R : Type) [CommRing R] [Algebra O R], IsNilpotent (p : R) →
    ((specO O R ⟶ Gt) ≃* (specO O R ⟶ G))
  cmp_nat : ∀ (R R' : Type) [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R']
    (hR : IsNilpotent (p : R)) (hR' : IsNilpotent (p : R')) (φ : R →ₐ[O] R') (x : specO O R ⟶ Gt),
    cmp R' hR' (ptMap φ ≫ x) = ptMap φ ≫ cmp R hR x
  cmp_act : ∀ (R : Type) [CommRing R] [Algebra O R] (hR : IsNilpotent (p : R)) (a : Λ)
    (x : specO O R ⟶ Gt), cmp R hR (x ≫ oGt.act a) = cmp R hR x ≫ oG.act a
attribute [instance] Point.grpG Point.commG Point.grpGt Point.commGt
section Cotangent
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] [IsCommMonObj G]
omit [IsCommMonObj G] in
theorem mul_mem_lie (x y : LieG G) : ptMap (TrivSqZeroExt.fstHom O O O) ≫ (x.1 * y.1) =
    toUnit (specO O O) ≫ η[G] := by
  rw [MonObj.comp_mul, x.2, y.2]
  exact mul_one _
def lieAdd (x y : LieG G) : LieG G := ⟨x.1 * y.1, mul_mem_lie x y⟩
def lieZero (G : Over (Sp O)) [GrpObj G] : LieG G := ⟨1, MonObj.comp_one _⟩
omit [IsCommMonObj G] in
theorem omega_lieAdd (f : omega G) (x y : LieG G) : f.1 (lieAdd x y) = f.1 x + f.1 y := f.2.1 x y (mul_mem_lie x y)
omit [IsCommMonObj G] in
theorem omega_lieScale (f : omega G) (c : O) (x : LieG G) :
    f.1 (AvDefs.lieScale G c x) = c * f.1 x := f.2.2 c x _
variable {Λ : Type} [CommRing Λ] (α : Out.RingAct G Λ)
def omegaPull (a : Λ) : omega G →ₗ[O] omega G where
  toFun f := ⟨f.1 ∘ AvDefs.lieAct G α a, fun x y h => by
      haveI := α.hom a
      exact (congrArg f.1 (Subtype.ext (MonObj.mul_comp x.1 y.1 _))).trans
        (omega_lieAdd f (AvDefs.lieAct G α a x) (AvDefs.lieAct G α a y)),
    fun c x h => (congrArg f.1 (Subtype.ext (Category.assoc _ _ _))).trans
        (omega_lieScale f c (AvDefs.lieAct G α a x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def omegaAct [StarRing Λ] : Λ →+* Module.End O (omega G) :=
  RingHom.mk' (MonoidHom.mk (OneHom.mk (fun a => omegaPull α (star a))
      (LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (Subtype.ext (by
        change x.1 ≫ α.act (star 1) = x.1
        rw [star_one, α.map_one, Category.comp_id])))))
      (fun a b => LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (Subtype.ext (by
        change x.1 ≫ α.act (star (a * b)) = (x.1 ≫ α.act (star a)) ≫ α.act (star b)
        rw [star_mul, α.map_mul, Category.assoc])))))
    fun a b => LinearMap.ext fun f => Subtype.ext (funext fun x =>
      (congrArg f.1 (Subtype.ext (by
        change x.1 ≫ α.act (star (a + b)) = (x.1 ≫ α.act (star a)) * (x.1 ≫ α.act (star b))
        rw [star_add, actPts_add]))).trans
      (omega_lieAdd f (AvDefs.lieAct G α (star a) x) (AvDefs.lieAct G α (star b) x)))
variable {p : ℕ} [IsAdicComplete (Ideal.span {(p : O)}) O]
omit [IsCommMonObj G] in

def dlogTv (χ : Tv G p) : omega G :=
  ⟨(existsUnique_isAl χ).choose, (existsUnique_isAl χ).choose_spec.1.1⟩
omit [IsCommMonObj G] in
theorem isAl_dlogTv (χ : Tv G p) : IsAl χ (dlogTv χ).1 := (existsUnique_isAl χ).choose_spec.1.2
omit [IsCommMonObj G] in
theorem eq_dlogTv {χ : Tv G p} {f : omega G} (h : IsAl χ f.1) : f = dlogTv χ := Subtype.ext ((existsUnique_isAl χ).choose_spec.2 f.1 ⟨f.2, h⟩)
omit [IsCommMonObj G] in
theorem dlogTv_mul {χ χ' χ'' : Tv G p} (h : ∀ n, χ''.χ n = χ.χ n * χ'.χ n) :
    dlogTv χ'' = dlogTv χ + dlogTv χ' := by
  refine (eq_dlogTv ((GlobalTheory.HodgeTateImage.isAl_iff χ'' _).2 fun x n R _ _ hR => ?_)).symm
  have h1 := (GlobalTheory.HodgeTateImage.isAl_iff χ _).1 (isAl_dlogTv χ) x n R hR
  have h2 := (GlobalTheory.HodgeTateImage.isAl_iff χ' _).1 (isAl_dlogTv χ') x n R hR
  have h3 : GlobalTheory.HodgeTateImage.unitAt χ'' hR x =
      GlobalTheory.HodgeTateImage.unitAt χ hR x * GlobalTheory.HodgeTateImage.unitAt χ' hR x := by
    unfold GlobalTheory.HodgeTateImage.unitAt
    rw [h n, MonObj.comp_mul, GlobalTheory.GmPoints.unitOf_mul, Units.val_mul]
  rw [h3, TrivSqZeroExt.snd_mul, GlobalTheory.HodgeTateImage.unitAt_fst, GlobalTheory.HodgeTateImage.unitAt_fst, ← h1, ← h2,
    one_smul, MulOpposite.op_one, one_smul, add_comm]
  exact map_add (algebraMap O R) _ _
end Cotangent
namespace Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
section Points
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable (p O) in

abbrev red (m : ℕ) : O →ₐ[O] O ⧸ Ideal.span {(p : O) ^ m} := Ideal.Quotient.mkₐ O _
omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem nilp (m : ℕ) : IsNilpotent (p : O ⧸ Ideal.span {(p : O) ^ m}) := ⟨m, GlobalTheory.HodgeTateImage.pow_quot m⟩
omit [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
include P in
theorem isLocalRing : IsLocalRing O := by
  have hv := P.integers
  have : Nontrivial O := ⟨0, 1, fun h => by simpa using congrArg (algebraMap O C) h⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one] at *
  have ha' := lt_of_le_of_ne (hv.map_le_one a) ha
  have hb' := lt_of_le_of_ne (hv.map_le_one b) hb
  rw [map_add]
  exact ne_of_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt ha' hb'))
omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem factor_red (m : ℕ) : ptMap (Ideal.Quotient.factorₐ O (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (p : O) (Nat.le_succ m)))) ≫ ptMap (red p O (m + 1)) = ptMap (red p O m) := by
  rw [GlobalTheory.TangentPow.ptMap_comp_ptMap]
  exact congrArg (fun φ => ptMap φ) (AlgHom.ext fun _ => rfl)
include P in

theorem hom_ext_red {X : Over (Sp O)} {Q Q' : specO O O ⟶ X}
    (h : ∀ m, ptMap (red p O m) ≫ Q = ptMap (red p O m) ≫ Q') : Q = Q' := by
  have := P.isLocalRing
  have hp : ¬IsUnit (p : O) := Fact.out
  obtain ⟨Q₀, -, hQ₀⟩ := GlobalTheory.AdicPt.existsUnique_lim O O (p : O) hp inferInstance X
    (fun m => ptMap (red p O m) ≫ Q) (fun m => by
      rw [← Category.assoc, factor_red])
  exact (hQ₀ Q fun _ => rfl).trans (hQ₀ Q' fun m => (h m).symm).symm
theorem exists_toG (x : specO O O ⟶ P.Gt) : ∃ Q : specO O O ⟶ P.G,
    ∀ m, ptMap (red p O m) ≫ Q = P.cmp _ (nilp m) (ptMap (red p O m) ≫ x) := by
  have := P.isLocalRing
  have hp : ¬IsUnit (p : O) := Fact.out
  obtain ⟨Q, hQ, -⟩ := GlobalTheory.AdicPt.existsUnique_lim O O (p : O) hp inferInstance P.G
    (fun m => P.cmp _ (nilp m) (ptMap (red p O m) ≫ x)) (fun m => by
      rw [← P.cmp_nat _ _ (nilp (m + 1)) (nilp m), ← Category.assoc, factor_red])
  exact ⟨Q, hQ⟩
def toG : (specO O O ⟶ P.Gt) →* (specO O O ⟶ P.G) :=
  MonoidHom.mk' (fun x => (P.exists_toG x).choose) fun x y => P.hom_ext_red fun m => by
    rw [(P.exists_toG _).choose_spec, MonObj.comp_mul, MonObj.comp_mul, map_mul,
      (P.exists_toG _).choose_spec, (P.exists_toG _).choose_spec]
omit [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem exists_generic : ∃ j : (specO O O ⟶ P.G) →* Pts P.A.A, Function.Injective j ∧
    ∀ Q z, z.left ≫ P.gen = spMap (algebraMap O C) ≫ Q.left ↔ z = j Q := GlobalTheory.ChTor.exists_genericPoint_hom C O P.integers.hom_inj P.G P.semi.separated P.A.A P.gen P.gen_pull
def toA : (specO O O ⟶ P.Gt) →* Pts P.A.A := P.exists_generic.choose.comp P.toG
end Points
theorem finite_flat (N : ℕ) (hN : 1 ≤ N) :
    IsFinite (torsion P.Gt N).hom ∧ Flat (torsion P.Gt N).hom := GlobalTheory.isFinite_flat_torsion_of_isGt (Sp O) P.Ext P.Gt ⟨P.D⟩ N hN
    (GlobalTheory.AbTorsionAnyBase.isFinite_and_flat_torsion _ _ P.Ext.isAbelian N hN).1
    (GlobalTheory.AbTorsionAnyBase.isFinite_and_flat_torsion _ _ P.Ext.isAbelian N hN).2
abbrev T : Type := TateA P.A p
def actT : Λ →+* Module.End ℤ_[p] P.T := actTate P.oA.toRingAct p _
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
def tateGt : Submodule ℤ_[p] P.T := LinearMap.range (Tate.map p P.toA)
def torusPts : (specO O O ⟶ splitTorus (Sp O) P.Ext.X) →* (specO O O ⟶ P.Gt) :=
  haveI := P.D.i_hom
  MonoidHom.mk' (fun x => x ≫ P.D.i) fun x y => MonObj.mul_comp x y _
def tateTorus : Submodule ℤ_[p] P.T := LinearMap.range (Tate.map p (P.toA.comp P.torusPts))
variable [IsAlgClosed C] [CharZero C]
def IsWeilChar (t : P.T) (χ : Tv P.Gt p) : Prop :=
  ∀ (n : ℕ) (w : specO O O ⟶ torsion P.Gt (p ^ n)), algebraMap O C (unitOf (w ≫ χ.χ n) : O) =
    (weil P.A (p ^ n) (P.toA (w ≫ torsion.ι P.Gt (p ^ n))) (t.lev n) : C)
omit [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem char_ext {n : ℕ} {f f' : torsion P.Gt (p ^ n) ⟶ Gm (Sp O)}
    (h : ∀ w : specO O O ⟶ torsion P.Gt (p ^ n),
      algebraMap O C (unitOf (w ≫ f) : O) = algebraMap O C (unitOf (w ≫ f') : O)) : f = f' := by
  obtain ⟨hff, hfn⟩ := P.finite_flat (p ^ n) (one_le_ppow p n)
  refine (GlobalTheory.torsionCharacter_ext_and_exists_of_integral_points C v O P.integers P.Gt (p ^ n)
    (one_le_ppow p n) hff hfn).1 f f' fun w => ?_
  apply GlobalTheory.GmPoints.unitOf_bijective.1
  exact Units.ext (P.integers.hom_inj (h w))
omit [IsAlgClosed C] [CharZero C] in
theorem toA_pow {N : ℕ} (w : specO O O ⟶ torsion P.Gt N) :
    P.toA (w ≫ torsion.ι P.Gt N) ^ N = 1 := by
  rw [← map_pow, ← MonObj.comp_pow, torsionι_pow, MonObj.comp_one, map_one]
theorem existsUnique_isWeilChar (t : P.T) : ∃! χ : Tv P.Gt p, P.IsWeilChar t χ := by
  have hN : ∀ n, 1 ≤ p ^ n := one_le_ppow p
  have hk : ∀ n, ∃ f : torsion P.Gt (p ^ n) ⟶ Gm (Spec (CommRingCat.of O)), IsCharTors P.Gt (p ^ n) f ∧
      ∀ w : specO O O ⟶ torsion P.Gt (p ^ n), algebraMap O C (unitOf (w ≫ f) : O) =
        (weil P.A (p ^ n) (P.toA (w ≫ torsion.ι P.Gt (p ^ n))) (t.lev n) : C) := fun n =>
    (GlobalTheory.torsionCharacter_ext_and_exists_of_integral_points C v O P.integers P.Gt (p ^ n) (hN n)
      (P.finite_flat (p ^ n) (hN n)).1 (P.finite_flat (p ^ n) (hN n)).2).2
      (fun x => weil P.A (p ^ n) (P.toA x) (t.lev n)) fun x y hx hy => by
        rw [map_mul]
        exact weil_mul_left (hN n) (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
          (t.lev_pow n)
  choose f hf hfw using hk
  refine ⟨⟨f, hf, fun n T x y hxy => ?_⟩, fun n w => hfw n w, fun χ hχ => ?_⟩
  · have hpow : torsion.ι P.Gt (p ^ n) ^ (p ^ (n + 1)) = 1 := by
      rw [pow_succ, pow_mul, torsionι_pow, one_pow]
    have hi : torsionLift (torsion.ι P.Gt (p ^ n)) hpow ≫ torsion.ι P.Gt (p ^ (n + 1)) =
        torsion.ι P.Gt (p ^ n) := pullback.lift_fst _ _ _
    have hy : y = x ≫ torsionLift (torsion.ι P.Gt (p ^ n)) hpow :=
      pullback.hom_ext (show y ≫ torsion.ι P.Gt (p ^ (n + 1)) =
          (x ≫ torsionLift (torsion.ι P.Gt (p ^ n)) hpow) ≫ torsion.ι P.Gt (p ^ (n + 1)) by
        rw [Category.assoc, hi, hxy]) (toUnit_unique _ _)
    rw [hy, Category.assoc]
    congr 1
    apply P.char_ext
    intro w
    rw [← Category.assoc w, hfw, hfw, Category.assoc, hi]
    have hl := weil_level (hN n) (Fact.out : p.Prime).one_lt.le (P.toA_pow w) (s := t.lev (n + 1))
      (by rw [← pow_succ]; exact t.lev_pow (n + 1))
    rw [← pow_succ] at hl
    rw [hl, t.lev_succ]
  · obtain ⟨g, hg, hgc⟩ := χ
    have : g = f := funext fun n => P.char_ext fun w => (hχ n w).trans (hfw n w).symm
    subst this
    rfl
def weilChar (t : P.T) : Tv P.Gt p := (P.existsUnique_isWeilChar t).choose
theorem isWeilChar_weilChar (t : P.T) : P.IsWeilChar t (P.weilChar t) := (P.existsUnique_isWeilChar t).choose_spec.1
theorem weilChar_add (s t : P.T) (n : ℕ) :
    (P.weilChar (s + t)).χ n = (P.weilChar s).χ n * (P.weilChar t).χ n := by
  apply P.char_ext
  intro w
  rw [MonObj.comp_mul, GlobalTheory.GmPoints.unitOf_mul, Units.val_mul, map_mul, P.isWeilChar_weilChar (s + t) n w,
    P.isWeilChar_weilChar s n w, P.isWeilChar_weilChar t n w, Tate.lev_add,
    weil_mul_right (one_le_ppow p n) (s.lev_pow n) (t.lev_pow n) (P.toA_pow w), Units.val_mul]
variable [Algebra ℤ_[p] O]
def al₀ : P.T →ₗ[ℤ_[p]] omega P.Gt where
  toFun t := dlogTv (P.weilChar t)
  map_add' s t := dlogTv_mul (P.weilChar_add s t)
  map_smul' a t := Subtype.ext (funext fun x => Tate.map_smul_of_isHausdorff
    (AddMonoidHom.mk' (fun t : P.T => (dlogTv (P.weilChar t)).1 x) fun s t => by
      rw [dlogTv_mul (P.weilChar_add s t)]; rfl) a t)
def al : O ⊗[ℤ_[p]] P.T →ₗ[O] omega P.Gt := P.al₀.liftBaseChange O
end Point
end GlobalTheory.HTLat


