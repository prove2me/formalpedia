-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_GR_OrdPt__Sq_eval_fam_zero_06ccdf8f2db9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:55:30.403672+00:00
-- url     : https://prove2.me/submissions/fbdf5ae8-f691-4b98-8f40-43ce0bf12af3

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_fd.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAbelianVarietyPTorsion
import Theorems.hex_f7.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdPt_normEDS_lucas
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_8f.hex_4a.Thm_GroundTheory_Arith_Abelian_Psi3_eval
import Theorems.hex_2b.hex_57.Thm_GroundTheory_Arith_Abelian_prePsi4_eval
import Theorems.hex_12.hex_c2.Thm_GroundTheory_Arith_Abelian_psiAt_eq
import Theorems.hex_ea.hex_58.Thm_GroundTheory_Arith_Abelian_psiAt_sq
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdPt
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP k p] {u i s : k} (hui : u * i = 1)
    (hs : s = u - i) (hs0 : s ≠ 0) (hb : u + i ≠ 0) :
    ((fam (0 : k)).ΨSq p).eval ((s⁻¹) ^ 2) = ((s⁻¹) ^ 2) ^ (p ^ 2 - p) := by
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one hui
  have hi : u⁻¹ = i := (eq_inv_of_mul_eq_one_right hui).symm
  have hE : (fam (0 : k)).toAffine.Equation ((s⁻¹) ^ 2) (i * (s⁻¹) ^ 3) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [fam]
    field_simp
    rw [hs]
    linear_combination hui
  have hb2 : (fam (0 : k)).b₂ = 1 := by simp [fam, WeierstrassCurve.b₂]
  have hb4 : (fam (0 : k)).b₄ = 0 := by simp [fam, WeierstrassCurve.b₄]
  have hb6 : (fam (0 : k)).b₆ = 0 := by simp [fam, WeierstrassCurve.b₆]
  have hb8 : (fam (0 : k)).b₈ = 0 := by simp [fam, WeierstrassCurve.b₈]
  have hB : 2 * (i * (s⁻¹) ^ 3) + (fam (0 : k)).a₁ * (s⁻¹) ^ 2 + (fam (0 : k)).a₃ =
      (u ^ 2 - (u⁻¹) ^ 2) / s ^ 4 := by
    simp only [fam, hi]
    field_simp
    rw [hs]
    ring
  have hb0 : 2 * (i * (s⁻¹) ^ 3) + (fam (0 : k)).a₁ * (s⁻¹) ^ 2 + (fam (0 : k)).a₃ ≠ 0 := by
    rw [hB, hi]
    refine div_ne_zero ?_ (pow_ne_zero _ hs0)
    have : u ^ 2 - i ^ 2 = s * (u + i) := by rw [hs]; ring
    rw [this]
    exact mul_ne_zero hs0 hb
  have hC : (fam (0 : k)).Ψ₃.eval ((s⁻¹) ^ 2) = (u ^ 3 - (u⁻¹) ^ 3) / s ^ 9 := by
    rw [GroundTheory.Arith.Abelian.Psi3_eval, hb2, hb4, hb6, hb8, hi]
    have : u ^ 3 - i ^ 3 = s * (s ^ 2 + 3) := by
      rw [hs]; linear_combination (3 * (u - i)) * hui
    rw [this]
    field_simp
    ring
  have hD : (fam (0 : k)).preΨ₄.eval ((s⁻¹) ^ 2) *
      (2 * (i * (s⁻¹) ^ 3) + (fam (0 : k)).a₁ * (s⁻¹) ^ 2 + (fam (0 : k)).a₃) =
      (u ^ 4 - (u⁻¹) ^ 4) / s ^ 16 := by
    rw [hB, GroundTheory.Arith.Abelian.prePsi4_eval, hb2, hb4, hb6, hb8, hi]
    have e4 : u ^ 4 - i ^ 4 = (u ^ 2 - i ^ 2) * (s ^ 2 + 2) := by
      rw [hs]; linear_combination (2 * (u ^ 2 - i ^ 2)) * hui
    rw [e4]
    field_simp
    ring
  have hL := normEDS_lucas hu (hi ▸ hs) hs0 hb0 hB hC hD p
  rw [← GroundTheory.Arith.Abelian.psiAt_sq _ hE, GroundTheory.Arith.Abelian.psiAt_eq, hL, hi,
    ← sub_pow_char u i, ← hs]
  obtain ⟨D, hD⟩ : ∃ D, p ^ 2 = p + D :=
    ⟨p ^ 2 - p, by have := Nat.le_self_pow (two_ne_zero) p; omega⟩
  rw [hD, Nat.add_sub_cancel_left, pow_add]
  have e : s ^ p / (s ^ p * s ^ D) = (s⁻¹) ^ D := by
    rw [inv_pow]
    field_simp
  rw [e, ← pow_mul, ← pow_mul, mul_comm]
end GlobalTheory.CompanionTheory.Ar.GR.OrdPt
