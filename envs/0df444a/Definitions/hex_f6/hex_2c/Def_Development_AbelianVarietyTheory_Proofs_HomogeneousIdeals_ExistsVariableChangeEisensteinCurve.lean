-- Prove2me | Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
-- name    : Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:38:51.493118+00:00
-- url     : https://prove2.me/theorems/f62cb771-2816-5224-82db-ef47d7649501
-- title:
--   Exists Variable Change Eisenstein Curve
-- statement:
--   Definitions and structural lemmas for Exists Variable Change Eisenstein Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsVariableChangeEisensteinCurve.lean

import Mathlib
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqOfIsLieComb
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_WeightScale_isMonHom_scaleOver
import Theorems.hex_71.hex_ab.Thm_GlobalTheory_WeightScale_isSumTriple_cubeRoot
import Theorems.hex_31.hex_eb.Thm_GlobalTheory_WeightScale_over_hom_ext_ptOver
import Theorems.hex_04.hex_fe.Thm_GlobalTheory_WeightScale_ptOver_congr
import Theorems.hex_1f.hex_57.Thm_GlobalTheory_WeightScale_ptOver_scaleOver
import Theorems.hex_84.hex_44.Thm_GlobalTheory_WeightScale_triple_triple
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw GlobalTheory.WeightScale GlobalTheory.QuadraticAction
noncomputable section
namespace GlobalTheory.CMCurve
variable {R : Type} [CommRing R]
variable (R) in

def gaussianCurve : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
section Gaussian
variable {i : R} (hi : i ^ 2 = -1)
include hi
theorem neg_mul_self_eq_one : -i * i = 1 := by linear_combination -hi
theorem curve_gaussianCurve : curve (-i) (gaussianCurve R) = gaussianCurve R := by
  ext <;> simp only [curve, gaussianCurve, mul_zero]
  linear_combination (1 - i ^ 2) * hi
def gaussianAut : schemeOver (gaussianCurve R) ⟶ schemeOver (gaussianCurve R) :=
  scaleOver _ (IsUnit.of_mul_eq_one _ (neg_mul_self_eq_one hi)) (curve_gaussianCurve hi)
variable [(gaussianCurve R).IsElliptic]
instance isMonHom_gaussianAut : IsMonHom (gaussianAut hi) := isMonHom_scaleOver ..
theorem gaussianAut_sq : gaussianAut hi ≫ gaussianAut hi = ι[schemeOver (gaussianCurve R)] := by
  refine over_hom_ext_ptOver _ fun A _ _ P hP => ?_
  rw [← Hom.inv_def, ptOver_inv, gaussianAut, ← Category.assoc, ptOver_scaleOver]
  refine (ptOver_scaleOver _ _ _ _ _).trans (ptOver_congr _ ?_)
  rw [triple_triple, ← map_mul, show -i * -i = -1 by linear_combination hi]
  ext j
  fin_cases j <;> simp [triple, WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
    gaussianCurve, WeierstrassCurve.baseChange]
  ring
def gaussianAct : OAct GaussianInt (schemeOver (gaussianCurve R)) :=
  zsqrtdAct (gaussianAut hi) (by
    rw [gaussianAut_sq, comb, zpow_zero, _root_.mul_one, zpow_neg_one, Hom.inv_def,
      Category.id_comp])
end Gaussian
abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)
variable (R) in

def eisensteinCurve : WeierstrassCurve R := ⟨0, 0, 1, 0, 0⟩
section Eisenstein
variable {w : R} (hw : w ^ 2 + w + 1 = 0)
include hw
theorem sq_mul_self_eq_one : w ^ 2 * w = 1 := by linear_combination (w - 1) * hw
theorem curve_eisensteinCurve : curve (w ^ 2) (eisensteinCurve R) = eisensteinCurve R := by
  ext <;> simp only [curve, eisensteinCurve, mul_zero]
  linear_combination (w ^ 3 + 1) * sq_mul_self_eq_one hw
theorem triple_sq {A : Type} [CommRing A] (ρ : R →+* A) (P : Fin 3 → A) :
    triple (ρ (w ^ 2)) P = ![ρ w * P 0, P 1, P 2] := by
  have h : ρ w ^ 2 * ρ w = 1 := by rw [← map_pow, ← map_mul, sq_mul_self_eq_one hw, map_one]
  rw [triple, map_pow]
  congr 1
  · linear_combination (ρ w * P 0) * h
  · congr 1
    linear_combination ((ρ w ^ 3 + 1) * P 1) * h
def eisensteinAut : schemeOver (eisensteinCurve R) ⟶ schemeOver (eisensteinCurve R) :=
  scaleOver _ (IsUnit.of_mul_eq_one _ (sq_mul_self_eq_one hw)) (curve_eisensteinCurve hw)
variable [(eisensteinCurve R).IsElliptic]
instance isMonHom_eisensteinAut : IsMonHom (eisensteinAut hw) := isMonHom_scaleOver ..
theorem eisensteinAut_sq :
    (eisensteinAut hw ≫ eisensteinAut hw) * eisensteinAut hw * 𝟙 _ = 1 := by
  rw [_root_.mul_assoc, mul_eq_one_iff_inv_eq, _root_.mul_comm]
  refine over_hom_ext_ptOver _ fun A _ _ P hP => ?_
  rw [GrpObj.comp_inv, MonObj.comp_mul, Category.comp_id, eisensteinAut, ← Category.assoc,
    ptOver_scaleOver]
  refine ((congrArg (·⁻¹) (ptOver_scaleOver _ _ _ _ _)).trans (ptOver_inv _ _)).trans
    (ptOver_mul_ptOver _ _ _ _ ?_).symm
  have e : (eisensteinCurve R).baseChange A = ⟨0, 0, 1, 0, 0⟩ := by
    ext <;> simp [eisensteinCurve, WeierstrassCurve.baseChange]
  have hA : algebraMap R A w ^ 2 + algebraMap R A w + 1 = 0 := by
    simpa using congrArg (algebraMap R A) hw
  have hE := hP.equation
  rw [e, ← WeierstrassCurve.Projective.fin3_def P] at hE
  have := isSumTriple_cubeRoot hA hE
  rw [WeierstrassCurve.Projective.fin3_def] at this
  rw [e, triple_sq hw, triple_sq hw]
  convert this using 1
  ext j
  fin_cases j <;> simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY]
  ring
def eisensteinAct : OAct EisensteinInt (schemeOver (eisensteinCurve R)) :=
  quadAct (eisensteinAut hw) (by
    rw [comb, zpow_neg_one, zpow_neg_one, ← mul_inv_rev, eq_inv_iff_mul_eq_one,
      ← _root_.mul_assoc, eisensteinAut_sq])
end Eisenstein
example : ∃ i : Localization.Away (2 : GaussianInt), i ^ 2 = -1 ∧
    IsUnit (2 : Localization.Away (2 : GaussianInt)) ∧
    CharZero (Localization.Away (2 : GaussianInt)) := by
  refine ⟨algebraMap GaussianInt _ ⟨0, 1⟩, ?_, ?_, ?_⟩
  · rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  · simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (2 : GaussianInt)) (2 : GaussianInt)
  · exact charZero_of_injective_algebraMap (R := GaussianInt) (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero (α := GaussianInt))))
end GlobalTheory.CMCurve


