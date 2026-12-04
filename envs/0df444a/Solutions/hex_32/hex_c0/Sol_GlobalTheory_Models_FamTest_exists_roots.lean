-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.exists_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:59:40.40575+00:00
-- url     : https://prove2.me/submissions/8def834d-0921-49d8-9df3-b123f66ecd38

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_69.hex_7b.Thm_GlobalTheory_exists_ringHom_extend_of_isIntegral_of_injective
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.Models.FamTest
theorem _root_.solution {n N : ℕ} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (β : RZ H n N →+* k) :
    ∃ ζ : ℕ → kˣ, (∀ m, 0 < m → IsPrimitiveRoot (ζ m) m) ∧ (∀ a b, 0 < a → 0 < b → ζ (a * b) ^ b = ζ a) ∧
      (ζ N : k) = β (RZ.ze H n N) := by
  let B : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  let R : Subring ℂ := RZ H n N ⊓ B
  have hz : ∀ m, zeta m ∈ B := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : zeta 0 = 1 := by simp [zeta]
      rw [this]; exact one_mem _
    · exact (Complex.isPrimitiveRoot_exp m hm.ne').isIntegral hm
  letI : Algebra R B := (Subring.inclusion inf_le_right).toAlgebra
  haveI : Algebra.IsIntegral ℤ B := inferInstanceAs (Algebra.IsIntegral ℤ (integralClosure ℤ ℂ))
  haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.tower_top (R := ℤ)
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_extend_of_isIntegral_of_injective (B := B)
    (β.comp (Subring.inclusion (inf_le_left : R ≤ RZ H n N)))
  have hp : ∀ m, 0 < m → IsPrimitiveRoot (ψ ⟨zeta m, hz m⟩) m := fun m hm => by
    have h₀ : IsPrimitiveRoot (⟨zeta m, hz m⟩ : B) m :=
      IsPrimitiveRoot.of_map_of_injective (f := B.subtype) (Complex.isPrimitiveRoot_exp m hm.ne') Subtype.val_injective
    rw [← Polynomial.isRoot_cyclotomic_iff_charZero hm, ← Polynomial.map_cyclotomic m ψ]
    exact (h₀.isRoot_cyclotomic hm).map
  have hne : ∀ m, ψ ⟨zeta m, hz m⟩ ≠ 0 := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : (⟨zeta 0, hz 0⟩ : B) = 1 := Subtype.ext (by simp [zeta])
      rw [this, map_one]; exact one_ne_zero
    · exact (hp m hm).ne_zero hm.ne'
  refine ⟨fun m => Units.mk0 _ (hne m), fun m hm => IsPrimitiveRoot.coe_units_iff.1 (hp m hm), fun a b ha hb => ?_, ?_⟩
  · ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow]
    congr 1
    ext
    have : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    have : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
    simp only [SubmonoidClass.mk_pow, zeta, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · exact DFunLike.congr_fun hψ ⟨zeta N, (RZ.ze H n N).2, hz N⟩
end GlobalTheory.Models.FamTest
