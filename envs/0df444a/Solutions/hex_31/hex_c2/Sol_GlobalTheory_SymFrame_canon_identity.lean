-- Prove2me | solution 1 for GlobalTheory.SymFrame.canon_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:31.942762+00:00
-- url     : https://prove2.me/submissions/bf61c440-8c3f-441c-9a0b-1c18eadfff8d

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_8d.hex_4a.Thm_GlobalTheory_SymFrame_hasGen_pull
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_fc.hex_6a.Thm_GlobalTheory_SymFrame_hasGen_cub
import Theorems.hex_0d.hex_6f.Thm_GlobalTheory_SymFrame_hasGen_cubN
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.SymFrame
namespace GlobalTheory.SymFrame
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} (hG : GlobalFnsSt) (N : ℕ)
    (ν : LB.Gen (LB.LinComb D.P.L (K := Fin 4)
      ![(𝟙 D.P.A ^ (N + 1)).left, (𝟙 D.P.A ^ N).left, 𝟙 _, (1 : D.P.A ⟶ D.P.A).left]
      ![1, -1, -(2 * (N : ℤ) + 1), 2 * (N : ℤ) + 1])) (hν : Normd ν)
    {a : D.P.A ⟶ D.P.A} (ha : a = (𝟙 D.P.A)⁻¹) (κ : LB.Gen (kapLB D a N N)) (hκ : Normd κ) {T : Over (Spec (CommRingCat.of R))} (b x : T ⟶ D.P.A)
    (z : T.left) {J} (hJ : Good D.P.L z J) :
    val ν b.left z J * val κ (x * b).left z J * cubN (th D z J) N 1 b x * cubN (th D z J) N (b ^ N)⁻¹ b (x * b)⁻¹ *
        (th D z J (b ^ N)⁻¹ (x * b)⁻¹ b)⁻¹ * th D z J (b ^ N) (b ^ N)⁻¹ b =
      val κ x.left z J * th D z J (b ^ N)⁻¹ x x⁻¹ * (th D z J (b ^ N) (b ^ N)⁻¹ x)⁻¹ := by
  subst ha
  let β : D.P.A ⊗ D.P.A ⟶ D.P.A := fst _ _
  let ξ : D.P.A ⊗ D.P.A ⟶ D.P.A := snd _ _
  have nv : ∀ {K : Type} [Fintype K] {φ : K → (D.P.A.left ⟶ D.P.A.left)} {ε : K → ℤ}
      (u : LB.Gen (LB.LinComb D.P.L φ ε)), Normd u → ∀ y I, Good D.P.L y I →
      val u (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D.P.A).left y I = 1 := by
    intro K _ φ ε u hu y I hI
    have o : (1 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D.P.A) = η[D.P.A] := by simp [Hom.one_def]
    have := (val_pull hI u _ _).symm.trans ((val_corr hI hu.2 (𝟙 _)).trans (val_one _))
    rw [Category.id_comp] at this
    rw [o]; exact this
  have fκ : ∀ (q : D.P.A ⊗ D.P.A ⟶ D.P.A) (U : Type) [CommGroup U] (h : ((D.P.A ⊗ D.P.A).left ⟶ D.P.A.left) → U),
      ∏ k, h (q.left ≫ (![𝟙 _, ((𝟙 D.P.A)⁻¹ : D.P.A ⟶ D.P.A).left, (1 : D.P.A ⟶ D.P.A).left] : Fin 3 → _) k) ^
        (![(N : ℤ), -(N : ℤ), (N : ℤ) - N] : Fin 3 → ℤ) k = h q.left ^ N * (h q⁻¹.left ^ N)⁻¹ := by
    intro q U _ h
    have e : q ≫ (𝟙 D.P.A)⁻¹ = q⁻¹ := by rw [GrpObj.comp_inv, Category.comp_id]
    rw [← e]
    simp [Fin.prod_univ_succ]
  have fν : ∀ (U : Type) [CommGroup U] (h : ((D.P.A ⊗ D.P.A).left ⟶ D.P.A.left) → U),
      ∏ k, h (β.left ≫ (![(𝟙 D.P.A ^ (N + 1)).left, (𝟙 D.P.A ^ N).left, 𝟙 _, (1 : D.P.A ⟶ D.P.A).left] : Fin 4 → _) k) ^
        (![1, -1, -(2 * (N : ℤ) + 1), 2 * (N : ℤ) + 1] : Fin 4 → ℤ) k =
      h (β ^ N * β).left * (h (β ^ N).left)⁻¹ * h β.left ^ (-(2 * (N : ℤ) + 1)) *
        h (1 : D.P.A ⊗ D.P.A ⟶ D.P.A).left ^ (2 * (N : ℤ) + 1) := by
    intro U _ h
    have e : ∀ n : ℕ, β ≫ (𝟙 D.P.A ^ n) = β ^ n := fun n => by rw [MonObj.comp_pow, Category.comp_id]
    rw [← pow_succ, ← e, ← e, ← MonObj.comp_one (M := D.P.A) β, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Over.comp_left, Category.comp_id, zpow_one,
      zpow_neg_one]
  have H := (((((((hasGen_pull (L := D.P.L) hν.1 β).mul (hasGen_pull hκ.1 (ξ * β))).mul (hasGen_cubN D.cub 1 β ξ N)).mul
    (hasGen_cubN D.cub (β ^ N)⁻¹ β (ξ * β)⁻¹ N)).mul (hasGen_cub D.cub (β ^ N)⁻¹ (ξ * β)⁻¹ β).inv).mul
    (hasGen_cub D.cub (β ^ N) (β ^ N)⁻¹ β)).unique D.P.isLB
    (((hasGen_pull (L := D.P.L) hκ.1 ξ).mul (hasGen_cub D.cub (β ^ N)⁻¹ ξ ξ⁻¹)).mul (hasGen_cub D.cub (β ^ N) (β ^ N)⁻¹ ξ).inv)
    (fun U _ h => by
      have a₁ : β * (ξ * β)⁻¹ = ξ⁻¹ := by rw [mul_inv, mul_comm ξ⁻¹, mul_inv_cancel_left]
      have a₂ : (ξ * β)⁻¹ * β = ξ⁻¹ := by rw [mul_comm, a₁]
      have a₃ : (β ^ N)⁻¹ * (ξ * β)⁻¹ * β = (β ^ N)⁻¹ * ξ⁻¹ := by rw [_root_.mul_assoc, a₂]
      rw [fκ, fκ, fν]
      simp only [_root_.one_mul, inv_mul_cancel, mul_inv_cancel, mul_inv_cancel_right, a₁, a₂, a₃, mul_comm β ξ]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      module)
    (by
      rw [← Over.w (snd D.P.A D.P.A)]
      exact surj_comp (surj_snd hG D.P.isAb _) (hG _ _ D.P.isAb).2) (lift 1 1) (fun y I hI => by
      have C : IsCub (cubV D.cub (T := 𝟙_ _) y I) := isCub_cubV D.cub hI
      simp only [β, ξ, MonObj.comp_mul, MonObj.comp_pow, GrpObj.comp_inv, MonObj.comp_one, lift_fst, lift_snd,
        _root_.mul_one, inv_one, one_pow, C.face, C.N_one, nv ν hν y I hI, nv κ hκ y I hI]) T (lift b x) z J hJ)
  simpa only [β, ξ, MonObj.comp_mul, MonObj.comp_pow, GrpObj.comp_inv, MonObj.comp_one, lift_fst, lift_snd] using H
end GlobalTheory.SymFrame
