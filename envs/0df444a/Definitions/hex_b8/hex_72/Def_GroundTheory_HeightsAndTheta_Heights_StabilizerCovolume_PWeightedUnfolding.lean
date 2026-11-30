-- Prove2me | Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:50.906228+00:00
-- url     : https://prove2.me/theorems/b87219f4-fad3-5f4e-ba68-1953aecd7b16
-- title:
--   PWeighted Unfolding
-- statement:
--   Definitions and structural lemmas for PWeighted Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
theorem unitaryOf_smul_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : K →+* K)
    (J : Matrix ι ι K) {r : K} (hr : r ≠ 0) : unitaryOf σ (r • J) = unitaryOf σ J := by
  ext g
  change (g : Matrix ι ι K)ᵀ * (r • J) * (g : Matrix ι ι K).map σ = r • J ↔
    (g : Matrix ι ι K)ᵀ * J * (g : Matrix ι ι K).map σ = J
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact (smul_right_injective _ hr).eq_iff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
def scaleSpace (V : HermSpace E N) (n : ℕ) (hn : 0 < n) : HermSpace E N where
  J := (n : E) • V.J
  herm := by
    rw [Matrix.transpose_smul, V.herm]
    ext i j
    simp [Matrix.map_apply, map_natCast]
  nondeg := by
    rw [Matrix.det_smul]
    exact ((Nat.cast_ne_zero.2 hn.ne' : (n : E) ≠ 0).isUnit.pow _).mul V.nondeg
theorem placeJ_scale (V : HermSpace E N) (n : ℕ) (hn : 0 < n) (w : InfinitePlace E) :
    placeJ (scaleSpace V n hn) w = (n : ℂ) • placeJ V w := by
  ext i j
  simp [placeJ, scaleSpace, Matrix.map_apply]
theorem realPoints_scale (V : HermSpace E N) (n : ℕ) (hn : 0 < n) :
    realPoints (scaleSpace V n hn) = realPoints V := by
  unfold realPoints
  congr 1
  funext w
  rw [placeJ_scale]
  exact unitaryOf_smul_eq _ _ (Nat.cast_ne_zero.2 hn.ne')
def scaleMaj {V : HermSpace E N} (M : Majorant V) (n : ℕ) (hn : 0 < n) : Majorant (scaleSpace V n hn) where
  H w := (n : ℂ) • M.H w
  posDef w := (M.posDef w).smul (Nat.cast_pos.2 hn)
  involution w := by
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hH : IsUnit (M.H w).det := isUnit_iff_ne_zero.2 (M.posDef w).det_pos.ne'
    have hinv : ((n : ℂ) • M.H w)⁻¹ = (n : ℂ)⁻¹ • (M.H w)⁻¹ :=
      Matrix.inv_eq_left_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hH, smul_smul,
          inv_mul_cancel₀ hne, one_smul])
    rw [placeJ_scale, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [M.involution w]
    congr 1
    field_simp
section Transport
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)
def realScale : RealPts V ≃* RealPts (scaleSpace V n hn) where
  toFun g := ⟨g.1, by rw [realPoints_scale]; exact g.2⟩
  invFun g := ⟨g.1, by rw [← realPoints_scale V n hn]; exact g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem continuous_realScale : Continuous (realScale V n hn) :=
  continuous_subtype_val.subtype_mk _
theorem continuous_realScale_symm : Continuous (realScale V n hn).symm :=
  continuous_subtype_val.subtype_mk _
def realScaleMeas : RealPts V ≃ᵐ RealPts (scaleSpace V n hn) :=
  (Homeomorph.mk (realScale V n hn).toEquiv (continuous_realScale V n hn)
    (continuous_realScale_symm V n hn)).toMeasurableEquiv
end Transport
end GroundTheory.Heights₂.Heights.NineStatements


