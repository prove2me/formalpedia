-- Prove2me | Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
-- name    : GroundTheory_AutomorphicForms_GeometricLemmaCellChar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:06:12.355075+00:00
-- url     : https://prove2.me/theorems/d87c14de-d3f8-4da1-ba7d-e8f494b02622
-- title:
--   Geometric Lemma Cell Char
-- statement:
--   Definitions and structural lemmas for Geometric Lemma Cell Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
section Pattern
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
abbrev PatIdx : Type := {p : Fin n × Fin n // T p.1 p.2}
variable (F) in

def patMat (X : PatIdx T → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if h : T i j then X ⟨(i, j), h⟩ else 0
theorem patMat_apply_of_not {X : PatIdx T → F} {i j : Fin n} (h : ¬ T i j) :
    patMat F T X i j = 0 := by
  simp [patMat, h]
theorem patMat_apply_of_mem {X : PatIdx T → F} {i j : Fin n} (h : T i j) :
    patMat F T X i j = X ⟨(i, j), h⟩ := by
  simp [patMat, h]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
theorem blockTriangular_one_add_patMat (X : PatIdx T → F) :
    (1 + patMat F T X).BlockTriangular γ := by
  intro i j hij
  have hij' : ¬ T i j := fun h => lt_asymm hij (hT i j h)
  rw [Matrix.add_apply, patMat_apply_of_not T hij', add_zero, one_apply_ne]
  rintro rfl
  exact lt_irrefl _ hij
theorem det_one_add_patMat (X : PatIdx T → F) : (1 + patMat F T X).det = 1 := by
  classical
  rw [(blockTriangular_one_add_patMat hT X).det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (1 + patMat F T X).toSquareBlock γ a = 1 := by
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.add_apply, one_apply]
    have hij : ¬ T i j := fun h => by
      have := hT _ _ h
      rw [i.2, j.2] at this
      exact lt_irrefl _ this
    rw [patMat_apply_of_not T hij, add_zero]
    simp [Subtype.ext_iff]
  rw [this, det_one]
variable (F) in

def patUnip (X : PatIdx T → F) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + patMat F T X)
    (by rw [det_one_add_patMat hT]; exact one_ne_zero)
omit hT in
variable (T) in

def patCoord (g : GL (Fin n) F) : PatIdx T → F := fun p => (g : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2
abbrev IsPatternGroup (U : Subgroup (GL (Fin n) F)) : Prop :=
  ∀ g : GL (Fin n) F, g ∈ U ↔ ∀ i j, ¬ T i j → (g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
omit hT hU in
theorem patMat_add (X Y : PatIdx T → F) : patMat F T (X + Y) = patMat F T X + patMat F T Y := by
  ext i j
  by_cases h : T i j
  · simp [patMat_apply_of_mem T h]
  · simp [patMat_apply_of_not T h]
omit hT hU in
theorem patMat_smul (c : F) (X : PatIdx T → F) : patMat F T (c • X) = c • patMat F T X := by
  ext i j
  by_cases h : T i j
  · simp [patMat_apply_of_mem T h]
  · simp [patMat_apply_of_not T h]
omit hT hU in
variable (T) in

def patLeft (k : GL (Fin n) F) : (PatIdx T → F) →ₗ[F] (PatIdx T → F) where
  toFun X := fun p => ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2
  map_add' X Y := by
    funext p
    show ((k : Matrix (Fin n) (Fin n) F) * patMat F T (X + Y)) p.1.1 p.1.2 =
      ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2 +
        ((k : Matrix (Fin n) (Fin n) F) * patMat F T Y) p.1.1 p.1.2
    rw [patMat_add (T := T), Matrix.mul_add, Matrix.add_apply]
  map_smul' c X := by
    funext p
    show ((k : Matrix (Fin n) (Fin n) F) * patMat F T (c • X)) p.1.1 p.1.2 =
      c • ((k : Matrix (Fin n) (Fin n) F) * patMat F T X) p.1.1 p.1.2
    rw [patMat_smul (T := T), Matrix.mul_smul, Matrix.smul_apply]
variable (hTt : ∀ i j k, T i j → T j k → T i k)
include hTt
theorem patMat_patLeft {k : GL (Fin n) F} (hk : k ∈ U) (X : PatIdx T → F) :
    patMat F T (patLeft T k X) = (k : Matrix (Fin n) (Fin n) F) * patMat F T X := by
  ext i j
  by_cases h : T i j
  · rw [patMat_apply_of_mem T h]
    rfl
  · rw [patMat_apply_of_not T h, mul_apply]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    by_cases hlj : T l j
    · have hil : ¬ T i l := fun hil => h (hTt i l j hil hlj)
      rw [(hU k).1 hk i l hil, one_apply_ne, zero_mul]
      rintro rfl
      exact h hlj
    · rw [patMat_apply_of_not T hlj, mul_zero]
theorem patLeft_mul {k k' : GL (Fin n) F} (hk' : k' ∈ U) (X : PatIdx T → F) :
    patLeft T (k * k') X = patLeft T k (patLeft T k' X) := by
  funext p
  show ((k * k' : GL (Fin n) F) * patMat F T X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 =
    ((k : Matrix (Fin n) (Fin n) F) * patMat F T (patLeft T k' X)) p.1.1 p.1.2
  rw [patMat_patLeft hT hU hTt hk', Units.val_mul, Matrix.mul_assoc]
omit hTt in
theorem patLeft_one (X : PatIdx T → F) : patLeft T (1 : GL (Fin n) F) X = X := by
  funext p
  show ((1 : GL (Fin n) F) * patMat F T X : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 = X p
  rw [Units.val_one, Matrix.one_mul, patMat_apply_of_mem T p.2]
variable (T) in

def patLeftEquiv {k : GL (Fin n) F} (hk : k ∈ U) : (PatIdx T → F) ≃ₗ[F] (PatIdx T → F) where
  toLinearMap := patLeft T k
  invFun := patLeft T k⁻¹
  left_inv X := by
    show patLeft T k⁻¹ (patLeft T k X) = X
    rw [← patLeft_mul hT hU hTt hk, inv_mul_cancel, patLeft_one hT hU]
  right_inv X := by
    show patLeft T k (patLeft T k⁻¹ X) = X
    rw [← patLeft_mul hT hU hTt (U.inv_mem hk), mul_inv_cancel, patLeft_one hT hU]
end Pattern
section Conj
variable {γ T : _} {U : Subgroup (GL (Fin n) F)}
end Conj
section PatternConj
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hT hU
end PatternConj
section Volumes
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j) (hTt : ∀ i j k, T i j → T j k → T i k)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
  (hUc : IsClosed (U : Set (GL (Fin n) F)))
include hT hTt hU hUc
end Volumes
section Cell
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
end Cell
end Parabolic
end GroundTheory.Automorphic


