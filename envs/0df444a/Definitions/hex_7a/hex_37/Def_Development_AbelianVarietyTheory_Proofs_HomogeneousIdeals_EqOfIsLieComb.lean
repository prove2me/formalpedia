-- Prove2me | Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqOfIsLieComb
-- name    : Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqOfIsLieComb
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:52.570121+00:00
-- url     : https://prove2.me/theorems/7a375f5f-80f5-46aa-b38c-1ac8462bfe32
-- title:
--   Eq Of Is Lie Comb
-- statement:
--   Definitions and structural lemmas for Eq Of Is Lie Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/EqOfIsLieComb.lean

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.QuadraticAction
section Act
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
def comb (φ : G ⟶ G) (m n : ℤ) : G ⟶ G := (𝟙 G) ^ m * φ ^ n
omit [IsCommMonObj G] in
theorem comb_one_zero (φ : G ⟶ G) : comb φ 1 0 = 𝟙 G := by simp [comb]
theorem isMonHom_zpow (f : G ⟶ G) [IsMonHom f] (n : ℤ) : IsMonHom (f ^ n) := by
  have h1 : IsMonHom (1 : G ⟶ G) := by rw [Hom.one_def]; infer_instance
  have hm : ∀ f g : G ⟶ G, IsMonHom f → IsMonHom g → IsMonHom (f * g) := fun f g _ _ => by
    rw [Hom.mul_def]; infer_instance
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero]
  | succ n h => rw [zpow_add_one]; exact hm _ _ h inferInstance
  | pred n h => rw [zpow_sub_one]; exact hm _ _ h inferInstance
theorem isMonHom_comb (φ : G ⟶ G) [IsMonHom φ] (m n : ℤ) : IsMonHom (comb φ m n) := by
  have := isMonHom_zpow (𝟙 G) m
  have := isMonHom_zpow φ n
  rw [comb, Hom.mul_def]
  infer_instance
theorem comb_add (φ : G ⟶ G) (m n m' n' : ℤ) :
    comb φ (m + m') (n + n') = comb φ m n * comb φ m' n' := by
  simp only [comb, zpow_add]
  exact mul_mul_mul_comm _ _ _ _
theorem zpow_identity {M : Type*} [CommGroup M] (x y : M) (a b m n m' n' : ℤ) :
    (x ^ m * y ^ n) ^ m' * (y ^ m * (x ^ a * y ^ b) ^ n) ^ n' =
      x ^ (m * m' + a * n * n') * y ^ (m * n' + n * m' + b * n * n') := by
  simp only [mul_zpow, ← zpow_mul, zpow_add]
  ac_rfl
theorem comb_comp (φ : G ⟶ G) [IsMonHom φ] {a b : ℤ} (h : φ ≫ φ = comb φ a b) (m n m' n' : ℤ) :
    comb φ m n ≫ comb φ m' n' =
      comb φ (m * m' + a * n * n') (m * n' + n * m' + b * n * n') := by
  have e : comb φ m n ≫ φ = φ ^ m * comb φ a b ^ n := by
    rw [comb, MonObj.mul_comp, GrpObj.zpow_comp, GrpObj.zpow_comp, Category.id_comp, h]
  conv_lhs => rw [comb.eq_1 φ m' n', MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_zpow,
    Category.comp_id, e]
  exact zpow_identity (M := G ⟶ G) _ _ _ _ _ _ _ _
def quadAct (φ : G ⟶ G) [IsMonHom φ] {a b : ℤ} (h : φ ≫ φ = comb φ a b) :
    OAct (QuadraticAlgebra ℤ a b) G where
  act z := comb φ z.re z.im
  hom _ := isMonHom_comb ..
  one := comb_one_zero φ
  mul z w := by rw [comb_comp φ h, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  add z w := comb_add ..
def zsqrtdAct (φ : G ⟶ G) [IsMonHom φ] {d : ℤ} (h : φ ≫ φ = comb φ d 0) :
    OAct (ℤ√d) G where
  act z := comb φ z.re z.im
  hom _ := isMonHom_comb ..
  one := comb_one_zero φ
  mul z w := by rw [comb_comp φ h, Zsqrtd.re_mul, Zsqrtd.im_mul]; simp
  add z w := comb_add ..
end Act
section Lie
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
end Lie
end GlobalTheory.QuadraticAction


