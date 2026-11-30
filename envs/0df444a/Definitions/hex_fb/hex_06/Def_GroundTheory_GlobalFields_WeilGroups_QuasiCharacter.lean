-- Prove2me | Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
-- name    : GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:11.15082+00:00
-- url     : https://prove2.me/theorems/fb06953c-4145-4ca0-a964-35db12ba8336
-- title:
--   Quasi Character
-- statement:
--   Definitions and structural lemmas for Quasi Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
abbrev QuasiCharacter : Type _ := IdeleClassGroup K →ₜ* ℂˣ
namespace QuasiCharacter
variable {K}
def circleToUnits : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun := Units.continuous_iff.2 ⟨continuous_subtype_val, by
    refine (continuous_subtype_val.inv₀ fun z : Circle ↦ z.coe_ne_zero).congr fun z ↦ ?_
    change ((z : ℂ))⁻¹ = ((Circle.toUnits z)⁻¹ : ℂˣ).val
    rw [Units.val_inv_eq_inv_val]
    rfl⟩
@[simp]
theorem coe_circleToUnits (z : Circle) : ((circleToUnits z : ℂˣ) : ℂ) = z :=
  rfl
def ofUnitary : HeckeCharacter K →* QuasiCharacter K where
  toFun χ := circleToUnits.comp χ
  map_one' := by
    ext c
    simp
  map_mul' χ χ' := by
    ext c
    simp
@[simp]
theorem ofUnitary_apply (χ : HeckeCharacter K) (c : IdeleClassGroup K) :
    ((ofUnitary χ c : ℂˣ) : ℂ) = χ c :=
  rfl
theorem continuous_units_mk0 {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x ↦ Units.mk0 (f x) (h x) := by
  refine Units.continuous_iff.2 ⟨hf, ?_⟩
  have e : (fun x ↦ ((Units.mk0 (f x) (h x))⁻¹ : ℂˣ).val) = fun x ↦ (f x)⁻¹ := by
    funext x
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [e]
  exact hf.inv₀ h
theorem continuous_ideleModule_val :
    Continuous fun c : IdeleClassGroup K ↦ (IdeleClassGroup.ideleModule K c : ℝ) :=
  continuous_subtype_val.comp (IdeleClassGroup.continuous_ideleModule K)
def modulePow (s : ℂ) : QuasiCharacter K where
  toFun c := Units.mk0 (Complex.exp (s * Real.log (IdeleClassGroup.ideleModule K c : ℝ)))
    (Complex.exp_ne_zero _)
  map_one' := by
    ext
    simp
  map_mul' c d := by
    ext
    simp only [map_mul, Positive.val_mul, Units.val_mk0, Units.val_mul]
    rw [Real.log_mul (IdeleClassGroup.ideleModule K c).2.ne' (IdeleClassGroup.ideleModule K d).2.ne',
      Complex.ofReal_add, mul_add, Complex.exp_add]
  continuous_toFun := continuous_units_mk0
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_ideleModule_val.log fun c ↦ (IdeleClassGroup.ideleModule K c).2.ne'))))
    fun _ ↦ Complex.exp_ne_zero _
variable (ψ : QuasiCharacter K)
end QuasiCharacter
end
end GroundTheory.Global


