-- Prove2me | Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- name    : GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:42:13.976288+00:00
-- url     : https://prove2.me/theorems/057cef83-b904-4895-b9c7-7a48befef61f
-- title:
--   Quasi Character Decomposition
-- statement:
--   Definitions and structural lemmas for Quasi Character Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_de.hex_09.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_surjective
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_27.hex_1b.Thm_GroundTheory_Global_IdeleGroup_ideleModule_surjective
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_QuasiCharacter_exists_norm_eq_rpow
import Theorems.hex_ff.hex_f0.Thm_GroundTheory_Global_QuasiCharacter_modulePow_add
import Theorems.hex_f1.hex_cf.Thm_GroundTheory_Global_QuasiCharacter_modulePow_zero
import Theorems.hex_42.hex_2a.Thm_GroundTheory_Global_QuasiCharacter_norm_modulePow_ofReal
import Theorems.hex_87.hex_59.Thm_GroundTheory_Global_QuasiCharacter_norm_ofUnitary
import Theorems.hex_86.hex_9f.Thm_GroundTheory_Global_QuasiCharacter_ofUnitary_injective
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
attribute [local simp] GroundTheory.Global.QuasiCharacter.modulePow_zero
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
open NumberField
namespace GroundTheory.Global
noncomputable section
namespace QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
def toUnitary (ψ : QuasiCharacter K) (h : ∀ c, ‖((ψ c : ℂˣ) : ℂ)‖ = 1) : HeckeCharacter K where
  toFun c := ⟨((ψ c : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (h c)⟩
  map_one' := Circle.ext (by simp)
  map_mul' c d := Circle.ext (by simp only [map_mul, Units.val_mul]; rfl)
  continuous_toFun := (Units.continuous_val.comp ψ.continuous).subtype_mk _
theorem ofUnitary_toUnitary (ψ : QuasiCharacter K) (h : ∀ c, ‖((ψ c : ℂˣ) : ℂ)‖ = 1) :
    ofUnitary (toUnitary ψ h) = ψ := by
  ext c
  rfl
theorem mul_modulePow_zero (ψ : QuasiCharacter K) : ψ * modulePow (0 : ℂ) = ψ := by
  ext c
  simp
theorem norm_ofUnitary_mul_modulePow (χ : HeckeCharacter K) (σ : ℝ) (c : IdeleClassGroup K) :
    ‖(((ofUnitary χ * modulePow (σ : ℂ) : QuasiCharacter K) c : ℂˣ) : ℂ)‖ =
      (IdeleClassGroup.ideleModule K c : ℝ) ^ σ := by
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul, norm_ofUnitary, one_mul,
    norm_modulePow_ofReal]
theorem exists_ofUnitary_mul_modulePow (ψ : QuasiCharacter K) :
    ∃ (χ : HeckeCharacter K) (σ : ℝ), ofUnitary χ * modulePow (σ : ℂ) = ψ := by
  obtain ⟨σ, hσ⟩ := ψ.exists_norm_eq_rpow
  have h : ∀ c, ‖(((ψ * modulePow (-(σ : ℂ)) : QuasiCharacter K) c : ℂˣ) : ℂ)‖ = 1 := by
    intro c
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul, hσ, ← Complex.ofReal_neg,
      norm_modulePow_ofReal, ← Real.rpow_add (IdeleClassGroup.ideleModule K c).2, add_neg_cancel,
      Real.rpow_zero]
  refine ⟨toUnitary _ h, σ, ?_⟩
  rw [ofUnitary_toUnitary, mul_assoc, ← modulePow_add, neg_add_cancel, mul_modulePow_zero]
theorem eq_of_ofUnitary_mul_modulePow_eq {χ χ' : HeckeCharacter K} {σ σ' : ℝ}
    (h : ofUnitary χ * modulePow (σ : ℂ) = ofUnitary χ' * modulePow (σ' : ℂ)) :
    χ = χ' ∧ σ = σ' := by
  obtain ⟨c, hc⟩ := IdeleClassGroup.ideleModule_surjective K ⟨Real.exp 1, Real.exp_pos 1⟩
  have hn := congrArg (fun ψ : QuasiCharacter K ↦ ‖((ψ c : ℂˣ) : ℂ)‖) h
  simp only [norm_ofUnitary_mul_modulePow, hc] at hn
  rw [Real.exp_one_rpow, Real.exp_one_rpow] at hn
  have hσ : σ = σ' := Real.exp_injective hn
  subst hσ
  refine ⟨ofUnitary_injective (ContinuousMonoidHom.ext fun c ↦ Units.ext ?_), rfl⟩
  have hc := congrArg (fun ψ : QuasiCharacter K ↦ ((ψ c : ℂˣ) : ℂ)) h
  simp only [ContinuousMonoidHom.mul_apply, Units.val_mul] at hc
  exact mul_right_cancel₀ (modulePow (σ : ℂ) c).ne_zero hc
def ofUnitaryMulModulePow : HeckeCharacter K × Multiplicative ℝ →* QuasiCharacter K where
  toFun p := ofUnitary p.1 * modulePow ((p.2.toAdd : ℝ) : ℂ)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, toAdd_one, Complex.ofReal_zero, mul_modulePow_zero, map_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, Complex.ofReal_add, modulePow_add]
    exact mul_mul_mul_comm (ofUnitary p.1) (ofUnitary q.1) _ _
theorem ofUnitaryMulModulePow_bijective :
    Function.Bijective (ofUnitaryMulModulePow (K := K)) := by
  refine ⟨fun p q h ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := eq_of_ofUnitary_mul_modulePow_eq h
    exact Prod.ext h1 (Multiplicative.toAdd.injective h2)
  · obtain ⟨χ, σ, h⟩ := ψ.exists_ofUnitary_mul_modulePow
    exact ⟨(χ, Multiplicative.ofAdd σ), h⟩
variable (K) in

def unitaryDecomposition : QuasiCharacter K ≃* HeckeCharacter K × Multiplicative ℝ :=
  (MulEquiv.ofBijective _ ofUnitaryMulModulePow_bijective).symm
variable (ψ : QuasiCharacter K)
def unitaryPart : HeckeCharacter K := (unitaryDecomposition K ψ).1
def exponent : ℝ := (unitaryDecomposition K ψ).2.toAdd
end QuasiCharacter
end
end GroundTheory.Global


