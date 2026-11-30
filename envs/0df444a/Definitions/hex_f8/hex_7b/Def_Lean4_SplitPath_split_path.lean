-- Prove2me | Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
-- name    : Lean4_SplitPath_split_path
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:22:05.161248+00:00
-- url     : https://prove2.me/theorems/f87b2861-0fc7-586d-9df5-a44b6a2b5a32
-- title:
--   split path
-- statement:
--   Definitions and structural lemmas for split path, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_path.lean

import Definitions.hex_87.hex_84.Def_Lean4_interpolate
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I
import Theorems.hex_cf.hex_5c.Thm_unitIAux_double_pos_of_pos
import Theorems.hex_ba.hex_0f.Thm_unitIAux_double_sigma_pos_of_lt_one
import Theorems.hex_ad.hex_52.Thm_unitIAux_le_one
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe


set_option autoImplicit true
open scoped unitInterval
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
namespace SplitPath
def FirstPart (γ : Path x₀ x₁) (T : I) : Path x₀ (γ T) where
  toFun := fun t => γ ⟨(T : ℝ) * ↑t, unitInterval.mul_mem T.2 t.2⟩
  source' := by simp [γ.source']
  target' := by simp
def SecondPart (γ : Path x₀ x₁) (T : I) : Path (γ T) x₁ where
  toFun := fun t => γ ⟨(σ T : ℝ) * ↑t + ↑T, interp_left_mem_I T t⟩
  source' := by simp
  target' := by simp [γ.target']
def trans_reparam (T t : I) : ℝ :=
if (t : ℝ) ≤ (T : ℝ) then
  t / (2 * T)
else
  (1 + t - 2*T) / (2 * (1-T))
@[continuity]
lemma continuous_trans_reparam {T : I} (hT₀ : 0 < T) (hT₁ : T < 1) : Continuous (trans_reparam T) := by
  refine' continuous_if_le _ _ (Continuous.continuousOn _) (Continuous.continuousOn _) _
  · continuity
  · continuity
  · continuity
  · continuity
  intro x hx
  apply (div_eq_div_iff (ne_of_gt (unitIAux.double_pos_of_pos hT₀)) (ne_of_gt (unitIAux.double_sigma_pos_of_lt_one hT₁))).mpr
  simp [hx]
  ring
lemma trans_reparam_mem_I (t : I) {T : I} (hT₀ : 0 < T) (hT₁ : T < 1): trans_reparam T t ∈ I := by
  unfold trans_reparam
  split
  case isTrue h₀ =>
    constructor
    · exact div_nonneg t.2.1 (le_of_lt (unitIAux.double_pos_of_pos hT₀))
    · apply (div_le_one (unitIAux.double_pos_of_pos hT₀)).mpr
      have : 0 < (T : ℝ) := hT₀
      have : (T : ℝ) ≤ (2 * T : ℝ) := by linarith only [this]
      apply le_trans h₀ this
  case isFalse h₀ =>
    constructor
    · apply div_nonneg _ (le_of_lt (unitIAux.double_sigma_pos_of_lt_one hT₁))
      linarith [unitIAux.double_sigma_pos_of_lt_one hT₁]
    · exact (div_le_one (unitIAux.double_sigma_pos_of_lt_one hT₁)).mpr (by
      linarith only [unitInterval.le_one t])
lemma trans_reparam_zero (T : I) : trans_reparam T 0 = 0 := by
  unfold trans_reparam
  simp
  intro hT
  linarith [unitInterval.nonneg T]
lemma trans_reparam_one {T : I} (hT₁ : T < 1): trans_reparam T 1 = 1 := by
  unfold trans_reparam
  split_ifs
  case pos h =>
    exfalso
    exact lt_irrefl T (lt_of_lt_of_le hT₁ (Subtype.coe_le_coe.mp h))
  case neg h =>
    apply (div_eq_one_iff_eq _).mpr
    · show (1 : ℝ) + 1 - 2 * T = 2 * (1 - T)
      ring
    · simp
      have h₁ : T ≠ 1 := ne_of_lt hT₁
      exact fun h₂ => h₁ (Subtype.coe_inj.mp ((sub_eq_zero.mp h₂).symm))
end SplitPath


