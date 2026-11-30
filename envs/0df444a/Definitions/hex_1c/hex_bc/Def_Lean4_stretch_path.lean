-- Prove2me | Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
-- name    : Lean4_stretch_path
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:21:09.548538+00:00
-- url     : https://prove2.me/theorems/1cbcf983-d2ed-5909-a494-01d5c6724aba
-- title:
--   stretch path
-- statement:
--   Definitions and structural lemmas for stretch path, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/stretch_path.lean

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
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
import Theorems.hex_ce.hex_88.Thm_monotone_path_bounded
import Theorems.hex_d5.hex_a1.Thm_unitIAux_double_mem_I
import Theorems.hex_1b.hex_36.Thm_unitIAux_double_sub_one_mem_I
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
open unitIAux
open scoped unitInterval
namespace Dipath
lemma double_mem_I_of_bounded {t₀ t₁ : I} (t : I) (γ : Dipath t₀ t₁) (ht₁ : ↑t₁ ≤ (2⁻¹ : ℝ)) : 2 * (γ t : ℝ) ∈ I :=
  double_mem_I $ le_trans (monotone_path_bounded γ.dipath_toPath t).2 (ht₁)
def stretch_up_path {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₁ : ↑t₁ ≤ (2⁻¹ : ℝ)) : Path
  (⟨2 * ↑t₀, by { rw [←γ.source']; exact double_mem_I_of_bounded 0 γ ht₁ }⟩ : I)
  ⟨2 * ↑t₁, double_mem_I ht₁⟩ where
    toContinuousMap := ⟨fun t => ⟨2 * (γ t : ℝ), double_mem_I_of_bounded t γ ht₁⟩,
      Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp γ.continuous)) _⟩
    source' := by simp [γ.source']
    target' := by simp [γ.target']
lemma isDipath_stretch_up {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₁ : ↑t₁ ≤ (2⁻¹ : ℝ)) :
  IsDipath (stretch_up_path γ ht₁) := by
  intros x y hxy
  unfold stretch_up_path
  simp
  exact γ.dipath_toPath hxy
def stretch_up {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₁ : ↑t₁ ≤ (2⁻¹ : ℝ)) : Dipath
  (⟨2 * ↑t₀, by { rw [←γ.source']; exact double_mem_I_of_bounded 0 γ ht₁ }⟩ : I)
  ⟨2 * ↑t₁, double_mem_I ht₁⟩ where
    toPath := stretch_up_path γ ht₁
    dipath_toPath := isDipath_stretch_up γ ht₁
lemma double_sub_one_mem_I_of_bounded {t₀ t₁ : I} (t : I) (γ : Dipath t₀ t₁) (ht₀ : (2⁻¹ : ℝ) ≤ ↑t₀)
 : 2 * (γ t : ℝ) - 1 ∈ I :=
  double_sub_one_mem_I $ le_trans ht₀ (monotone_path_bounded γ.dipath_toPath t).1
def stretch_down_path {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₀ : (2⁻¹ : ℝ) ≤ ↑t₀) : Path
  (⟨2 * ↑t₀ - 1, double_sub_one_mem_I ht₀⟩ : I)
  ⟨2 * ↑t₁ - 1, by { rw [←γ.target']; exact double_sub_one_mem_I_of_bounded 1 γ ht₀ }⟩ where
    toContinuousMap := ⟨fun t => ⟨2 * (γ t : ℝ) - 1, double_sub_one_mem_I_of_bounded t γ ht₀⟩,
      Continuous.subtype_mk
        ((continuous_const.mul (continuous_subtype_val.comp γ.continuous)).sub continuous_const) _⟩
    source' := by simp [γ.source']
    target' := by simp [γ.target']
lemma isDipath_stretch_down {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₀ : (2⁻¹ : ℝ) ≤ ↑t₀) :
  IsDipath (stretch_down_path γ ht₀) := by
  intros x y hxy
  unfold stretch_down_path
  simp
  exact γ.dipath_toPath hxy
def stretch_down {t₀ t₁ : I} (γ : Dipath t₀ t₁) (ht₀ : (2⁻¹ : ℝ) ≤ ↑t₀) : Dipath
  (⟨2 * ↑t₀ - 1, double_sub_one_mem_I ht₀⟩ : I)
  ⟨2 * ↑t₁ - 1, by { rw [←γ.target']; exact double_sub_one_mem_I_of_bounded 1 γ ht₀ }⟩ where
    toPath := stretch_down_path γ ht₀
    dipath_toPath := isDipath_stretch_down γ ht₀
end Dipath


