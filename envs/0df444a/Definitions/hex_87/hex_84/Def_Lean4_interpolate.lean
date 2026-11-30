-- Prove2me | Definitions.hex_87.hex_84.Def_Lean4_interpolate
-- name    : Lean4_interpolate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:21:03.334854+00:00
-- url     : https://prove2.me/theorems/878461f5-986c-58ba-8f8d-fc5d95778a29
-- title:
--   interpolate
-- statement:
--   Definitions and structural lemmas for interpolate, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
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
universe u
section
lemma interp_mem_I (T a b : I) : (σ T : ℝ) * ↑a + ↑T * ↑b ∈ I := by
    constructor

    calc (0 : ℝ)
        _ = ↑(σ T) * 0 + ↑T * 0 := by simp
        _ ≤ ↑(σ T) * a + ↑T * 0 := add_le_add_left (mul_le_mul (le_refl (σ T : ℝ)) a.2.1 (le_refl 0) (σ T).2.1) (↑T * 0)
        _ ≤ ↑(σ T) * a + ↑T * b := add_le_add_right (mul_le_mul (le_refl ↑T) b.2.1 (le_refl 0) T.2.1) (↑(σ T) * ↑a)

    calc (σ T : ℝ) * ↑a + ↑T * ↑b
        _ ≤ ↑(σ T) * 1 + ↑T * ↑b  := add_le_add_left (mul_le_mul (le_refl (σ T : ℝ)) a.2.2 a.2.1 (σ T).2.1) (↑T * ↑b)
        _ ≤ ↑(σ T) * 1 + ↑T * 1   := add_le_add_right (mul_le_mul (le_refl ↑T) b.2.2 b.2.1 T.2.1) (↑(σ T) * 1)
        _ = 1                     := by simp
lemma interp_const_le_of_le_of_le {a b T₀ T₁ : I} (hab : a ≤ b) (hT : T₀ ≤ T₁) :
  ((σ T₀ : ℝ) * ↑a + ↑T₀ * ↑b) ≤ (σ T₁ : ℝ) * ↑a + ↑T₁ * ↑b := by
  have h₁ : (T₀ : ℝ) * (b - a) ≤ T₁ * (b - a) := mul_le_mul_of_nonneg_right hT (sub_nonneg_of_le hab)

  calc (1 - T₀ : ℝ) * (a : ℝ) + (T₀ : ℝ) * (b : ℝ)
      _ = (a : ℝ) + ↑T₀ * (b - a)                        := by ring
      _ ≤ ↑a + ↑T₁ * (b - a)                             := add_le_add_right h₁ a
      _ = (1 - T₁ : ℝ) * (a : ℝ) + (T₁ : ℝ) * (b : ℝ)   := by ring
def interpolate_const (a b : I) : C(I, I) where
  toFun := fun t => ⟨_, interp_mem_I t a b⟩
def directed_interpolate_const {a b : I} (h : a ≤ b) : D(I, I) where
  toContinuousMap := interpolate_const a b
  directed_toFun := fun _ _ _ hγ _ _ hxy => interp_const_le_of_le_of_le h (hγ hxy)
variable (f g : C(I, I))
def interpolate : C(I × I, I) where
  toFun := fun t => ⟨(σ t.1 : ℝ) * (f t.2) + t.1 * (g t.2), interp_mem_I t.1 (f t.2) (g t.2)⟩
end
section
variable (f g : D(I, I))
end


