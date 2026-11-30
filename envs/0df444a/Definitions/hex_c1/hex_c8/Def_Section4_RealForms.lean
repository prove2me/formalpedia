-- Prove2me | Definitions.hex_c1.hex_c8.Def_Section4_RealForms
-- name    : Section4_RealForms
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:45:26.223712+00:00
-- url     : https://prove2.me/theorems/c1c81583-b697-4edf-bc12-78fc032ba3fc
-- title:
--   Real Forms
-- statement:
--   Definitions and structural lemmas for Real Forms, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace Section4.RealForms
open UpperHalfPlane
def HasRealQExpansionAt {F : Type*} [FunLike F ℍ ℂ] (h : ℝ) (f : F) : Prop :=
  ∀ n : ℕ, ((qExpansion h f).coeff n).im = 0
noncomputable def realQCoeffAt {F : Type*} [FunLike F ℍ ℂ]
    (h : ℝ) (f : F) (n : ℕ) : ℝ :=
  ((qExpansion h f).coeff n).re
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
def realModularFormSubmodule (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Submodule ℝ (ModularForm Γ k) where
  carrier := {f | HasRealQExpansionAt h f}
  zero_mem' n := by
    change ((qExpansion h (0 : ℍ → ℂ)).coeff n).im = 0
    rw [qExpansion_zero]
    simp
  add_mem' {f g} hf hg n := by
    change ((qExpansion h (⇑f + ⇑g)).coeff n).im = 0
    rw [ModularForm.qExpansion_add hh hΓ]
    simp [hf n, hg n]
  smul_mem' r f hf n := by
    change ((qExpansion h ((r : ℂ) • (f : ℍ → ℂ))).coeff n).im = 0
    rw [ModularForm.qExpansion_smul hh hΓ]
    simp [hf n]
def realCuspFormSubmodule (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Submodule ℝ (CuspForm Γ k) where
  carrier := {f | HasRealQExpansionAt h f}
  zero_mem' n := by
    change ((qExpansion h (0 : ℍ → ℂ)).coeff n).im = 0
    rw [qExpansion_zero]
    simp
  add_mem' {f g} hf hg n := by
    change ((qExpansion h (⇑f + ⇑g)).coeff n).im = 0
    rw [ModularForm.qExpansion_add hh hΓ]
    simp [hf n, hg n]
  smul_mem' r f hf n := by
    change ((qExpansion h ((r : ℂ) • (f : ℍ → ℂ))).coeff n).im = 0
    rw [ModularForm.qExpansion_smul hh hΓ]
    simp [hf n]
@[simp] theorem mem_realModularFormSubmodule (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f : ModularForm Γ k) :
    f ∈ realModularFormSubmodule Γ k h hh hΓ ↔ HasRealQExpansionAt h f :=
  Iff.rfl
@[simp] theorem mem_realCuspFormSubmodule (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f : CuspForm Γ k) :
    f ∈ realCuspFormSubmodule Γ k h hh hΓ ↔ HasRealQExpansionAt h f :=
  Iff.rfl
abbrev RealModularForm (k : ℤ) :=
  realModularFormSubmodule 𝒮ℒ k 1 one_pos one_mem_strictPeriods_SL
abbrev RealCuspForm (k : ℤ) :=
  realCuspFormSubmodule 𝒮ℒ k 1 one_pos one_mem_strictPeriods_SL
namespace RealModularForm
variable {k : ℤ}
noncomputable def coeff (f : RealModularForm k) (n : ℕ) : ℝ :=
  realQCoeffAt 1 (f : ModularForm 𝒮ℒ k) n
noncomputable def coeffLinear (n : ℕ) : RealModularForm k →ₗ[ℝ] ℝ where
  toFun f := coeff f n
  map_add' f g := by
    change ((qExpansion 1 (⇑(f : ModularForm 𝒮ℒ k) + ⇑(g : ModularForm 𝒮ℒ k))).coeff n).re = _
    rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL]
    simp [coeff, realQCoeffAt]
  map_smul' r f := by
    change ((qExpansion 1 ((r : ℂ) • ⇑(f : ModularForm 𝒮ℒ k))).coeff n).re = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp [coeff, realQCoeffAt]
@[simp] theorem coeffLinear_apply (n : ℕ) (f : RealModularForm k) :
    coeffLinear n f = coeff f n :=
  rfl
theorem ext {f g : RealModularForm k} (hfg : ∀ n, coeff f n = coeff g n) : f = g := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL]
  change qExpansion 1 (⇑(f : ModularForm 𝒮ℒ k) - ⇑(g : ModularForm 𝒮ℒ k)) = 0
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  apply sub_eq_zero.mpr
  ext n
  apply Complex.ext
  · simpa [coeff, realQCoeffAt] using hfg n
  · rw [f.property n, g.property n]
noncomputable instance finiteDimensional : FiniteDimensional ℝ (RealModularForm k) := by
  let _ : FiniteDimensional ℝ (ModularForm 𝒮ℒ k) :=
    FiniteDimensional.trans ℝ ℂ (ModularForm 𝒮ℒ k)
  infer_instance
end RealModularForm
namespace RealCuspForm
variable {k : ℤ}
noncomputable def coeff (f : RealCuspForm k) (n : ℕ) : ℝ :=
  realQCoeffAt 1 (f : CuspForm 𝒮ℒ k) n
noncomputable def coeffLinear (n : ℕ) : RealCuspForm k →ₗ[ℝ] ℝ where
  toFun f := coeff f n
  map_add' f g := by
    change ((qExpansion 1 (⇑(f : CuspForm 𝒮ℒ k) + ⇑(g : CuspForm 𝒮ℒ k))).coeff n).re = _
    rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL]
    simp [coeff, realQCoeffAt]
  map_smul' r f := by
    change ((qExpansion 1 ((r : ℂ) • ⇑(f : CuspForm 𝒮ℒ k))).coeff n).re = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp [coeff, realQCoeffAt]
@[simp] theorem coeffLinear_apply (n : ℕ) (f : RealCuspForm k) :
    coeffLinear n f = coeff f n :=
  rfl
noncomputable def toRealModularForm : RealCuspForm k →ₗ[ℝ] RealModularForm k where
  toFun f := ⟨CuspForm.toModularFormₗ (f : CuspForm 𝒮ℒ k), f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add CuspForm.toModularFormₗ (f : CuspForm 𝒮ℒ k) g
  map_smul' r f := by
    apply Subtype.ext
    simp
noncomputable instance finiteDimensional : FiniteDimensional ℝ (RealCuspForm k) := by
  let _ : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) :=
    FiniteDimensional.of_injective CuspForm.toModularFormₗ
      CuspForm.toModularFormₗ_injective
  let _ : FiniteDimensional ℝ (CuspForm 𝒮ℒ k) :=
    FiniteDimensional.trans ℝ ℂ (CuspForm 𝒮ℒ k)
  infer_instance
namespace Coordinates
noncomputable section
abbrev dimension (k : ℤ) : ℕ := Module.finrank ℝ (RealCuspForm k)
abbrev Space (k : ℤ) := Fin (dimension k) → ℝ
noncomputable def toForm (k : ℤ) : Space k ≃ₗ[ℝ] RealCuspForm k :=
  (Module.finBasis ℝ (RealCuspForm k)).equivFun.symm
noncomputable def ofForm (k : ℤ) : RealCuspForm k ≃ₗ[ℝ] Space k :=
  (toForm k).symm
noncomputable def coeffLinear (n : ℕ) : Space k →ₗ[ℝ] ℝ :=
  (RealCuspForm.coeffLinear n).comp (toForm k).toLinearMap
noncomputable def coeffContinuous (n : ℕ) : Space k →L[ℝ] ℝ :=
  (coeffLinear n).toContinuousLinearMap
end
end Coordinates
end RealCuspForm
def NormalizedRealModularForm (k : ℤ) :=
  {f : RealModularForm k // RealModularForm.coeff f 0 = 1}
namespace NormalizedRealModularForm
variable {k : ℤ}
noncomputable def coeff (f : NormalizedRealModularForm k) (n : ℕ) : ℝ :=
  RealModularForm.coeff f.1 n
end NormalizedRealModularForm
end Section4.RealForms


