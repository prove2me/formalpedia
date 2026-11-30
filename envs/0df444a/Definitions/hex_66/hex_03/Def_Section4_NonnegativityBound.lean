-- Prove2me | Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
-- name    : Section4_NonnegativityBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:09:00.781261+00:00
-- url     : https://prove2.me/theorems/66031547-e721-4ddc-8527-db70b06a7e35
-- title:
--   Nonnegativity Bound
-- statement:
--   Definitions and structural lemmas for Nonnegativity Bound, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_e0.hex_2a.Thm_Section4_RealForms_FiniteDetermination_exists_nonnegativity_bound_levelOne
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart
attribute [local simp] Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
namespace Section4.RealForms
open UpperHalfPlane
namespace NonnegativityBound
theorem qExpansion_mul_coeff_im_eq_zero {F G : Type*} [FunLike F ℍ ℂ]
    [FunLike G ℍ ℂ] {a b : ℤ} [ModularFormClass F 𝒮ℒ a]
    [ModularFormClass G 𝒮ℒ b] (f : F) (g : G)
    (hf : HasRealQExpansionAt 1 f) (hg : HasRealQExpansionAt 1 g) (n : ℕ) :
    ((qExpansion 1 ((⇑f * ⇑g : ℍ → ℂ))).coeff n).im = 0 := by
  have hf' (m : ℕ) : ((qExpansion 1 (⇑f : ℍ → ℂ)).coeff m).im = 0 := hf m
  have hg' (m : ℕ) : ((qExpansion 1 (⇑g : ℍ → ℂ)).coeff m).im = 0 := hg m
  rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_mul]
  simp [Complex.mul_im, hf', hg']
noncomputable def realModularMul {a b : ℤ}
    (f : RealModularForm a) (g : RealModularForm b) : RealModularForm (a + b) := by
  refine ⟨(f.1).mul g.1, ?_⟩
  intro n
  exact qExpansion_mul_coeff_im_eq_zero f.1 g.1 f.property g.property n
noncomputable def realCuspMul {a b : ℤ}
    (f : RealCuspForm a) (g : RealModularForm b) : RealCuspForm (a + b) := by
  refine ⟨(f.1).mulModularForm g.1, ?_⟩
  intro n
  exact qExpansion_mul_coeff_im_eq_zero f.1 g.1 f.property g.property n
noncomputable def realModularMcast {a b : ℤ} (hab : a = b)
    (f : RealModularForm a) : RealModularForm b := by
  refine ⟨ModularForm.mcast hab f.1, ?_⟩
  intro n
  change ((qExpansion 1 (f.1 : ℍ → ℂ)).coeff n).im = 0
  exact f.property n
noncomputable def realCuspMcast {a b : ℤ} (hab : a = b)
    (f : RealCuspForm a) : RealCuspForm b := by
  refine ⟨CuspForm.mcast hab f.1, ?_⟩
  intro n
  change ((qExpansion 1 (f.1 : ℍ → ℂ)).coeff n).im = 0
  exact f.property n
noncomputable def realEisensteinEven (k : ℕ) (hk3 : 3 ≤ k) (hkeven : Even k) :
    RealModularForm (k : ℤ) := by
  refine ⟨ModularForm.E hk3, ?_⟩
  intro n
  rw [EisensteinSeries.E_qExpansion_coeff hk3 hkeven]
  split_ifs <;> simp
noncomputable def realE₄ : RealModularForm 4 :=
  realEisensteinEven 4 (by norm_num) ⟨2, rfl⟩
noncomputable def realE₆ : RealModularForm 6 :=
  realEisensteinEven 6 (by norm_num) ⟨3, rfl⟩
noncomputable def realE₄Cube : RealModularForm 12 :=
  realModularMcast (by norm_num)
    (realModularMul (realModularMul realE₄ realE₄) realE₄)
noncomputable def realE₆Sq : RealModularForm 12 :=
  realModularMcast (by norm_num) (realModularMul realE₆ realE₆)
noncomputable def realDiscriminantCandidate : RealModularForm 12 :=
  (1 / 1728 : ℝ) • (realE₄Cube - realE₆Sq)
theorem discriminant_hasRealQExpansion :
    HasRealQExpansionAt 1 CuspForm.discriminant := by
  have hfun : (CuspForm.discriminant : ℍ → ℂ) =
      (realDiscriminantCandidate.1 : ℍ → ℂ) := by
    funext z
    have hE₄ : realE₄Cube.1 z = ModularForm.E₄ z ^ 3 := by
      change (ModularForm.E₄ z * ModularForm.E₄ z) * ModularForm.E₄ z = _
      ring
    have hE₆ : realE₆Sq.1 z = ModularForm.E₆ z ^ 2 := by
      change ModularForm.E₆ z * ModularForm.E₆ z = _
      ring
    have hcandidate : realDiscriminantCandidate.1 z =
        ((1 / 1728 : ℝ) : ℂ) * (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) := by
      change ((1 / 1728 : ℝ) : ℂ) * (realE₄Cube.1 z - realE₆Sq.1 z) = _
      rw [hE₄, hE₆]
    change ModularForm.discriminant z = _
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    rw [hcandidate]
    push_cast
    ring
  intro n
  rw [hfun]
  exact realDiscriminantCandidate.property n
noncomputable def realDiscriminant : RealCuspForm 12 :=
  ⟨CuspForm.discriminant, discriminant_hasRealQExpansion⟩
def IsNonnegativityBound (k N : ℕ) : Prop :=
  ∀ f : NormalizedRealModularForm (k : ℤ),
    (∀ n, 1 ≤ n → n ≤ N → 0 ≤ NormalizedRealModularForm.coeff f n) →
      ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n
theorem isNonnegativityBound_mono {k N M : ℕ} (hNM : N ≤ M)
    (hN : IsNonnegativityBound k N) : IsNonnegativityBound k M := by
  intro f hM
  exact hN f fun n hnpos hnN ↦ hM n hnpos (hnN.trans hNM)
theorem exists_positive_bound (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    ∃ N : ℕ, 0 < N ∧ IsNonnegativityBound k N := by
  obtain ⟨N, hN⟩ :=
    FiniteDetermination.exists_nonnegativity_bound_levelOne k hkpos hk4
  exact ⟨N + 1, Nat.zero_lt_succ N,
    isNonnegativityBound_mono (Nat.le_succ N) hN⟩
noncomputable def A (k : ℕ) : ℕ := by
  classical
  exact if h : 0 < k ∧ k % 4 = 0 then
    Nat.find (exists_positive_bound k h.1 h.2)
  else 1
def FirstNegativeAt {k : ℤ} (f : RealModularForm k) (n : ℕ) : Prop :=
  RealModularForm.coeff f n < 0 ∧
    ∀ m, m < n → 0 ≤ RealModularForm.coeff f m
def NormalizedFirstNegativeAt {k : ℤ} (f : NormalizedRealModularForm k) (n : ℕ) : Prop :=
  FirstNegativeAt f.1 n
def HasNegativeNormalizedForm (k : ℕ) : Prop :=
  ∃ f : NormalizedRealModularForm (k : ℤ), ∃ n, NormalizedRealModularForm.coeff f n < 0
def normalizedFirstNegativeIndices (k : ℕ) : Set ℕ :=
  {n | ∃ f : NormalizedRealModularForm (k : ℤ), NormalizedFirstNegativeAt f n}
def firstNegativeIndices (k : ℕ) : Set ℕ :=
  {n | ∃ f : RealModularForm (k : ℤ), FirstNegativeAt f n}
end NonnegativityBound
end Section4.RealForms


