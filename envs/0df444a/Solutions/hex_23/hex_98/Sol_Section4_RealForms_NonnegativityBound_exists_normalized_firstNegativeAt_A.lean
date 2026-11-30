-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:00:40.375799+00:00
-- url     : https://prove2.me/submissions/4ab150f2-7f29-4b25-bf2c-adcfb6ca28d3

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_42.hex_2b.Thm_Section4_RealForms_NonnegativityBound_A_pos
import Theorems.hex_60.hex_45.Thm_Section4_RealForms_NonnegativityBound_A_detects_nonnegativity
import Theorems.hex_67.hex_4e.Thm_Section4_RealForms_NonnegativityBound_not_isNonnegativityBound_of_lt_A
import Theorems.hex_c3.hex_6a.Thm_Section4_RealForms_NonnegativityBound_exists_firstNegativeAt
import Theorems.hex_f4.hex_58.Thm_Section4_RealForms_NonnegativityBound_normalized_firstNegativeAt_pos
import Theorems.hex_d9.hex_6f.Thm_Section4_RealForms_NonnegativityBound_normalized_firstNegativeAt_le_A
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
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
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hnontrivial : HasNegativeNormalizedForm k) :
    ∃ f : NormalizedRealModularForm (k : ℤ),
      NormalizedFirstNegativeAt f (A k) := by
  let a := A k
  by_cases haone : a = 1
  · obtain ⟨f, n, hn⟩ := hnontrivial
    obtain ⟨m, hm⟩ := exists_firstNegativeAt f.1 ⟨n, hn⟩
    have hmnorm : NormalizedFirstNegativeAt f m := hm
    have hmpos : 0 < m := normalized_firstNegativeAt_pos hmnorm
    have hmle : m ≤ a := by
      exact normalized_firstNegativeAt_le_A k hkpos hk4 hmnorm
    have hma : m = a := by omega
    exact ⟨f, by simpa [a, hma] using hmnorm⟩
  · have hapos : 0 < a := A_pos k
    have haone_lt : 1 < a := by omega
    have hpredpos : 0 < a - 1 := by omega
    have hpredlt : a - 1 < A k := by
      change a - 1 < a
      omega
    have hnot := not_isNonnegativityBound_of_lt_A k hkpos hk4 hpredpos hpredlt
    simp only [IsNonnegativityBound, not_forall, not_le] at hnot
    obtain ⟨f, hinitial, n, hnneg⟩ := hnot
    have haneg : NormalizedRealModularForm.coeff f a < 0 := by
      apply lt_of_not_ge
      intro hanonneg
      have hall := A_detects_nonnegativity k hkpos hk4 f (by
        intro m hmpos hmA
        by_cases hma : m = a
        · simpa [hma] using hanonneg
        · exact hinitial m hmpos (by omega))
      exact (not_lt_of_ge (hall n)) hnneg
    refine ⟨f, haneg, ?_⟩
    intro m hma
    by_cases hm0 : m = 0
    · subst m
      rw [f.property]
      norm_num
    · exact hinitial m (Nat.one_le_iff_ne_zero.mpr hm0) (by omega)
end Section4.RealForms.NonnegativityBound
