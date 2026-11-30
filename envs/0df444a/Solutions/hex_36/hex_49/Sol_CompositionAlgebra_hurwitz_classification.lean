-- Prove2me | solution 1 for CompositionAlgebra.hurwitz_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:01:44.662065+00:00
-- url     : https://prove2.me/submissions/8bf9b56f-7c2c-48e2-afb5-fd92c8459626

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Theorems.hex_10.hex_04.Thm_CompositionAlgebra_CompEmb_finrank_range
import Theorems.hex_10.hex_8d.Thm_CompositionAlgebra_CompEmb_range_congr
import Theorems.hex_47.hex_1d.Thm_CompositionAlgebra_CompEmb_toEquiv_isCompIso
import Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm
import Theorems.hex_5c.hex_80.Thm_CompositionAlgebra_CompEmb_range_double
import Theorems.hex_f5.hex_2d.Thm_Complex_finrank_comp
import Theorems.hex_93.hex_7e.Thm_CompositionAlgebra_cdComplexEquiv_isCompIso
import Theorems.hex_6b.hex_e0.Thm_CompositionAlgebra_cdQuaternionEquiv_isCompIso
import Theorems.hex_c3.hex_66.Thm_CompositionAlgebra_cdRealEquiv_isCompIso
import Theorems.hex_81.hex_2d.Thm_CompositionAlgebra_exists_unit_orthogonal
import Theorems.hex_21.hex_4d.Thm_CompositionAlgebra_finrank_eq_one_or_two_or_four_or_eight
import Theorems.hex_31.hex_58.Thm_Octonion_finrank_comp
import Theorems.hex_19.hex_c8.Thm_Quaternion_finrank_comp
import Theorems.hex_47.hex_20.Thm_Real_finrank_comp


set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
namespace CompositionAlgebra
theorem _root_.solution :
    (∃ f : C ≃ₗ[ℝ] ℝ, IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] ℂ, IsCompIso f) ∨
      (∃ f : C ≃ₗ[ℝ] ℍ[ℝ], IsCompIso f) ∨ (∃ f : C ≃ₗ[ℝ] Octonion, IsCompIso f) := by
  -- `A₀ = ℝ ∙ 1`, named by `realCompEmb`.
  set f0 : CompEmb ℝ C := realCompEmb with hf0
  by_cases h0 : LinearMap.range f0.toLinearMap = ⊤
  · exact Or.inl ⟨(f0.toEquiv h0).symm, (f0.toEquiv_isCompIso h0).symm⟩
  obtain ⟨u1, hu1, hnu1⟩ := exists_unit_orthogonal h0
  -- `A₁ = double A₀ u₁`, named by `CD ℝ ≃ ℂ`.
  set f1 : CompEmb ℂ C :=
    (f0.double hu1 hnu1).congr cdRealEquiv.symm cdRealEquiv_isCompIso.symm with hf1
  have hr1 : LinearMap.range f1.toLinearMap = double (LinearMap.range f0.toLinearMap) u1 := by
    rw [hf1, CompEmb.range_congr, CompEmb.range_double]
  by_cases h1 : LinearMap.range f1.toLinearMap = ⊤
  · exact Or.inr (Or.inl ⟨(f1.toEquiv h1).symm, (f1.toEquiv_isCompIso h1).symm⟩)
  obtain ⟨u2, hu2, hnu2⟩ := exists_unit_orthogonal h1
  -- `A₂ = double A₁ u₂`, named by `CD ℂ ≃ ℍ`.
  set f2 : CompEmb ℍ[ℝ] C :=
    (f1.double hu2 hnu2).congr cdComplexEquiv.symm cdComplexEquiv_isCompIso.symm with hf2
  by_cases h2 : LinearMap.range f2.toLinearMap = ⊤
  · exact Or.inr (Or.inr (Or.inl ⟨(f2.toEquiv h2).symm, (f2.toEquiv_isCompIso h2).symm⟩))
  obtain ⟨u3, hu3, hnu3⟩ := exists_unit_orthogonal h2
  -- `A₃ = double A₂ u₃`, named by `CD ℍ ≃ 𝕆`.  This one cannot be proper.
  set f3 : CompEmb Octonion C :=
    (f2.double hu3 hnu3).congr cdQuaternionEquiv.symm cdQuaternionEquiv_isCompIso.symm with hf3
  have h3 : LinearMap.range f3.toLinearMap = ⊤ := by
    have hdim : Module.finrank ℝ (LinearMap.range f3.toLinearMap) = 8 := by
      rw [CompEmb.finrank_range, Octonion.finrank_comp]
    have hle : 8 ≤ Module.finrank ℝ C := by
      rw [← hdim]
      exact Submodule.finrank_le _
    have hC : Module.finrank ℝ C = 8 := by
      rcases finrank_eq_one_or_two_or_four_or_eight (C := C) with h | h | h | h <;> omega
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim, hC])
  exact Or.inr (Or.inr (Or.inr ⟨(f3.toEquiv h3).symm, (f3.toEquiv_isCompIso h3).symm⟩))
end CompositionAlgebra
