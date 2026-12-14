-- Prove2me | solution 1 for FourCubes.Minimum.minimum_line_component_square_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:40:59.894628+00:00
-- url     : https://prove2.me/submissions/b5b0074c-486a-4be1-bd29-5c10f29d4f00

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_65.hex_24.Thm_FourCubes_Minimum_component_zero_on_ideal_square
import Theorems.hex_f2.hex_ff.Thm_FourCubes_Minimum_minimum_line_homogeneous_factor_zero
import Theorems.hex_59.hex_98.Thm_FourCubes_Minimum_minimum_line_product_degree_split
import Theorems.hex_58.hex_dd.Thm_FourCubes_Minimum_minimum_origin_decomposes
import Theorems.hex_20.hex_f7.Thm_FourCubes_Minimum_minimum_zero_component_at_origin

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial




/-- A product of two ambient components can contribute only at the sum of
their seven grades. -/
private theorem minimum_wrong_degree_product {K : Type*} [Field K]
    (p q : MvPolynomial TestVariable K) (d e target : Fin 7 → ℕ)
    (h : d + e ≠ target) :
    weightedHomogeneousComponent minimumVariableWeight target
      (weightedHomogeneousComponent minimumVariableWeight d p *
        weightedHomogeneousComponent minimumVariableWeight e q) = 0 :=
  ((weightedHomogeneousComponent_isWeightedHomogeneous d p).mul
    (weightedHomogeneousComponent_isWeightedHomogeneous e q)).weightedHomogeneousComponent_ne
      target h.symm




























































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly








private theorem minimum_origin_internal_decomposes (hinj : Function.Injective includePoly)
    (p : R₀) (hp : p ∈ minimumOriginIdeal ω includePoly) :
    ∃ support : Finset (Fin 7 → ℕ),
      (∑ d ∈ support, minimumIntersectionComponent ω includePoly hinj d p) = p ∧
      ∀ d ∈ support, minimumIntersectionComponent ω includePoly hinj d p ∈
        minimumOriginIdeal ω includePoly :=
  minimum_origin_decomposes ω includePoly
    (fun d q => minimum_intersection_component_mem ω includePoly hinj q.property d) p hp










/-- The full ideal square has no component at the degree of any joining
line between distinct base points. -/
theorem _root_.solution (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {i j : Fin 6} (hij : i ≠ j) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumJoiningDegree i j) p = 0 := by
  apply component_zero_on_ideal_square (minimumOriginIdeal ω includePoly)
    (minimumIntersectionComponent ω includePoly hinj) (minimumJoiningDegree i j)
    (minimum_origin_internal_decomposes ω includePoly hinj) _ _ hp
  · intro d e a b hne
    apply Subtype.ext
    exact minimum_wrong_degree_product (a : MvPolynomial TestVariable K)
      (b : MvPolynomial TestVariable K) d e _ hne
  · intro d e a b hsum ha hb
    let project := minimumIntersectionComponent ω includePoly hinj
    change project d a * project e b = 0
    have hzero (q : R₀) (hq : project 0 q ∈ minimumOriginIdeal ω includePoly) :
        project 0 q = 0 := by
      apply Subtype.ext
      have hhom := weightedHomogeneousComponent_isWeightedHomogeneous
        (w := minimumVariableWeight) 0 (q : MvPolynomial TestVariable K)
      change weightedHomogeneousComponent minimumVariableWeight 0
        (q : MvPolynomial TestVariable K) = 0
      rw [← hhom.weightedHomogeneousComponent_same]
      exact minimum_zero_component_at_origin _ hq
    by_cases hd : d = 0
    · subst d
      rw [hzero a ha, zero_mul]
    by_cases he : e = 0
    · subst e
      rw [hzero b hb, mul_zero]
    have hU : (d + e) 6 = 1 := by
      have hi : (6 : ℕ) ≠ i.val := by omega
      have hj : (6 : ℕ) ≠ j.val := by omega
      rw [hsum]
      simp [minimumJoiningDegree, hi, hj]
    have hw (k : Fin 6) :
        d ⟨k.val, by omega⟩ + e ⟨k.val, by omega⟩ = if k = i ∨ k = j then 0 else 1 := by
      change (d + e) ⟨k.val, by omega⟩ = _
      rw [hsum]
      have hi : k.val = i.val ↔ k = i := Fin.ext_iff.symm
      have hj : k.val = j.val ↔ k = j := Fin.ext_iff.symm
      simp [minimumJoiningDegree, hi, hj]
    rcases minimum_line_product_degree_split hU hd he with ⟨_, heU, hpos⟩ | ⟨_, hdU, hpos⟩
    · have hlin : project e b = 0 := by
        apply Subtype.ext
        exact minimum_line_homogeneous_factor_zero ω hω hbasis includePoly hinj
          (project e b).property (weightedHomogeneousComponent_isWeightedHomogeneous _ _) heU
          hij (fun k => d ⟨k.val, by omega⟩) hw hpos
      rw [hlin, mul_zero]
    · have hlin : project d a = 0 := by
        apply Subtype.ext
        exact minimum_line_homogeneous_factor_zero ω hω hbasis includePoly hinj
          (project d a).property (weightedHomogeneousComponent_isWeightedHomogeneous _ _) hdU
          hij (fun k => e ⟨k.val, by omega⟩) (fun k => (add_comm _ _).trans (hw k)) hpos
      rw [hlin, zero_mul]


















end Intersection
end FourCubes.Minimum

end
