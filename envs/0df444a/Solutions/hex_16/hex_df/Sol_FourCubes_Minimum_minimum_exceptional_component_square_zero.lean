-- Prove2me | solution 1 for FourCubes.Minimum.minimum_exceptional_component_square_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:36:29.401768+00:00
-- url     : https://prove2.me/submissions/0c4d8900-0e14-4025-bff1-03409c7e1693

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
































private theorem minimum_exceptional_degree_split (i : Fin 6) {d e : Fin 7 → ℕ}
    (hsum : d + e = minimumVariableWeight (.inl i)) : d = 0 ∨ e = 0 := by
  let slot : Fin 7 := ⟨i.val, by omega⟩
  have he (k : Fin 7) : d k + e k = if k.val = i.val then 1 else 0 :=
    congrFun hsum k
  by_cases h : d slot = 0
  · left
    funext k
    by_cases hk : k.val = i.val
    · have heq : k = slot := Fin.ext hk
      simpa [heq] using h
    · have hz := he k
      rw [if_neg hk] at hz
      change d k = 0
      omega
  · right
    funext k
    by_cases hk : k.val = i.val
    · have heq : k = slot := Fin.ext hk
      subst k
      have hz := he slot
      have hs : slot.val = i.val := rfl
      rw [if_pos hs] at hz
      change e slot = 0
      omega
    · have hz := he k
      rw [if_neg hk] at hz
      change e k = 0
      omega



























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


/-- None of the six exceptional degrees occurs in the square of the
actual origin ideal of the intersection. -/
theorem _root_.solution (hinj : Function.Injective includePoly)
    (i : Fin 6) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumVariableWeight (.inl i)) p = 0 := by
  apply component_zero_on_ideal_square (minimumOriginIdeal ω includePoly)
    (minimumIntersectionComponent ω includePoly hinj) (minimumVariableWeight (.inl i))
    (minimum_origin_internal_decomposes ω includePoly hinj) _ _ hp
  · intro d e a b hne
    apply Subtype.ext
    exact minimum_wrong_degree_product (a : MvPolynomial TestVariable K)
      (b : MvPolynomial TestVariable K) d e _ hne
  · intro d e a b hsum ha hb
    have hzero (q : R₀)
        (hq : minimumIntersectionComponent ω includePoly hinj 0 q ∈
          minimumOriginIdeal ω includePoly) :
        minimumIntersectionComponent ω includePoly hinj 0 q = 0 := by
      apply Subtype.ext
      change weightedHomogeneousComponent minimumVariableWeight 0
        (q : MvPolynomial TestVariable K) = 0
      have hhom := weightedHomogeneousComponent_isWeightedHomogeneous
        (w := minimumVariableWeight) 0 (q : MvPolynomial TestVariable K)
      rw [← hhom.weightedHomogeneousComponent_same]
      exact minimum_zero_component_at_origin _ hq
    rcases minimum_exceptional_degree_split i hsum with rfl | rfl
    · rw [hzero a ha, zero_mul]
    · rw [hzero b hb, mul_zero]


























end Intersection
end FourCubes.Minimum

end
