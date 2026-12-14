-- Prove2me | solution 1 for FourCubes.Minimum.minimum_eleven_classes_independent
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:04:11.104401+00:00
-- url     : https://prove2.me/submissions/ba5bba2c-57f8-42f1-86bb-fa39f5ba12cf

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
import Theorems.hex_f9.hex_ca.Thm_FourCubes_Minimum_independent_classes_of_component_separation
import Theorems.hex_16.hex_df.Thm_FourCubes_Minimum_minimum_exceptional_component_square_zero
import Theorems.hex_25.hex_6d.Thm_FourCubes_Minimum_minimum_line_component_square_zero
import Theorems.hex_1f.hex_6d.Thm_FourCubes_Minimum_minimum_line_value_at_third_ne_zero

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial





























































/-- A joining line does not vanish at a third distinct base point. -/
private theorem minimumLinePolynomial_ne_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (i j : Fin 6) (hij : i ≠ j) : minimumLinePolynomial ω i j ≠ 0 := by
  have third : ∀ i j : Fin 6, ∃ k : Fin 6, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hik, hjk⟩ := third i j
  let point : TestVariable → K := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0)
    (basePointCoordinate ω k))
  intro hz
  apply minimum_line_value_at_third_ne_zero ω hω hbasis i j k hij hik hjk
  simpa [minimumLinePolynomial, point] using congrArg (eval point) hz

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






















private theorem minimumLinePolynomial_homogeneous {K : Type*} [Field K] (ω : K) (i j : Fin 6) :
    (minimumLinePolynomial ω i j).IsWeightedHomogeneous minimumVariableWeight
      (minimumJoiningDegree i j) := by
  let slots := (Finset.univ.erase i).erase j
  have hprod (s : Finset (Fin 6)) :
      (∏ k ∈ s, (X (.inl k) : MvPolynomial TestVariable K)).IsWeightedHomogeneous
        minimumVariableWeight (∑ k ∈ s, minimumVariableWeight (.inl k)) :=
    IsWeightedHomogeneous.prod s _ _ fun k _ =>
      isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl k)
  have hgrade : ∀ i j : Fin 6, ∀ k : Fin 3,
      (∑ l ∈ (Finset.univ.erase i).erase j, minimumVariableWeight (.inl l)) +
        minimumVariableWeight (.inr (.inr k)) = minimumJoiningDegree i j := by decide
  have hgradeY (l : Fin 6) (hl : l ∈ slots) :
      (∑ m ∈ slots.erase l, minimumVariableWeight (.inl m)) +
        minimumVariableWeight (.inr (.inl l)) = minimumJoiningDegree i j := by
    have he : minimumVariableWeight (.inr (.inl l)) =
        minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by
      have h : ∀ l : Fin 6, minimumVariableWeight (.inr (.inl l)) =
          minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by decide
      exact h l
    rw [he, ← add_assoc, Finset.sum_erase_add _ _ hl]
    exact hgrade i j 0
  unfold minimumLinePolynomial
  refine IsWeightedHomogeneous.add ?_ ?_
  · let zDegree := minimumVariableWeight (.inr (.inr 0))
    rw [← hgrade i j 0]
    refine (hprod slots).mul (IsWeightedHomogeneous.sum _ _ zDegree ?_)
    intro k _
    exact (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inr k))).C_mul _
  · apply IsWeightedHomogeneous.sum
    intro l hl
    rw [← hgradeY l hl]
    exact (hprod (slots.erase l)).mul
      ((isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inl l))).C_mul _)






private theorem minimum_cotangent_table_homogeneous (hinj : Function.Injective includePoly)
    (l : Fin 6 ⊕ Fin 5) :
    ((minimumCotangentTable ω includePoly hinj l : R₀) : MvPolynomial TestVariable K)
      |>.IsWeightedHomogeneous minimumVariableWeight (minimumCotangentDegree l) := by
  cases l with
  | inl i => exact isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)
  | inr l => exact minimumLinePolynomial_homogeneous ω _ _

/-- Independence of the eleven specified classes modulo the square of the
origin ideal in the actual intersection ring. -/
theorem _root_.solution (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly) :
    LinearIndependent K (fun l =>
      ((minimumOriginIdeal ω includePoly) ^ 2).mkQ (minimumCotangentTable ω includePoly hinj l)) := by
  have distinct : Function.Injective minimumCotangentDegree := by decide
  have hpair : ∀ l : Fin 5, (minimumLinePair l).1 ≠ (minimumLinePair l).2 := by decide
  apply independent_classes_of_component_separation (minimumOriginIdeal ω includePoly)
    minimumCotangentDegree (minimumIntersectionComponent ω includePoly hinj)
    (minimumCotangentTable ω includePoly hinj)
  · intro l heq
    have h := congrArg (fun a : R₀ => (a : MvPolynomial TestVariable K)) heq
    cases l with
    | inl i => exact X_ne_zero (R := K) (.inl i : TestVariable) h
    | inr l => exact minimumLinePolynomial_ne_zero ω hω hbasis _ _ (hpair l) h
  · intro i
    apply Subtype.ext
    exact (minimum_cotangent_table_homogeneous ω includePoly hinj i).weightedHomogeneousComponent_same
  · intro i j hne
    apply Subtype.ext
    exact (minimum_cotangent_table_homogeneous ω includePoly hinj j).weightedHomogeneousComponent_ne
      (minimumCotangentDegree i) (fun h => hne (distinct h).symm)
  · intro l p hp
    cases l with
    | inl i => exact minimum_exceptional_component_square_zero ω includePoly hinj i hp
    | inr l => exact minimum_line_component_square_zero ω includePoly hω hbasis hinj (hpair l) hp






end Intersection
end FourCubes.Minimum

end
