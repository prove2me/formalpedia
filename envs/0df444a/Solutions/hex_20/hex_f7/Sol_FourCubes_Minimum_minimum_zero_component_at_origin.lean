-- Prove2me | solution 1 for FourCubes.Minimum.minimum_zero_component_at_origin
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:35:38.810969+00:00
-- url     : https://prove2.me/submissions/be4f4a1c-a2bf-4395-ba9e-eba6c749b047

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

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial

































private theorem minimumVariableWeight_ne_zero (v : TestVariable) :
    minimumVariableWeight v ≠ 0 := by
  intro h
  rcases v with i | (i | i)
  · have hv := congrFun h ⟨i.val, by omega⟩
    simp [minimumVariableWeight] at hv
  · have hv := congrFun h 6
    simp [minimumVariableWeight] at hv
  · have hv := congrFun h 6
    simp [minimumVariableWeight] at hv

/-- Degree zero in the seven weights contains only constants, so it
vanishes in the origin ideal. -/
theorem _root_.solution {K : Type*} [Field K]
    (p : MvPolynomial TestVariable K) (hp : constantCoeff p = 0) :
    weightedHomogeneousComponent minimumVariableWeight 0 p = 0 := by
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_zero]
  split_ifs with hm <;> try rfl
  have hm0 : m = 0 := by
    ext v
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hv
    have hle := Finsupp.le_weight_of_ne_zero' minimumVariableWeight hv
    rw [hm] at hle
    exact minimumVariableWeight_ne_zero v (le_antisymm hle (fun _ => Nat.zero_le _))
  simpa [hm0, constantCoeff_eq] using hp





























section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
