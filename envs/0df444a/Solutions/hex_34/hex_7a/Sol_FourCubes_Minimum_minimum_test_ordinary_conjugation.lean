-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_ordinary_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:35:24.968367+00:00
-- url     : https://prove2.me/submissions/a73c3efe-7cf3-4f77-9955-833470eec95b

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



























private theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm



private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]







section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)





private theorem test_scale_cancel {R : Type*} [CommRing R] [IsDomain R] {s : R}
    (hs : s ≠ 0) {A B : Quadruple R} (h : A.scale s = B.scale s) : A = B := by
  apply Quadruple.ext
  · exact mul_left_cancel₀ hs (congrArg Quadruple.x h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.y h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.z h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.w h)

















end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates







































private theorem ordinary_L_ne_zero : ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E) ≠ 0 := by
  have h (j : Fin 6) : eval ordinaryBasePoint (ordinarySub (X (.inl j))) = 1 := by
    fin_cases j <;> simp [minimumOrdinarySubstitution, ordinaryPair, ordinaryBasePoint,
      ordinaryBaseE, ordinaryRealSlot, ordinaryImaginarySlot, map_add, map_mul]
  intro hz
  have he : eval ordinaryBasePoint (ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E)) = 1 := by
    simp only [minimumTestL, map_prod, h, Finset.prod_const_one]
  rw [hz, map_zero] at he
  exact zero_ne_one he

set_option maxHeartbeats 3000000 in
/-- Substitution by conjugate pairs makes every coefficient of the test
family fixed by conjugation. -/
theorem _root_.solution :
    (minimumTestH.map ordinarySub).map coefficientConj = minimumTestH.map ordinarySub := by
  let H := minimumTestH.map ordinarySub
  let V := mapTriple ordinarySub minimumTestV
  let L := ordinarySub (minimumTestL p2m_FourCubes_MinimumTestFamily_E)
  have h : H.scale L = cubic V := by
    have he := congrArg (Quadruple.map ordinarySub) minimumTestH_mul_L
    rw [test_scale_map, test_cubic_map] at he
    exact he
  have hv : mapTriple coefficientConj V = V := by
    change (⟨coefficientConj (ordinarySub (minimumTestVCoord 0)),
      coefficientConj (ordinarySub (minimumTestVCoord 1)),
      coefficientConj (ordinarySub (minimumTestVCoord 2))⟩ : Triple (MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E)) =
      ⟨ordinarySub (minimumTestVCoord 0), ordinarySub (minimumTestVCoord 1),
        ordinarySub (minimumTestVCoord 2)⟩
    simp only [ordinary_VCoord_conjugate]
  have hs := congrArg (Quadruple.map coefficientConj) h
  rw [test_scale_map, test_cubic_map] at hs
  change (H.map coefficientConj).scale (coefficientConj L) = cubic (mapTriple coefficientConj V) at hs
  rw [hv, show coefficientConj L = L from ordinary_L_conjugate, ← h] at hs
  exact test_scale_cancel ordinary_L_ne_zero hs





















































end OrdinaryCoordinates

end FourCubes.Minimum

end
