-- Prove2me | solution 1 for FourCubes.Minimum.finite_minimum_cover_rational_gcd_family
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:04:59.74967+00:00
-- url     : https://prove2.me/submissions/9e2835ab-8ad5-4bc7-81a8-fcdc3803d79c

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
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Theorems.hex_db.hex_a0.Thm_FourCubes_Minimum_coordinatePolynomial_eval
import Theorems.hex_4c.hex_2a.Thm_FourCubes_Minimum_finite_minimum_cover_gcd_family

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial



















































/-- The finite family of §5.1 can be expressed by 22 rational polynomials
when the covering-map parameters are ordinary integers. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0)
    (hrows : ∀ r : Fin 11, let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → p2m_FourCubes_MinimumCoverGcd_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r k, (P r k).eval (fun i => (t i : ℚ)) =
          rationalCoordinate k (fromIntegral ((minimumSelectedGcd minimumTestH r).eval s)) := by
  classical
  obtain ⟨family, hf⟩ := finite_minimum_cover_gcd_family q hq hrows
  let unfoldCoords (P : Fin 11 → MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_K) (r : Fin 11) (k : Bool) :=
    coordinatePolynomial k (map minimumRationalEmbedding (P r))
  refine ⟨family.image unfoldCoords, fun t s hs hh => ?_⟩
  obtain ⟨P, hP, hvalue⟩ := hf (fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) s hs hh
  refine ⟨unfoldCoords P, Finset.mem_image_of_mem _ hP, fun r k => ?_⟩
  rw [show unfoldCoords P r k = coordinatePolynomial k (map minimumRationalEmbedding (P r)) from rfl,
    coordinatePolynomial_eval, eval_map]
  have he (a : p2m_FourCubes_MinimumCoverGcd_E) : minimumRationalEmbedding (toK a) = fromIntegral a :=
    IsFractionRing.lift_algebraMap fromIntegral_injective a
  have hpoint : (fun i => algebraMap ℚ MinimumRationalEisenstein (t i : ℚ)) =
      minimumRationalEmbedding ∘ toK ∘ fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E) := by
    funext i
    simp only [Function.comp_apply, map_intCast]
  have hcompose := (eval₂_comp_left minimumRationalEmbedding (RingHom.id p2m_FourCubes_MinimumCoverGcd_K)
    (toK ∘ fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) (P r)).symm
  simp only [RingHom.comp_id] at hcompose
  rw [hpoint, hcompose]
  change rationalCoordinate k (minimumRationalEmbedding ((P r).eval (toK ∘ fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)))) = _
  rw [hvalue, he]



end FourCubes.Minimum

end
