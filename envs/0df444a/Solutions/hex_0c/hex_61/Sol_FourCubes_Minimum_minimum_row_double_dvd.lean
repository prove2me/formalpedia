-- Prove2me | solution 1 for FourCubes.Minimum.minimum_row_double_dvd
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:47.872481+00:00
-- url     : https://prove2.me/submissions/6612a254-1b71-4afd-8e3b-7c354fadf5e1

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable

set_option autoImplicit false


section

namespace FourCubes.Minimum

























set_option maxHeartbeats 1000000 in
private theorem minimum_rows_vanish_at_base_points :
    ∀ (r : Fin 11) (b : Fin 6), rowValue r (integralMinimumBasePoint b) = (0,0) := by
  decide



set_option maxHeartbeats 1500000 in
private theorem minimum_rows_linear_samples :
    ∀ (r : Fin 11) (b : Fin 6),
      (∀ k : Fin 3, minimumRowLinearSample r (integralMinimumBasePoint b) (axes k) = (0,0)) ↔
        (minimumGcdRow r).doublePoint = some b := by
  decide








/-- Exact binary-cubic expansion using evaluations at the two axes and
at the sum and difference of the two directions. -/
private theorem cubicCoord_binary {R : Type*} [CommRing R] (x y : Triple R) (s t : R)
    (i : Fin 4) :
    2*cubicCoord (addTriple (scaleTriple s x) (scaleTriple t y)) i =
      2*s^3*cubicCoord x i +
      s^2*t*(cubicCoord (addTriple x y) i-cubicCoord (subTriple x y) i-2*cubicCoord y i) +
      s*t^2*(cubicCoord (addTriple x y) i+cubicCoord (subTriple x y) i-2*cubicCoord x i) +
      2*t^3*cubicCoord y i := by
  fin_cases i <;> simp [cubicCoord, addTriple, subTriple, scaleTriple, cubic] <;> ring







section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint



private theorem cubicLinearSample_expands {R : Type*} [CommRing R] (x v : Triple R) (i : Fin 4) :
    cubicLinearSample x v i = v.a*cubicLinearSample x (axes 0) i +
      v.b*cubicLinearSample x (axes 1) i + v.c*cubicLinearSample x (axes 2) i := by
  fin_cases i <;> simp [cubicLinearSample, axes, cubicCoord, addTriple, subTriple, cubic] <;> ring

/-- The vanishing of the finite axial samples at the distinguished base
point implies square divisibility along any perturbed direction. -/
theorem _root_.solution {R : Type*} [CommRing R] [DecompositionMonoid R]
    (f : p2m_FourCubes_MinimumGcdTable_E →+* R) (r : Fin 11) (i : Fin 6) (hi : (minimumGcdRow r).doublePoint = some i)
    (v : Triple R) (s t : R) (htwo : IsRelPrime (t^2) (2 : R)) :
    let b := mapTriple f (integralMinimumBasePoint i)
    let q := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r)
      (addTriple (scaleTriple s b) (scaleTriple t v))
    t^2 ∣ q.1 ∧ t^2 ∣ q.2 := by
  let row := minimumGcdRow r
  let x := integralMinimumBasePoint i
  let b := mapTriple f x
  let w := addTriple (scaleTriple s b) (scaleTriple t v)
  have base := minimum_rows_vanish_at_base_points r i
  have axial := (minimum_rows_linear_samples r i).mpr hi
  have hc (p : Triple p2m_FourCubes_MinimumGcdTable_E) (j : Fin 4) : f (cubicCoord p j) = cubicCoord (mapTriple f p) j := by
    fin_cases j <;> simp [cubicCoord, mapTriple, cubic, map_ofNat]
  have prove (j k : Fin 4) (u : p2m_FourCubes_MinimumGcdTable_E) (hu : cubicCoord x j + u*cubicCoord x k = 0)
      (ha : ∀ l : Fin 3, cubicLinearSample x (axes l) j + u*cubicLinearSample x (axes l) k = 0) :
      t^2 ∣ cubicCoord w j + f u*cubicCoord w k := by
    have hb0 : cubicCoord b j + f u*cubicCoord b k = 0 := by
      simpa only [map_add, map_mul, hc, b, map_zero] using congrArg f hu
    have hb1 (l : Fin 3) :
        cubicLinearSample b (axes l) j + f u*cubicLinearSample b (axes l) k = 0 := by
      have hl : mapTriple f (axes l) = axes l := by fin_cases l <;> simp [mapTriple, axes]
      have hp (z : Triple p2m_FourCubes_MinimumGcdTable_E) :
          f (cubicLinearSample x z j) = cubicLinearSample b (mapTriple f z) j := by
        simp only [cubicLinearSample, map_sub, map_mul, hc, map_ofNat, mapTriple, addTriple, subTriple, map_add, b]
      have hq (z : Triple p2m_FourCubes_MinimumGcdTable_E) :
          f (cubicLinearSample x z k) = cubicLinearSample b (mapTriple f z) k := by
        simp only [cubicLinearSample, map_sub, map_mul, hc, map_ofNat, mapTriple, addTriple, subTriple, map_add, b]
      simpa only [map_add, map_mul, map_zero, hp, hq, hl] using congrArg f (ha l)
    have hv : cubicLinearSample b v j + f u*cubicLinearSample b v k = 0 := by
      rw [cubicLinearSample_expands b v j, cubicLinearSample_expands b v k]
      linear_combination v.a*hb1 0 + v.b*hb1 1 + v.c*hb1 2
    apply htwo.dvd_of_dvd_mul_left
    refine ⟨s*(cubicCoord (addTriple b v) j + cubicCoord (subTriple b v) j -
        2*cubicCoord b j + f u*(cubicCoord (addTriple b v) k + cubicCoord (subTriple b v) k -
          2*cubicCoord b k)) + 2*t*(cubicCoord v j + f u*cubicCoord v k), ?_⟩
    unfold cubicLinearSample at hv
    dsimp only [w]
    linear_combination cubicCoord_binary b v s t j + f u*cubicCoord_binary b v s t k +
      2*s^3*hb0 + s^2*t*hv
  have hleft := prove row.leftFirst row.leftSecond (pairRoot QuadraticAlgebra.omega row.leftRoot)
    (congrArg Prod.fst base)
  have hright := prove row.rightFirst row.rightSecond (pairRoot QuadraticAlgebra.omega row.rightRoot)
    (congrArg Prod.snd base)
  have hf (k : Fin 3) : f (pairRoot QuadraticAlgebra.omega k) = pairRoot (f QuadraticAlgebra.omega) k := by
    simp [pairRoot]
  constructor
  · have h := hleft fun l => by
      have hz := congrArg Prod.fst (axial l)
      simp only [minimumRowLinearSample, rowValue, minimumRowPair, minimumSelectPair] at hz
      dsimp only [cubicLinearSample, cubicCoord, x, row]
      linear_combination hz
    simpa only [hf, minimumRowPair, minimumSelectPair, cubicCoord, w, row, b, x] using h
  · have h := hright fun l => by
      have hz := congrArg Prod.snd (axial l)
      simp only [minimumRowLinearSample, rowValue, minimumRowPair, minimumSelectPair] at hz
      dsimp only [cubicLinearSample, cubicCoord, x, row]
      linear_combination hz
    simpa only [hf, minimumRowPair, minimumSelectPair, cubicCoord, w, row, b, x] using h

end DoublePoint

end FourCubes.Minimum

end
