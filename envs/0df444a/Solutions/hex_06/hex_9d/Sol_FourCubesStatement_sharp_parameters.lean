-- Prove2me | solution 1 for FourCubesStatement.sharp_parameters
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:16:32.910011+00:00
-- url     : https://prove2.me/submissions/67f9f409-2695-4d18-8f72-0ff47a7c6725

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_da.hex_6b.Def_FourCubesMinimum_FourCubes_MinimumStatement
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_ee.hex_b1.Def_FourCubesMinimum_POLY_Irreducibility_Hilbert
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Definitions.hex_f8.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumPrimitiveCover
import Definitions.hex_e4.hex_7b.Def_FourCubesMinimum_FourCubes_MinimumIntegerCover
import Definitions.hex_f7.hex_d8.Def_FourCubesMinimum_FourCubes_MinimumCoverVariants
import Definitions.hex_ed.hex_7c.Def_FourCubesMinimum_FourCubes_MinimumAttainment
import Definitions.hex_12.hex_f6.Def_FourCubesMinimum_FourCubes_MinimumStatementBridge
import Theorems.hex_07.hex_02.Thm_FourCubes_Minimum_HasIntegerPolynomialCoverWithin_toIntegerValued
import Theorems.hex_2d.hex_9f.Thm_FourCubes_Minimum_minimum_all_integer_valued_cover_parameters_of_root_avoidance
import Theorems.hex_ec.hex_2c.Thm_FourCubes_Minimum_minimum_hilbert_prime_avoidance
import Theorems.hex_95.hex_9d.Thm_FourCubes_Minimum_minimum_primitive_integer_valued_cover_parameters_of_root_avoidance
import Theorems.hex_7e.hex_f4.Thm_FourCubes_Minimum_minimum_primitive_root_avoidance_of_primes
import Theorems.hex_12.hex_80.Thm_FourCubes_formula_absorb_negative_multiplier
import Theorems.hex_5f.hex_20.Thm_FourCubes_ordered_solution_preimage_with_multiplier

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]



























private theorem conj_conj (a : Eisenstein R) : conj (conj a) = a := by
  ext <;> simp only [conj] <;> ring

private theorem conj_mul (a b : Eisenstein R) : conj (a * b) = conj a * conj b := by
  ext <;> simp only [conj, mul_re, mul_im] <;> ring

private theorem generator_mul_conj (r s : R) :
    generator r s * conj (generator r s) = scalar (norm r s) := by
  ext <;> simp only [generator, conj, norm, scalar, mul_re, mul_im] <;> ring

private theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext <;> simp [scalar]

private theorem lambda_scalar_mul (d : R) (a : Eisenstein R) :
    lambda (scalar d * a) = d * lambda a := by
  simp [lambda, scalar]
  ring

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}







private theorem cubeSum_rotate [CommRing R] (q : Quadruple R) :
    q.rotate.cubeSum = q.cubeSum := by
  simp only [rotate, cubeSum]
  ring

private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring



private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]


































private theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring

private theorem cubic_eq_products (v : Triple R) : cubic v = products (lines v) := by
  ext <;>
    simp [cubic, products, lines, line1, line2, line3, line4, line5, line6,
      Eisenstein.lambda, Eisenstein.omega, Eisenstein.conj, Eisenstein.scalar] <;>
    ring



private theorem extract1 (p : Parameters R) :
    line1 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r2 p.s2) * (factors p).h1 := by
  ext <;>
    simp [line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract2 (p : Parameters R) :
    line2 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r2 p.s2)) * (factors p).h2 := by
  ext <;>
    simp [line2, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract3 (p : Parameters R) :
    line3 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r3 p.s3) * (factors p).h3 := by
  ext <;>
    simp [line3, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract4 (p : Parameters R) :
    line4 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r3 p.s3)) * (factors p).h4 := by
  ext <;>
    simp [line4, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract5 (p : Parameters R) :
    line5 (recoveryVector p) =
      (generator p.r2 p.s2 * generator p.r3 p.s3) * (factors p).h5 := by
  ext <;>
    simp [line5, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract6 (p : Parameters R) :
    line6 (recoveryVector p) =
      (generator p.r2 p.s2 * conj (generator p.r3 p.s3)) * (factors p).h6 := by
  ext <;>
    simp [line6, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem lambda_extract {a b c x y z : Eisenstein R} {d : R}
    (h : a * b * c = scalar d) :
    lambda ((a * x) * (b * y) * (c * z)) = d * lambda (x * y * z) := by
  calc
    _ = lambda ((a * b * c) * (x * y * z)) := by
      congr 1
      ac_rfl
    _ = _ := by rw [h, Eisenstein.lambda_scalar_mul]

private theorem products_recovery (p : Parameters R) :
    products (lines (recoveryVector p)) = (products (factors p)).scale p.D := by
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  have hD : (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) = scalar p.D := by
    simp only [e1, e2, e3, Eisenstein.generator_mul_conj, Eisenstein.scalar_mul]
    rfl
  ext
  · simp only [products, lines, Quadruple.scale, extract1, extract3, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * conj e2) * (e1 * e3) * (e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract4, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * e2) * (e1 * conj e3) * (conj e2 * e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract1, extract4, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * e2) * (conj e1 * e3) * (conj e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract3, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * conj e2) * (conj e1 * conj e3) * (e2 * e3) = _
        ac_rfl
      _ = _ := hD

/-- The preprint's polynomial identity D G = k F(R), before cancellation. -/
private theorem formula_mul_D (p : Parameters R) :
    (formula p).scale p.D = (cubic (recoveryVector p)).scale p.k := by
  rw [formula, cubic_eq_products, products_recovery]
  ext <;> simp only [Quadruple.scale] <;> ring





end Formula



set_option maxHeartbeats 1200000 in
private theorem formula_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Parameters R) :
    (formula p).map f = formula (p.map f) := by
  ext <;>
    simp only [formula, Parameters.map, Quadruple.map, Quadruple.scale, products,
      factors, lift, v1, v2, v3, line1, line2, line3, line4, line5, line6,
      Parameters.d1, Parameters.d2, Parameters.d3, Eisenstein.lambda, Eisenstein.conj,
      Eisenstein.omega, Eisenstein.generator, Eisenstein.norm, Eisenstein.scalar,
      Eisenstein.mul_re, Eisenstein.mul_im, Eisenstein.add_re, Eisenstein.add_im,
      Eisenstein.sub_re, Eisenstein.sub_im, map_add, map_sub, map_mul, map_pow,
      map_neg, map_zero, map_one, map_ofNat]







private theorem indeterminates_D_ne_zero : indeterminates.D ≠ 0 := by
  let test : Fin 11 → ℤ := fun i => if i.val = 3 ∨ i.val = 5 ∨ i.val = 7 then 1 else 0
  have htest : MvPolynomial.eval test indeterminates.D = 1 := by
    norm_num [indeterminates, Parameters.ofValues, Parameters.D, Parameters.d1,
      Parameters.d2, Parameters.d3, Eisenstein.norm, test]
  intro h
  rw [h, map_zero] at htest
  exact zero_ne_one htest

private theorem indeterminates_cubeSum : (formula indeterminates).cubeSum = 0 := by
  have h : indeterminates.D ^ 3 * (formula indeterminates).cubeSum = 0 := by
    calc
      _ = ((formula indeterminates).scale indeterminates.D).cubeSum :=
        (Quadruple.cubeSum_scale _ _).symm
      _ = 0 := by rw [formula_mul_D, Quadruple.cubeSum_scale, cubic_cubeSum, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ indeterminates_D_ne_zero)












private theorem formulaPolynomials_eval (p : Parameters ℤ) :
    formulaPolynomials.map (MvPolynomial.eval p.values) = formula p := by
  rw [formulaPolynomials,formula_map]
  congr 1
  ext <;> simp [indeterminates,Parameters.ofValues,Parameters.map,Parameters.values]


private theorem Parameters.ofValues_map {R S : Type*} (f : R → S) (p : Fin 11 → R) :
    (Parameters.ofValues p).map f = Parameters.ofValues (f ∘ p) := rfl

private theorem Parameters.ofValues_values {R : Type*} (p : Parameters R) :
    Parameters.ofValues p.values = p := by
  ext <;> rfl

private theorem unitFormulaPolynomials_eval (p : Parameters ℤ) :
    unitFormulaPolynomials.map (MvPolynomial.eval fun i => p.values i.castSucc) =
      formula {p with k := 1} := by
  rw [unitFormulaPolynomials,formula_map,Parameters.ofValues_map]
  have h : (MvPolynomial.eval (fun i => p.values i.castSucc)) ∘
      Fin.lastCases (MvPolynomial.C 1) MvPolynomial.X = ({p with k := 1} : Parameters ℤ).values := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Function.comp_apply,Fin.lastCases_last,MvPolynomial.eval_C]
      rfl
    · simp only [Function.comp_apply,Fin.lastCases_castSucc,MvPolynomial.eval_X]
      fin_cases j <;> rfl
  rw [h,Parameters.ofValues_values]


private theorem formulaPolynomials_identity : formulaPolynomials.cubeSum = 0 :=
  indeterminates_cubeSum

private theorem unitFormulaPolynomials_identity : unitFormulaPolynomials.cubeSum = 0 := by
  let f : MvPolynomial (Fin 11) ℤ →+* MvPolynomial (Fin 10) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases (MvPolynomial.C 1) MvPolynomial.X)
  have h : formulaPolynomials.map f = unitFormulaPolynomials := by
    rw [formulaPolynomials,unitFormulaPolynomials,formula_map]
    congr 1
    ext <;> simp [indeterminates,Parameters.ofValues,Parameters.map,f]
  rw [← h,Quadruple.cubeSum_map,formulaPolynomials_identity,map_zero]

end FourCubes

end

section

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes





private theorem igcd_nonneg (a b : ℤ) : 0 ≤ igcd a b := Int.natCast_nonneg _

private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩


















namespace Quadruple



private theorem dvd_content_iff {d : ℤ} {q : Quadruple ℤ} :
    d ∣ q.content ↔ d ∣ q.x ∧ d ∣ q.y ∧ d ∣ q.z ∧ d ∣ q.w := by
  simp only [content, dvd_igcd_iff, and_assoc]

private theorem content_nonneg (q : Quadruple ℤ) : 0 ≤ q.content := igcd_nonneg _ _





end Quadruple

namespace Recovery







































end Recovery
end FourCubes

end

section

namespace FourCubes
namespace Quadruple













end Quadruple

namespace Recovery









end Recovery





/-- The ordered primitive solutions occur with overall multiplier one. -/
private theorem ordered_primitive_solution_preimage (x : Quadruple ℤ) (hx : x.cubeSum = 0)
    (hprim : x.content = 1) :
    ∃ P : Parameters ℤ, P.k = 1 ∧
      (formula P = x ∨ (formula P).rotate = x ∨ (formula P).rotate.rotate = x) := by
  obtain ⟨p,hk,h⟩ := ordered_solution_preimage_with_multiplier x hx
  rw [hprim] at hk
  rcases Int.isUnit_iff.mp (Int.isUnit_iff_natAbs_eq.mpr hk) with hk1 | hkn
  · exact ⟨p,hk1,h⟩
  · refine ⟨{p with u := -p.u, v := -p.v, n := -p.n, t := -p.t, k := -p.k},?_,?_⟩
    · simp only [hkn,neg_neg]
    · rwa [formula_absorb_negative_multiplier]

/-- Projecting away the recovered multiplier gives the original ordered coverage theorem. -/
private theorem ordered_solution_preimage (x : Quadruple ℤ) (hx : x.cubeSum = 0) :
    ∃ P : Parameters ℤ, formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by
  obtain ⟨P,_,hP⟩ := ordered_solution_preimage_with_multiplier x hx
  exact ⟨P,hP⟩



end FourCubes

end

section

namespace FourCubes.Minimum

open MvPolynomial



private theorem cyclic_order_cubeSum {R : Type*} [CommRing R] (q : Quadruple R) (i : Fin 3) :
    (cyclicOrder q i).cubeSum = q.cubeSum := by
  fin_cases i <;> simp [cyclicOrder,Quadruple.cubeSum_rotate]

private theorem cyclic_order_map {R S : Type*} (f : R → S) (q : Quadruple R) (i : Fin 3) :
    (cyclicOrder q i).map f = cyclicOrder (q.map f) i := by
  fin_cases i <;> rfl

private theorem exists_cyclic_order {R : Type*} {q x : Quadruple R}
    (h : q = x ∨ q.rotate = x ∨ q.rotate.rotate = x) : ∃ i, cyclicOrder q i = x := by
  rcases h with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩



/-- The ten-parameter companion formula, in three fixed orders, covers the primitive points. -/
private theorem primitive_ten_parameter_cover :
    HasIntegerPolynomialCoverWithin (fun q => q.content = 1) 10 := by
  refine ⟨3,fun _ => 10,fun b => cyclicOrder unitFormulaPolynomials b,fun _ => le_rfl,?_,?_⟩
  · intro b t
    rw [Quadruple.cubeSum_map,cyclic_order_cubeSum,unitFormulaPolynomials_identity,map_zero]
  · intro q hq hprim
    obtain ⟨p,hk,h⟩ := ordered_primitive_solution_preimage q hq hprim
    obtain ⟨i,hi⟩ := exists_cyclic_order h
    refine ⟨i,fun j => p.values j.castSucc,?_⟩
    rw [cyclic_order_map,unitFormulaPolynomials_eval,show {p with k := 1} = p from by cases p; simp_all]
    exact hi

/-- The eleven-parameter companion formula, in three fixed orders, covers all integer points. -/
private theorem all_integer_eleven_parameter_cover :
    HasIntegerPolynomialCoverWithin (fun _ => True) 11 := by
  refine ⟨3,fun _ => 11,fun b => cyclicOrder formulaPolynomials b,fun _ => le_rfl,?_,?_⟩
  · intro b t
    rw [Quadruple.cubeSum_map,cyclic_order_cubeSum,formulaPolynomials_identity,map_zero]
  · intro q hq _
    obtain ⟨p,h⟩ := ordered_solution_preimage q hq
    obtain ⟨i,hi⟩ := exists_cyclic_order h
    refine ⟨i,p.values,?_⟩
    rwa [cyclic_order_map,formulaPolynomials_eval]













/-- The primitive minimum remains ten for the integer-valued rational
polynomial covers of v1.1, including arbitrary output permutation. -/
private theorem primitive_integer_valued_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun q => q.content = 1) n} 10 := by
  refine ⟨primitive_ten_parameter_cover.toIntegerValued,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hvalues,hcover⟩
  obtain ⟨b,hb⟩ := minimum_primitive_integer_valued_cover_parameters_of_root_avoidance hRoots
    n f hf hvalues hcover
  exact hb.trans (hn b)



/-- The all-integer minimum remains eleven for the integer-valued rational
polynomial covers of v1.1, including arbitrary output permutation. -/
private theorem all_integer_valued_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun _ => True) n} 11 := by
  refine ⟨all_integer_eleven_parameter_cover.toIntegerValued,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hvalues,hcover⟩
  obtain ⟨b,hb⟩ := minimum_all_integer_valued_cover_parameters_of_root_avoidance hRoots
    n f hf hvalues (fun q hq => hcover q hq trivial)
  exact hb.trans (hn b)



end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial




private theorem tuple_vector {R : Type*} (q : Quadruple R) : tuple (vector q) = q := by
  cases q
  rfl

private theorem vector_injective {R : Type*} : Function.Injective (vector (R := R)) :=
  fun a b h => (tuple_vector a).symm.trans ((congrArg tuple h).trans (tuple_vector b))

private theorem vector_tuple {R : Type*} (x : Fin 4 → R) : vector (tuple x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem vector_map {R S : Type*} (f : R → S) (q : Quadruple R) (i : Fin 4) :
    vector (q.map f) i = f (vector q i) := by
  fin_cases i <;> rfl

private theorem vector_permute {R : Type*} (q : Quadruple R) (π : Equiv.Perm (Fin 4))
    (i : Fin 4) : vector (minimumPermuteQuadruple π q) i = vector q (π i) := by
  fin_cases i <;> rfl

private theorem cubeSum_eq_sum {R : Type*} [CommRing R] (q : Quadruple R) :
    q.cubeSum = ∑ i, (vector q i)^3 := by
  simp [vector,Quadruple.cubeSum,Fin.sum_univ_succ,add_assoc]

private theorem primitive_iff_content_one (q : Quadruple ℤ) :
    FourCubesStatement.IsPrimitive (vector q) ↔ q.content = 1 := by
  constructor
  · intro h
    have hd := Quadruple.dvd_content_iff.mp (dvd_refl q.content)
    have hn : q.content ∣ 1 := h q.content (fun i => by
      fin_cases i
      exacts [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2])
    exact Int.dvd_antisymm q.content_nonneg (by decide) hn (one_dvd _)
  · intro h d hd
    have hdiv : d ∣ q.content := Quadruple.dvd_content_iff.mpr ⟨hd 0,hd 1,hd 2,hd 3⟩
    exact h ▸ hdiv

private theorem covers_statement_iff (T : (Fin 4 → ℤ) → Prop) (bound : ℕ) :
    FourCubesStatement.HasCover T bound ↔
      HasIntegerValuedPolynomialCoverWithin (fun q => T (vector q)) bound := by
  constructor
  · rintro ⟨m,n,f,hn,hsol,hvalue,hcover⟩
    refine ⟨m,n,fun b => tuple (f b),hn,?_,?_,?_⟩
    · intro b t
      rw [cubeSum_eq_sum]
      simpa only [vector_map,vector_tuple] using hsol b t
    · intro b t
      obtain ⟨v,hv⟩ := hvalue b t
      refine ⟨tuple v,?_⟩
      apply vector_injective
      funext i
      simpa only [vector_map, vector_tuple, Int.coe_castRingHom] using hv i
    · intro q hq hT
      have hsolq : FourCubesStatement.IsSolution (vector q) := by
        unfold FourCubesStatement.IsSolution
        rw [← cubeSum_eq_sum]
        exact hq
      obtain ⟨b,t,π,h⟩ := hcover (vector q) hsolq hT
      refine ⟨b,t,π,?_⟩
      have he : vector (minimumPermuteQuadruple π ((tuple (f b)).map (eval fun i => (t i : ℚ)))) =
          vector (q.map (Int.castRingHom ℚ)) := by
        funext i
        simpa only [vector_permute, vector_map, vector_tuple, Int.coe_castRingHom] using h i
      exact (tuple_vector _).symm.trans ((congrArg tuple he).trans (tuple_vector _))
  · rintro ⟨m,n,f,hn,hsol,hvalue,hcover⟩
    refine ⟨m,n,fun b => vector (f b),hn,?_,?_,?_⟩
    · intro b t
      simpa only [cubeSum_eq_sum,vector_map] using hsol b t
    · intro b t
      obtain ⟨v,hv⟩ := hvalue b t
      refine ⟨vector v,fun i => ?_⟩
      simpa only [vector_map, Int.coe_castRingHom] using congrArg (fun w => vector w i) hv
    · intro q hq hT
      have hsolq : (tuple q).cubeSum = 0 := by rwa [cubeSum_eq_sum,vector_tuple]
      obtain ⟨b,t,π,h⟩ := hcover (tuple q) hsolq (by change T (vector (tuple q)); rwa [vector_tuple])
      refine ⟨b,t,π,fun i => ?_⟩
      simpa only [vector_permute, vector_map, vector_tuple, Int.coe_castRingHom] using congrArg (fun w => vector w i) h

/-- Both minimum-parameter statements follow from the finite primitive
test-point avoidance needed in the inverse-branch argument. -/
private theorem sharp_parameters_of_root_avoidance (hRoots : MinimumPrimitiveRootAvoidance) :
    FourCubesStatement.SharpParameters := by
  unfold FourCubesStatement.SharpParameters
  simp only [covers_statement_iff, primitive_iff_content_one]
  exact ⟨primitive_integer_valued_minimum_parameter_count_of_root_avoidance hRoots,
    all_integer_valued_minimum_parameter_count_of_root_avoidance hRoots⟩



/-- The sharp parameter counts via Schinzel's fresh-prime form of
Hilbert irreducibility with one residue nonvanishing condition. -/
private theorem sharp_parameters_of_prime_avoidance (hHilbert : MinimumHilbertPrimeAvoidance) :
    FourCubesStatement.SharpParameters :=
  sharp_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_primes hHilbert)




end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial



end FourCubes.Minimum

namespace FourCubesStatement

/-- The least arities of finite integer-valued polynomial covers of all
primitive and all integer solutions of the four-cube equation. -/
theorem _root_.solution [NumberField.Chebotarev.DensityInputs ℚ] : SharpParameters :=
  FourCubes.Minimum.sharp_parameters_of_prime_avoidance FourCubes.Minimum.minimum_hilbert_prime_avoidance

end FourCubesStatement

end
