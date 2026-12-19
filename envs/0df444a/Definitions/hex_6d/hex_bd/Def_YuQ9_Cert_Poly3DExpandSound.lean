-- Prove2me | Definitions.hex_6d.hex_bd.Def_YuQ9_Cert_Poly3DExpandSound
-- name    : YuQ9_Cert_Poly3DExpandSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:43:01.726811+00:00
-- url     : https://prove2.me/theorems/6dbd5e0a-94cb-5822-ad7d-a2b169a989dd
-- title:
--   YuQ9.Cert.Poly3DExpandSound: verbatim lift of upstream YuQ9/Cert/Poly3DExpandSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DExpandSound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 2 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_02.hex_15.Def_YuQ9_Cert_Poly3DPolySound
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DExpandSound`: Soundness of Fast Kronecker `expandF2DHom`

Proves that the fast Kronecker-packed `expandF2DHom` in `Poly3DKernel` produces the exact same
2D polynomial coefficients as the reference list-Horner `expandF2DHomRef` for every `degLe2D F 8`
and `0 < T.den`, yielding `expandF2DHom_spec` with zero changes to downstream soundness modules.
-/

namespace YuQ9.Cert.Poly3D

private lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private lemma nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private lemma intShiftL_eq_mul_pow (z : ℤ) (k : ℕ) :
    intShiftL z k = z * (2 : ℤ) ^ k := by
  cases z with
  | ofNat n =>
    simp only [intShiftL, nat_shiftLeft_eq, Int.ofNat_eq_natCast]
    push_cast; rfl
  | negSucc n =>
    simp only [intShiftL, nat_shiftLeft_eq, nat_add_eq, Int.negOfNat_eq, Int.negSucc_eq,
      Int.ofNat_eq_natCast]
    push_cast; ring

private lemma mulLinKron_eq (W : ℕ) (x c0 cv cw : ℤ) :
    mulLinKron W (Nat.mul 9 W) x c0 cv cw =
      x * (c0 + cv * (2 : ℤ) ^ W + cw * (2 : ℤ) ^ (9 * W)) := by
  unfold mulLinKron
  simp only [int_add_eq, int_mul_eq, nat_mul_eq, intShiftL_eq_mul_pow]
  ring

/-! ### Exact `ℤ` Evaluation of Dense 1D & 2D Polynomials -/

private def evalPoly1DInt : Poly1DInt → ℤ → ℤ
  | [], _     => 0
  | a :: p, x => a + x * evalPoly1DInt p x

private def evalPoly2DInt : Poly2DInt → ℤ → ℤ → ℤ
  | [], _, _      => 0
  | r :: rs, x, y => evalPoly1DInt r x + y * evalPoly2DInt rs x y

private lemma evalPoly1DInt_add1D : ∀ (p q : Poly1DInt) (x : ℤ),
    evalPoly1DInt (add1D p q) x = evalPoly1DInt p x + evalPoly1DInt q x
  | [], q, x => by simp [add1D, evalPoly1DInt]
  | a :: p, [], x => by simp [add1D, evalPoly1DInt]
  | a :: p, b :: q, x => by
    simp only [add1D, evalPoly1DInt, int_add_eq, evalPoly1DInt_add1D p q x]; ring

private lemma evalPoly1DInt_scale1D (c : ℤ) : ∀ (p : Poly1DInt) (x : ℤ),
    evalPoly1DInt (scale1D c p) x = c * evalPoly1DInt p x
  | [], x => by simp [scale1D, evalPoly1DInt]
  | a :: p, x => by
    simp only [scale1D, evalPoly1DInt, int_mul_eq, evalPoly1DInt_scale1D c p x]; ring

private lemma evalPoly1DInt_mulLin1D (p : Poly1DInt) (c0 c1 x : ℤ) :
    evalPoly1DInt (mulLin1D p c0 c1) x = evalPoly1DInt p x * (c0 + c1 * x) := by
  simp only [mulLin1D, evalPoly1DInt_add1D, evalPoly1DInt, evalPoly1DInt_scale1D]; ring

private lemma evalPoly1DInt_addConst1D (p : Poly1DInt) (c x : ℤ) :
    evalPoly1DInt (addConst1D p c) x = evalPoly1DInt p x + c := by
  cases p with
  | nil => simp [addConst1D, evalPoly1DInt]
  | cons a r => simp only [addConst1D, evalPoly1DInt, int_add_eq]; ring

private lemma evalPoly2DInt_add2D : ∀ (P Q : Poly2DInt) (x y : ℤ),
    evalPoly2DInt (add2D P Q) x y = evalPoly2DInt P x y + evalPoly2DInt Q x y
  | [], Q, x, y => by simp [add2D, evalPoly2DInt]
  | r :: P, [], x, y => by simp [add2D, evalPoly2DInt]
  | r1 :: P, r2 :: Q, x, y => by
    simp only [add2D, evalPoly2DInt, evalPoly1DInt_add1D, evalPoly2DInt_add2D P Q x y]; ring

private lemma evalPoly2DInt_addConst2D (P : Poly2DInt) (c x y : ℤ) :
    evalPoly2DInt (addConst2D P c) x y = evalPoly2DInt P x y + c := by
  cases P with
  | nil => simp [addConst2D, evalPoly2DInt, evalPoly1DInt]
  | cons r rs => simp only [addConst2D, evalPoly2DInt, evalPoly1DInt_addConst1D]; ring

private lemma evalPoly2DInt_mulLin2D (P : Poly2DInt) (c0 cv cw x y : ℤ) :
    evalPoly2DInt (mulLin2D P c0 cv cw) x y = evalPoly2DInt P x y * (c0 + cv * x + cw * y) := by
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt),
      evalPoly2DInt (mulLin2D.go c0 cv cw Q prev) x y =
        evalPoly2DInt Q x y * (c0 + cv * x + cw * y) + cw * evalPoly1DInt prev x := by
    intro Q; induction Q with
    | nil =>
      intro prev; cases prev with
      | nil => simp [mulLin2D.go, evalPoly2DInt, evalPoly1DInt]
      | cons a r => simp only [mulLin2D.go, evalPoly2DInt, evalPoly1DInt_scale1D]; ring
    | cons r rs ih =>
      intro prev
      simp only [mulLin2D.go, evalPoly2DInt, evalPoly1DInt_add1D, evalPoly1DInt_mulLin1D,
        evalPoly1DInt_scale1D, ih r]
      ring
  simpa [mulLin2D, evalPoly1DInt] using hgo P []

private lemma evalPoly1DInt_eq_sum {p : Poly1DInt} {d : ℕ} (hd : degLe1D p d) (x : ℤ) :
    evalPoly1DInt p x = ∑ k ∈ Finset.range (d + 1), get1D p k * x ^ k := by
  induction p generalizing d with
  | nil => simp [evalPoly1DInt, get1D]
  | cons a r ih =>
    cases d with
    | zero =>
      have hr0 : evalPoly1DInt r x = 0 := by
        have hzero : ∀ (q : Poly1DInt), (∀ k, get1D q k = 0) → evalPoly1DInt q x = 0 := by
          intro q; induction q with
          | nil => intro _; rfl
          | cons b q' ihq =>
            intro h; have hb : b = 0 := h 0
            simp [evalPoly1DInt, hb, ihq (fun k => h (k + 1))]
        exact hzero r fun k => hd (k + 1) (by omega)
      simp [evalPoly1DInt, get1D, hr0]
    | succ d' =>
      have hdr : degLe1D r d' := fun k hk => hd (k + 1) (by omega)
      rw [evalPoly1DInt, ih hdr]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [get1D, pow_zero, mul_one, pow_succ, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring

private lemma evalPoly2DInt_eq_sum {P : Poly2DInt} (hP : degLe2D P 8) (W : ℕ) :
    evalPoly2DInt P ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) =
      ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        get2D P i j * (2 : ℤ) ^ (W * (i + 9 * j)) := by
  have hrow_sum : ∀ (Q : Poly2DInt) (d : ℕ), degLe2D Q d →
      evalPoly2DInt Q ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) =
        ∑ j ∈ Finset.range (d + 1),
          evalPoly1DInt (match listGet? Q j with | none => [] | some r => r) ((2 : ℤ) ^ W) *
            ((2 : ℤ) ^ (9 * W)) ^ j := by
    intro Q; induction Q with
    | nil => intro d _; simp [evalPoly2DInt, listGet?, evalPoly1DInt]
    | cons r rs ih =>
      intro d hd; cases d with
      | zero =>
        have hrs0 : evalPoly2DInt rs ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) = 0 := by
          have hz : ∀ (Q' : Poly2DInt), (∀ i j, get2D Q' i j = 0) →
              evalPoly2DInt Q' ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) = 0 := by
            intro Q'; induction Q' with
            | nil => intro _; rfl
            | cons r' rs' ihq =>
              intro h
              have hr'0 : evalPoly1DInt r' ((2 : ℤ) ^ W) = 0 := by
                have h1 : ∀ (l : Poly1DInt), (∀ k, get1D l k = 0) →
                    evalPoly1DInt l ((2 : ℤ) ^ W) = 0 := by
                  intro l; induction l with
                  | nil => intro _; rfl
                  | cons c l' ihl =>
                    intro hl; have hc0 : c = 0 := hl 0
                    simp [evalPoly1DInt, hc0, ihl (fun k => hl (k + 1))]
                exact h1 r' fun k => h k 0
              simp [evalPoly2DInt, hr'0, ihq (fun i j => h i (j + 1))]
          exact hz rs fun i j => hd i (j + 1) (by omega)
        simp [evalPoly2DInt, listGet?, hrs0]
      | succ d' =>
        have hdrs : degLe2D rs d' := fun i j h => hd i (j + 1) (by omega)
        rw [evalPoly2DInt, ih d' hdrs]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [listGet?, pow_zero, mul_one, pow_succ, Finset.mul_sum]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrow_sum P 8 hP]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hd1 : degLe1D (match listGet? P j with | none => [] | some r => r) 8 := by
    intro i hi; have := hP i j (by omega)
    unfold get2D at this
    cases hg : listGet? P j with
    | none => rfl
    | some r => rw [hg] at this; exact this
  rw [evalPoly1DInt_eq_sum hd1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : get1D (match listGet? P j with | none => [] | some r => r) i = get2D P i j := by
    unfold get2D; cases listGet? P j <;> rfl
  rw [hget, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; ring

/-! ### Kronecker Homomorphism for `expandRowKron` & `expandF2DHom.go` -/

private lemma expandRowKron_eq (W : ℕ) (row : Poly1DInt) (a0 da1 da2 : ℤ) (denV deg : ℕ) :
    expandRowKron W (Nat.mul 9 W) row a0 da1 da2 denV deg =
      evalPoly2DInt (expandRow2DHom row a0 da1 da2 denV deg) ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
  have hgo : ∀ (k : ℕ) (accK : ℤ) (acc : Poly2DInt) (dPow : ℤ),
      accK = evalPoly2DInt acc ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) →
      expandRowKron.go W (Nat.mul 9 W) row a0 da1 da2 (Int.ofNat denV) k accK dPow =
        evalPoly2DInt (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc dPow)
          ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
    intro k; induction k with
    | zero => intro accK acc dPow h; simpa [expandRowKron.go, expandRow2DHom.go] using h
    | succ k ih =>
      intro accK acc dPow h
      unfold expandRowKron.go expandRow2DHom.go
      dsimp only
      refine ih _ _ _ ?_
      have hstepK :
          (if intIsZero accK = true then
            if intIsZero (get1D row k) = true then 0 else Int.mul (get1D row k) dPow
           else Int.add (mulLinKron W (Nat.mul 9 W) accK a0 da1 da2) (Int.mul (get1D row k) dPow)) =
          accK * (a0 + da1 * (2 : ℤ) ^ W + da2 * (2 : ℤ) ^ (9 * W)) + get1D row k * dPow := by
        by_cases h0 : intIsZero accK = true
        · rw [if_pos h0, (intIsZero_iff _).mp h0, zero_mul, zero_add]
          by_cases hc : intIsZero (get1D row k) = true
          · rw [if_pos hc, (intIsZero_iff _).mp hc, zero_mul]
          · rw [if_neg hc, int_mul_eq]
        · rw [if_neg h0, int_add_eq, int_mul_eq, mulLinKron_eq]
      rw [hstepK, h]
      cases acc with
      | nil =>
        simp only [evalPoly2DInt, zero_mul, zero_add]
        by_cases hc : intIsZero (get1D row k) = true
        · rw [if_pos hc, (intIsZero_iff _).mp hc, zero_mul]; rfl
        · rw [if_neg hc]; simp [evalPoly2DInt, evalPoly1DInt]
      | cons r rs =>
        rw [evalPoly2DInt_addConst2D, evalPoly2DInt_mulLin2D, int_mul_eq]
  unfold expandRowKron expandRow2DHom
  dsimp only
  refine hgo deg _ _ _ ?_
  by_cases hc : intIsZero (get1D row deg) = true
  · rw [if_pos hc, (intIsZero_iff _).mp hc]; rfl
  · rw [if_neg hc]; simp [evalPoly2DInt, evalPoly1DInt]

private lemma expandF2DHom_go_eq (F : Poly2DInt) (T : TriI) (W : ℕ) :
    ∀ (q : ℕ) (accK : ℤ) (acc : Poly2DInt),
      accK = evalPoly2DInt acc ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) →
      expandF2DHom.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
          (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) W (Nat.mul 9 W) q accK =
        evalPoly2DInt (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
          (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q acc) ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
  intro q; induction q with
  | zero => intro accK acc h; simpa [expandF2DHom.go, expandF2DHomRef.go] using h
  | succ q ih =>
    intro accK acc h
    unfold expandF2DHom.go expandF2DHomRef.go
    dsimp only
    refine ih _ _ ?_
    cases hfg : listGet? F q with
    | none =>
      have hQq := expandRowKron_eq W [] T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) T.den (Nat.sub 8 q)
      by_cases h0 : intIsZero accK = true
      · rw [if_pos h0, hQq]
        have hz : accK = 0 := (intIsZero_iff _).mp h0
        rw [hz] at h
        cases acc with
        | nil => rfl
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D, ← h, zero_mul, zero_add]
      · rw [if_neg h0, int_add_eq, mulLinKron_eq, hQq, h]
        cases acc with
        | nil => simp [evalPoly2DInt]
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D]
    | some row =>
      have hQq := expandRowKron_eq W row T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) T.den (Nat.sub 8 q)
      by_cases h0 : intIsZero accK = true
      · rw [if_pos h0, hQq]
        have hz : accK = 0 := (intIsZero_iff _).mp h0
        rw [hz] at h
        cases acc with
        | nil => rfl
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D, ← h, zero_mul, zero_add]
      · rw [if_neg h0, int_add_eq, mulLinKron_eq, hQq, h]
        cases acc with
        | nil => simp [evalPoly2DInt]
        | cons r rs => rw [evalPoly2DInt_add2D, evalPoly2DInt_mulLin2D]

/-! ### `l1Poly2D` Bound on `expandF2DHomRef F T` -/

private lemma l1Row_add1D : ∀ (p q : Poly1DInt), l1Row (add1D p q) ≤ l1Row p + l1Row q
  | [], q => by simp [add1D, l1Row]
  | a :: p, [] => by simp [add1D, l1Row]
  | a :: p, b :: q => by
    simp only [add1D, l1Row, nat_add_eq, int_add_eq]
    have h1 := Int.natAbs_add_le a b
    have h2 := l1Row_add1D p q
    omega

private lemma l1Row_scale1D (c : ℤ) : ∀ (p : Poly1DInt), l1Row (scale1D c p) = c.natAbs * l1Row p
  | [] => by simp [scale1D, l1Row]
  | a :: p => by
    simp only [scale1D, l1Row, nat_add_eq, int_mul_eq, Int.natAbs_mul, l1Row_scale1D c p]
    ring

private lemma l1Row_mulLin1D (p : Poly1DInt) (c0 cv : ℤ) :
    l1Row (mulLin1D p c0 cv) ≤ (c0.natAbs + cv.natAbs) * l1Row p := by
  unfold mulLin1D
  calc l1Row (add1D (scale1D c0 p) (0 :: scale1D cv p))
      ≤ l1Row (scale1D c0 p) + l1Row (0 :: scale1D cv p) := l1Row_add1D _ _
    _ = c0.natAbs * l1Row p + cv.natAbs * l1Row p := by
        simp [l1Row, l1Row_scale1D]
    _ = (c0.natAbs + cv.natAbs) * l1Row p := by ring

private lemma l1Row_addConst1D (p : Poly1DInt) (c : ℤ) :
    l1Row (addConst1D p c) ≤ l1Row p + c.natAbs := by
  cases p with
  | nil => simp [addConst1D, l1Row]
  | cons a r =>
    simp only [addConst1D, l1Row, nat_add_eq, int_add_eq]
    have := Int.natAbs_add_le a c; omega

private lemma l1Poly2D_add2D : ∀ (P Q : Poly2DInt), l1Poly2D (add2D P Q) ≤ l1Poly2D P + l1Poly2D Q
  | [], Q => by simp [add2D, l1Poly2D]
  | r :: P, [] => by simp [add2D, l1Poly2D]
  | r1 :: P, r2 :: Q => by
    simp only [add2D, l1Poly2D, nat_add_eq]
    have h1 := l1Row_add1D r1 r2
    have h2 := l1Poly2D_add2D P Q
    omega

private lemma l1Poly2D_addConst2D (P : Poly2DInt) (c : ℤ) :
    l1Poly2D (addConst2D P c) ≤ l1Poly2D P + c.natAbs := by
  cases P with
  | nil => simp [addConst2D, l1Poly2D, l1Row]
  | cons r rs =>
    simp only [addConst2D, l1Poly2D, nat_add_eq]
    have := l1Row_addConst1D r c; omega

private lemma l1Poly2D_mulLin2D (P : Poly2DInt) (c0 cv cw : ℤ) :
    l1Poly2D (mulLin2D P c0 cv cw) ≤ (c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D P := by
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt),
      l1Poly2D (mulLin2D.go c0 cv cw Q prev) ≤
        (c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D Q + cw.natAbs * l1Row prev := by
    intro Q; induction Q with
    | nil =>
      intro prev; cases prev with
      | nil => simp [mulLin2D.go, l1Poly2D, l1Row]
      | cons a r => simp [mulLin2D.go, l1Poly2D, l1Row_scale1D]
    | cons r rs ih =>
      intro prev
      simp only [mulLin2D.go, l1Poly2D, nat_add_eq]
      have hcur : l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev)) ≤
          (c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev := by
        calc l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev))
            ≤ l1Row (mulLin1D r c0 cv) + l1Row (scale1D cw prev) := l1Row_add1D _ _
          _ ≤ (c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev := by
              rw [l1Row_scale1D]; exact Nat.add_le_add_right (l1Row_mulLin1D r c0 cv) _
      have htail := ih r
      calc l1Row (add1D (mulLin1D r c0 cv) (scale1D cw prev)) + l1Poly2D (mulLin2D.go c0 cv cw rs r)
          ≤ ((c0.natAbs + cv.natAbs) * l1Row r + cw.natAbs * l1Row prev) +
            ((c0.natAbs + cv.natAbs + cw.natAbs) * l1Poly2D rs + cw.natAbs * l1Row r) :=
            Nat.add_le_add hcur htail
        _ = (c0.natAbs + cv.natAbs + cw.natAbs) * (l1Row r + l1Poly2D rs) + cw.natAbs * l1Row prev := by
            ring
  simpa [mulLin2D, l1Row] using hgo P []

private lemma sum_natAbs_get1D_le_l1Row : ∀ (r : Poly1DInt) (n : ℕ),
    ∑ k ∈ Finset.range n, (get1D r k).natAbs ≤ l1Row r
  | [], n => by simp [get1D, l1Row]
  | a :: r, 0 => by simp
  | a :: r, n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [get1D, l1Row, nat_add_eq]
    have := sum_natAbs_get1D_le_l1Row r n
    omega

private lemma sum_l1Row_listGet_le_l1Poly2D : ∀ (F : Poly2DInt) (n : ℕ),
    ∑ q ∈ Finset.range n, l1Row (match listGet? F q with | none => [] | some r => r) ≤ l1Poly2D F
  | [], n => by simp [listGet?, l1Row, l1Poly2D]
  | r :: rs, 0 => by simp
  | r :: rs, n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [listGet?, l1Poly2D, nat_add_eq]
    have := sum_l1Row_listGet_le_l1Poly2D rs n
    omega

private lemma natAbs_get1D_le_l1Row : ∀ (r : Poly1DInt) (i : ℕ), (get1D r i).natAbs ≤ l1Row r
  | [], _ => by simp [get1D, l1Row]
  | a :: r, 0 => by simp [get1D, l1Row]
  | a :: r, i + 1 => by
    simp only [get1D, l1Row, nat_add_eq]
    exact le_trans (natAbs_get1D_le_l1Row r i) (Nat.le_add_left _ _)

private lemma natAbs_get2D_le_l1Poly2D : ∀ (P : Poly2DInt) (i j : ℕ), (get2D P i j).natAbs ≤ l1Poly2D P
  | [], _, _ => by simp [get2D, listGet?, l1Poly2D]
  | r :: rs, i, 0 => by
    simp only [get2D, listGet?, l1Poly2D, nat_add_eq]
    exact le_trans (natAbs_get1D_le_l1Row r i) (Nat.le_add_right _ _)
  | r :: rs, i, j + 1 => by
    simp only [get2D, listGet?, l1Poly2D, nat_add_eq]
    exact le_trans (natAbs_get2D_le_l1Poly2D rs i j) (Nat.le_add_left _ _)

private lemma l1Poly2D_expandRow2DHom (row : Poly1DInt) (a0 da1 da2 : ℤ) (denV deg M : ℕ)
    (hA : a0.natAbs + da1.natAbs + da2.natAbs ≤ M) (hD : denV ≤ M) :
    l1Poly2D (expandRow2DHom row a0 da1 da2 denV deg) ≤ l1Row row * M ^ deg := by
  have hgo : ∀ (k : ℕ) (acc : Poly2DInt) (dPow : ℤ) (m : ℕ),
      dPow.natAbs ≤ M ^ m →
      l1Poly2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc dPow) ≤
        l1Poly2D acc * M ^ k +
        (∑ j ∈ Finset.range k, (get1D row j).natAbs) * M ^ (m + k - 1) := by
    intro k; induction k with
    | zero => intro acc dPow m _; simp [expandRow2DHom.go]
    | succ k ih =>
      intro acc dPow m hm
      unfold expandRow2DHom.go
      dsimp only
      have hdPow' : (Int.mul dPow (Int.ofNat denV)).natAbs ≤ M ^ (m + 1) := by
        rw [int_mul_eq, Int.natAbs_mul, pow_succ]
        exact Nat.mul_le_mul hm hD
      have hacc' : l1Poly2D (match acc with
            | [] => if intIsZero (get1D row k) = true then [] else [[Int.mul (get1D row k) dPow]]
            | _ => addConst2D (mulLin2D acc a0 da1 da2) (Int.mul (get1D row k) dPow)) ≤
          l1Poly2D acc * M + (get1D row k).natAbs * M ^ m := by
        cases acc with
        | nil =>
          simp only [l1Poly2D, zero_mul, zero_add]
          split_ifs
          · simp [l1Poly2D]
          · simp only [l1Poly2D, l1Row, nat_add_eq, add_zero, int_mul_eq, Int.natAbs_mul]
            exact Nat.mul_le_mul_left _ hm
        | cons r rs =>
          calc l1Poly2D (addConst2D (mulLin2D (r :: rs) a0 da1 da2) (Int.mul (get1D row k) dPow))
              ≤ l1Poly2D (mulLin2D (r :: rs) a0 da1 da2) + (Int.mul (get1D row k) dPow).natAbs :=
                l1Poly2D_addConst2D _ _
            _ ≤ (a0.natAbs + da1.natAbs + da2.natAbs) * l1Poly2D (r :: rs) +
                (get1D row k).natAbs * M ^ m := by
                refine Nat.add_le_add (l1Poly2D_mulLin2D _ _ _ _) ?_
                rw [int_mul_eq, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hm
            _ ≤ l1Poly2D (r :: rs) * M + (get1D row k).natAbs * M ^ m := by
                rw [mul_comm (l1Poly2D _)]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
      refine le_trans (ih _ _ (m + 1) hdPow') ?_
      have h1 := Nat.mul_le_mul_right (M ^ k) hacc'
      rw [add_mul, mul_assoc, ← pow_succ', mul_assoc, ← pow_add] at h1
      refine le_trans (Nat.add_le_add_right h1 _) ?_
      rw [show m + 1 + k - 1 = m + k by omega, show m + (k + 1) - 1 = m + k by omega,
        Finset.sum_range_succ, add_mul, add_assoc]
      exact Nat.add_le_add_left (le_of_eq (add_comm _ _)) _
  unfold expandRow2DHom
  dsimp only
  have h1 : (Int.ofNat denV).natAbs ≤ M ^ 1 := by simp [hD]
  refine le_trans (hgo deg _ _ 1 h1) ?_
  have hinit : l1Poly2D (if intIsZero (get1D row deg) = true then [] else [[get1D row deg]]) ≤
      (get1D row deg).natAbs := by
    split_ifs <;> simp [l1Poly2D, l1Row]
  have hsum : l1Poly2D (if intIsZero (get1D row deg) = true then [] else [[get1D row deg]]) * M ^ deg +
      (∑ j ∈ Finset.range deg, (get1D row j).natAbs) * M ^ (1 + deg - 1) ≤
      (∑ j ∈ Finset.range (deg + 1), (get1D row j).natAbs) * M ^ deg := by
    rw [show 1 + deg - 1 = deg by omega, Finset.sum_range_succ, add_mul, add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hinit) _
  exact le_trans hsum (Nat.mul_le_mul_right _ (sum_natAbs_get1D_le_l1Row row (deg + 1)))

private lemma l1Poly2D_expandF2DHomRef (F : Poly2DInt) (T : TriI) :
    let da1 := Int.sub T.a1 T.a0
    let da2 := Int.sub T.a2 T.a0
    let db1 := Int.sub T.b1 T.b0
    let db2 := Int.sub T.b2 T.b0
    let mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
    let mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
    let mMax := Nat.max (Nat.max mA mB) T.den
    l1Poly2D (expandF2DHomRef F T) ≤ l1Poly2D F * mMax ^ 8 := by
  dsimp only
  set da1 := Int.sub T.a1 T.a0
  set da2 := Int.sub T.a2 T.a0
  set db1 := Int.sub T.b1 T.b0
  set db2 := Int.sub T.b2 T.b0
  set mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
  set mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
  set mMax := Nat.max (Nat.max mA mB) T.den
  have hA : T.a0.natAbs + da1.natAbs + da2.natAbs ≤ mMax := by
    change mA ≤ mMax; exact le_trans (Nat.le_max_left mA mB) (Nat.le_max_left _ _)
  have hB : T.b0.natAbs + db1.natAbs + db2.natAbs ≤ mMax := by
    change mB ≤ mMax; exact le_trans (Nat.le_max_right mA mB) (Nat.le_max_left _ _)
  have hD : T.den ≤ mMax := Nat.le_max_right _ _
  have hgo : ∀ (q : ℕ) (hq : q ≤ 8) (acc : Poly2DInt),
      l1Poly2D (expandF2DHomRef.go F T da1 da2 db1 db2 q acc) ≤
        l1Poly2D acc * mMax ^ q +
        (∑ j ∈ Finset.range q, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 := by
    intro q; induction q with
    | zero => intro _ acc; simp [expandF2DHomRef.go]
    | succ q ih =>
      intro hq acc
      unfold expandF2DHomRef.go; dsimp only
      set row := match listGet? F q with | none => [] | some r => r
      have hQq := l1Poly2D_expandRow2DHom row T.a0 da1 da2 T.den (8 - q) mMax hA hD
      have hacc' : l1Poly2D (match acc with
            | [] => expandRow2DHom row T.a0 da1 da2 T.den (Nat.sub 8 q)
            | _ => add2D (mulLin2D acc T.b0 db1 db2)
                (expandRow2DHom row T.a0 da1 da2 T.den (Nat.sub 8 q))) ≤
          l1Poly2D acc * mMax + l1Row row * mMax ^ (8 - q) := by
        cases acc with
        | nil => simpa [l1Poly2D] using hQq
        | cons r rs =>
          calc l1Poly2D (add2D (mulLin2D (r :: rs) T.b0 db1 db2) _)
              ≤ l1Poly2D (mulLin2D (r :: rs) T.b0 db1 db2) + l1Poly2D (expandRow2DHom _ _ _ _ _ _) :=
                l1Poly2D_add2D _ _
            _ ≤ (T.b0.natAbs + db1.natAbs + db2.natAbs) * l1Poly2D (r :: rs) +
                l1Row row * mMax ^ (8 - q) := Nat.add_le_add (l1Poly2D_mulLin2D _ _ _ _) hQq
            _ ≤ l1Poly2D (r :: rs) * mMax + l1Row row * mMax ^ (8 - q) := by
                rw [mul_comm (l1Poly2D _)]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _
      refine le_trans (ih (by omega) _) ?_
      have h1 := Nat.mul_le_mul_right (mMax ^ q) hacc'
      rw [add_mul, mul_assoc, ← pow_succ', mul_assoc, ← pow_add,
        show 8 - q + q = 8 by omega] at h1
      refine le_trans (Nat.add_le_add_right h1 _) ?_
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      exact Nat.add_le_add_left (le_of_eq (add_comm _ _)) _
  unfold expandF2DHomRef; dsimp only
  refine le_trans (hgo 8 (le_refl 8) _) ?_
  set row8 := match listGet? F 8 with | none => [] | some r => r
  have hinit : l1Poly2D (if intIsZero (get1D row8 0) = true then [] else [[get1D row8 0]]) ≤
      l1Row row8 := by
    split_ifs
    · simp [l1Poly2D]
    · simp only [l1Poly2D, l1Row, nat_add_eq, add_zero]; exact natAbs_get1D_le_l1Row row8 0
  calc _ ≤ l1Row row8 * mMax ^ 8 +
          (∑ j ∈ Finset.range 8, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hinit) _
    _ = (∑ j ∈ Finset.range 9, l1Row (match listGet? F j with | none => [] | some r => r)) * mMax ^ 8 := by
        conv_rhs => rw [Finset.sum_range_succ, add_mul, add_comm]
    _ ≤ l1Poly2D F * mMax ^ 8 :=
        Nat.mul_le_mul_right _ (sum_l1Row_listGet_le_l1Poly2D F 9)

/-! ### Base-`2^K` Packing & Binary-Tree Unpacking Soundness -/

private lemma mkOne81_eq (W : ℕ) : mkOne81 W = ∑ k ∈ Finset.range 81, 2 ^ (W * k) := by
  have hstep : ∀ (a b : ℕ),
      (∑ k ∈ Finset.range a, 2 ^ (W * k)) +
        Nat.shiftLeft (∑ k ∈ Finset.range b, 2 ^ (W * k)) (W * a) =
      ∑ k ∈ Finset.range (a + b), 2 ^ (W * k) := by
    intro a b
    rw [Finset.sum_range_add, nat_shiftLeft_eq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_add]; congr 1; ring
  unfold mkOne81
  simp only [nat_add_eq, nat_mul_eq]
  have ho2 : 1 + Nat.shiftLeft 1 W = ∑ k ∈ Finset.range 2, 2 ^ (W * k) := by
    have := hstep 1 1; rw [mul_one] at this; simpa using this
  have ho4 : (1 + Nat.shiftLeft 1 W) + Nat.shiftLeft (1 + Nat.shiftLeft 1 W) (W + W) =
      ∑ k ∈ Finset.range 4, 2 ^ (W * k) := by
    rw [ho2, show W + W = W * 2 by ring]; exact hstep 2 2
  set o4 := (1 + Nat.shiftLeft 1 W) + Nat.shiftLeft (1 + Nat.shiftLeft 1 W) (W + W)
  have ho8 : o4 + Nat.shiftLeft o4 (W + W + (W + W)) = ∑ k ∈ Finset.range 8, 2 ^ (W * k) := by
    rw [ho4, show W + W + (W + W) = W * 4 by ring]; exact hstep 4 4
  set o8 := o4 + Nat.shiftLeft o4 (W + W + (W + W))
  have ho9 : 1 + Nat.shiftLeft o8 W = ∑ k ∈ Finset.range 9, 2 ^ (W * k) := by
    rw [ho8]; have := hstep 1 8; rw [mul_one] at this; simpa using this
  set o9 := 1 + Nat.shiftLeft o8 W
  have ho18 : o9 + Nat.shiftLeft o9 (9 * W) = ∑ k ∈ Finset.range 18, 2 ^ (W * k) := by
    rw [ho9, show 9 * W = W * 9 by ring]; exact hstep 9 9
  set o18 := o9 + Nat.shiftLeft o9 (9 * W)
  have ho36 : o18 + Nat.shiftLeft o18 (9 * W + 9 * W) = ∑ k ∈ Finset.range 36, 2 ^ (W * k) := by
    rw [ho18, show 9 * W + 9 * W = W * 18 by ring]; exact hstep 18 18
  set o36 := o18 + Nat.shiftLeft o18 (9 * W + 9 * W)
  have ho72 : o36 + Nat.shiftLeft o36 (9 * W + 9 * W + (9 * W + 9 * W)) =
      ∑ k ∈ Finset.range 72, 2 ^ (W * k) := by
    rw [ho36, show 9 * W + 9 * W + (9 * W + 9 * W) = W * 36 by ring]; exact hstep 36 36
  set o72 := o36 + Nat.shiftLeft o36 (9 * W + 9 * W + (9 * W + 9 * W))
  rw [ho9, ho72, show 9 * W = W * 9 by ring]
  exact hstep 9 72

private lemma sum_base_lt (K : ℕ) (f : ℕ → ℕ) : ∀ (n : ℕ),
    (∀ t < n, f t < 2 ^ K) → ∑ t ∈ Finset.range n, f t * 2 ^ (K * t) < 2 ^ (K * n)
  | 0, _ => by simp
  | n + 1, hf => by
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hlt := sum_base_lt K f n (fun t ht => hf t (by omega))
    have hfn : f n + 1 ≤ 2 ^ K := hf n (Nat.lt_succ_self n)
    calc ∑ t ∈ Finset.range n, f t * 2 ^ (K * t) + f n * 2 ^ (K * n)
        < 2 ^ (K * n) + f n * 2 ^ (K * n) := Nat.add_lt_add_right hlt _
      _ = (f n + 1) * 2 ^ (K * n) := by ring
      _ ≤ 2 ^ K * 2 ^ (K * n) := Nat.mul_le_mul_right _ hfn
      _ = 2 ^ (K * n) * 2 ^ K := by ring

private lemma sum_base_split_mod (K a b : ℕ) (f : ℕ → ℕ) (hf : ∀ t < a, f t < 2 ^ K) :
    (∑ t ∈ Finset.range (a + b), f t * 2 ^ (K * t)) % 2 ^ (K * a) =
      ∑ t ∈ Finset.range a, f t * 2 ^ (K * t) := by
  rw [Finset.sum_range_add]
  have hhi : ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * (a + x)) =
      2 ^ (K * a) * ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.mul_add, pow_add]; ring
  rw [hhi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_base_lt K f a hf)]

private lemma sum_base_split_div (K a b : ℕ) (f : ℕ → ℕ) (hf : ∀ t < a, f t < 2 ^ K) :
    (∑ t ∈ Finset.range (a + b), f t * 2 ^ (K * t)) / 2 ^ (K * a) =
      ∑ t ∈ Finset.range b, f (a + t) * 2 ^ (K * t) := by
  rw [Finset.sum_range_add]
  have hhi : ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * (a + x)) =
      2 ^ (K * a) * ∑ x ∈ Finset.range b, f (a + x) * 2 ^ (K * x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.mul_add, pow_add]; ring
  rw [hhi, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (sum_base_lt K f a hf), zero_add]

private lemma land_mask_eq_mod (x m : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 m) 1) = x % 2 ^ m := by
  change x &&& (1 <<< m - 1) = x % 2 ^ m
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma get1D_unpackRowLin (W : ℕ) (half : ℤ) :
    ∀ (k m : ℕ) (f : ℕ → ℕ), (∀ t < m, f t < 2 ^ W) → k ≤ m → ∀ i,
      get1D (unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) half
        (∑ t ∈ Finset.range m, f t * 2 ^ (W * t)) k) i =
        if i < k then (f i : ℤ) - half else 0 := by
  intro k; induction k with
  | zero => intro m f _ _ i; simp [unpackRowLin, get1D]
  | succ k ih =>
    intro m f hf hkm i
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
    unfold unpackRowLin
    have hmod := sum_base_split_mod W 1 m' f (fun t ht => hf t (by omega))
    have hdiv := sum_base_split_div W 1 m' f (fun t ht => hf t (by omega))
    rw [mul_one] at hmod hdiv
    cases i with
    | zero =>
      simp only [get1D, int_sub_eq, land_mask_eq_mod, hmod, Finset.sum_range_one, mul_zero,
        pow_zero, mul_one, Int.ofNat_eq_natCast, Nat.zero_lt_succ, ↓reduceIte]
    | succ i' =>
      simp only [get1D, nat_shiftRight_eq, hdiv]
      rw [ih m' (fun t => f (1 + t)) (fun t ht => hf (1 + t) (by omega)) (by omega) i']
      by_cases hi : i' < k
      · rw [if_pos hi, if_pos (by omega), show 1 + i' = i' + 1 by omega]
      · rw [if_neg hi, if_neg (by omega)]

/-- Every `(ia, ib)` coefficient of fast Kronecker `expandF2DHom F T` equals the corresponding
coefficient of `expandF2DHomRef F T`. -/
theorem get2D_expandF2DHom_eq_ref {F : Poly2DInt} (hF : degLe2D F 8) {T : TriI} (hd : 0 < T.den) :
    ∀ ia ib : ℕ, get2D (expandF2DHom F T) ia ib = get2D (expandF2DHomRef F T) ia ib := by
  set P := expandF2DHomRef F T
  have hPdeg : degLe2D P 8 := (expandF2DHomRef_spec hF hd).1
  unfold expandF2DHom
  dsimp only
  set da1 := Int.sub T.a1 T.a0
  set da2 := Int.sub T.a2 T.a0
  set db1 := Int.sub T.b1 T.b0
  set db2 := Int.sub T.b2 T.b0
  set mA := Nat.add (Nat.add (Int.natAbs T.a0) (Int.natAbs da1)) (Int.natAbs da2)
  set mB := Nat.add (Nat.add (Int.natAbs T.b0) (Int.natAbs db1)) (Int.natAbs db2)
  set mMax := Nat.max (Nat.max mA mB) T.den
  set bound := Nat.mul (l1Poly2D F) (natPow mMax 8)
  set W := Nat.add (Nat.log2 bound) 4
  set W9 := Nat.mul 9 W
  have hW_eq : W = Nat.log2 bound + 4 := rfl
  have hW_ge : 4 ≤ W := by omega
  -- 1) packed = evalPoly2DInt P (2^W) (2^(9*W))
  have hpacked :
      expandF2DHom.go F T da1 da2 db1 db2 W W9 8
        (get1D (match listGet? F 8 with | none => [] | some r => r) 0) =
      evalPoly2DInt P ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
    have hinit :
        get1D (match listGet? F 8 with | none => [] | some r => r) 0 =
        evalPoly2DInt
          (if intIsZero (get1D (match listGet? F 8 with | none => [] | some r => r) 0) = true
           then [] else [[get1D (match listGet? F 8 with | none => [] | some r => r) 0]])
          ((2 : ℤ) ^ W) ((2 : ℤ) ^ (9 * W)) := by
      by_cases h0 : intIsZero (get1D (match listGet? F 8 with | none => [] | some r => r) 0) = true
      · rw [if_pos h0, (intIsZero_iff _).mp h0]; rfl
      · rw [if_neg h0]; simp [evalPoly2DInt, evalPoly1DInt]
    exact expandF2DHom_go_eq F T W 8 _ _ hinit
  -- 2) Every coefficient of P satisfies natAbs < 2^(W - 1)
  have hbound_lt : bound < 2 ^ (W - 1) := by
    have hW1 : W - 1 = Nat.log2 bound + 3 := by omega
    rw [hW1]
    by_cases hb0 : bound = 0
    · rw [hb0]; positivity
    · have hlog : bound < 2 ^ (Nat.log2 bound + 1) := (Nat.log2_lt hb0).mp (Nat.lt_succ_self _)
      exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by omega) (by omega))
  have hnatPow : natPow mMax 8 = mMax ^ 8 := by
    simp [natPow]; ring
  have hl1P : l1Poly2D P ≤ bound := by
    have := l1Poly2D_expandF2DHomRef F T
    simpa only [P, bound, nat_mul_eq, hnatPow] using this
  have hcoeff_lt : ∀ i j, (get2D P i j).natAbs < 2 ^ (W - 1) := fun i j =>
    lt_of_le_of_lt (le_trans (natAbs_get2D_le_l1Poly2D P i j) hl1P) hbound_lt
  -- 3) Biased digits d i j = (get2D P i j + 2^(W-1)).toNat < 2^W
  let halfNat := 2 ^ (W - 1)
  let d : ℕ → ℕ → ℕ := fun j i => (get2D P i j + (halfNat : ℤ)).toNat
  have hd_cast : ∀ j i, ((d j i : ℕ) : ℤ) = get2D P i j + (halfNat : ℤ) := by
    intro j i
    have hlt := hcoeff_lt i j
    have hnn : 0 ≤ get2D P i j + (halfNat : ℤ) := by
      have : -((get2D P i j).natAbs : ℤ) ≤ get2D P i j := by
        cases get2D P i j with
        | ofNat n => simp
        | negSucc n => simp; omega
      omega
    exact Int.toNat_of_nonneg hnn
  have hd_lt : ∀ j i, d j i < 2 ^ W := by
    intro j i
    have hlt := hcoeff_lt i j
    have h2 : 2 ^ W = 2 * halfNat := by
      show 2 ^ W = 2 * 2 ^ (W - 1)
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hle : get2D P i j ≤ ((get2D P i j).natAbs : ℤ) := Int.le_natAbs
    have hcast := hd_cast j i
    omega
  -- 4) shifted = ∑ j ∈ range 9, R j * 2^(W9 * j) where R j = ∑ i ∈ range 9, d j i * 2^(W * i)
  let R : ℕ → ℕ := fun j => ∑ i ∈ Finset.range 9, d j i * 2 ^ (W * i)
  have hR_lt : ∀ j, R j < 2 ^ W9 := by
    intro j
    have : W9 = W * 9 := by simp [W9, mul_comm]
    rw [this]; exact sum_base_lt W (d j) 9 (fun i _ => hd_lt j i)
  have hbias_eq : ((Nat.shiftLeft (mkOne81 W) (Nat.sub W 1) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * j)) := by
    rw [nat_shiftLeft_eq, nat_sub_eq, mkOne81_eq, Finset.sum_mul]
    push_cast
    have hsplit : ∀ n, ∑ k ∈ Finset.range (9 * n), (2 : ℤ) ^ (W * k) * (2 : ℤ) ^ (W - 1) =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range 9,
          (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * j)) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.mul_succ, Finset.sum_range_add, ihn]
        conv_rhs => rw [Finset.sum_range_succ]
        have htail : ∑ i ∈ Finset.range 9, (2 : ℤ) ^ (W * (9 * n + i)) * (2 : ℤ) ^ (W - 1) =
            ∑ i ∈ Finset.range 9, (halfNat : ℤ) * (2 : ℤ) ^ (W * (i + 9 * n)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [halfNat]
          push_cast
          rw [show W * (i + 9 * n) = W * (9 * n + i) by ring]
          ring
        rw [htail]
    exact hsplit 9
  have hshifted_int :
      Int.add (expandF2DHom.go F T da1 da2 db1 db2 W W9 8
          (get1D (match listGet? F 8 with | none => [] | some r => r) 0))
        (Int.ofNat (Nat.shiftLeft (mkOne81 W) (Nat.sub W 1))) =
      ((∑ j ∈ Finset.range 9, R j * 2 ^ (W9 * j) : ℕ) : ℤ) := by
    rw [int_add_eq, hpacked, evalPoly2DInt_eq_sum hPdeg W, Int.ofNat_eq_natCast, hbias_eq,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R]; push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← hd_cast j i, mul_assoc, ← pow_add]
    congr 2; simp only [W9, nat_mul_eq]; ring
  set shifted := match Int.add (expandF2DHom.go F T da1 da2 db1 db2 W W9 8
      (get1D (match listGet? F 8 with | none => [] | some r => r) 0))
      (Int.ofNat (Nat.shiftLeft (mkOne81 W) (Nat.sub W 1))) with
    | Int.ofNat n => n | Int.negSucc _ => 0
  have hshifted : shifted = ∑ j ∈ Finset.range 9, R j * 2 ^ (W9 * j) := by
    change (match Int.add _ _ with | Int.ofNat n => n | Int.negSucc _ => 0) = _
    rw [hshifted_int]
  -- 5) Binary-tree row extraction: r0 = R 0, ..., r8 = R 8
  set lo4 := Nat.land shifted (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W9)) 1)
  set hi5 := Nat.shiftRight shifted (Nat.mul 4 W9)
  set lo01 := Nat.land lo4 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1)
  set lo23 := Nat.shiftRight lo4 (Nat.mul 2 W9)
  set r0 := Nat.land lo01 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r1 := Nat.shiftRight lo01 W9
  set r2 := Nat.land lo23 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r3 := Nat.shiftRight lo23 W9
  set hi45 := Nat.land hi5 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1)
  set hi678 := Nat.shiftRight hi5 (Nat.mul 2 W9)
  set r4 := Nat.land hi45 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r5 := Nat.shiftRight hi45 W9
  set r6 := Nat.land hi678 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set hi78 := Nat.shiftRight hi678 W9
  set r7 := Nat.land hi78 (Nat.sub (Nat.shiftLeft 1 W9) 1)
  set r8 := Nat.shiftRight hi78 W9
  have hlo4 : lo4 = ∑ j ∈ Finset.range 4, R j * 2 ^ (W9 * j) := by
    change Nat.land shifted (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 W9)) 1) = _
    rw [land_mask_eq_mod, hshifted, show Nat.mul 4 W9 = W9 * 4 by simp [mul_comm]]
    exact sum_base_split_mod W9 4 5 R (fun j _ => hR_lt j)
  have hhi5 : hi5 = ∑ j ∈ Finset.range 5, R (4 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight shifted (Nat.mul 4 W9) = _
    rw [nat_shiftRight_eq, hshifted, show Nat.mul 4 W9 = W9 * 4 by simp [mul_comm]]
    exact sum_base_split_div W9 4 5 R (fun j _ => hR_lt j)
  have hlo01 : lo01 = ∑ j ∈ Finset.range 2, R j * 2 ^ (W9 * j) := by
    change Nat.land lo4 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1) = _
    rw [land_mask_eq_mod, hlo4, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_mod W9 2 2 R (fun j _ => hR_lt j)
  have hlo23 : lo23 = ∑ j ∈ Finset.range 2, R (2 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight lo4 (Nat.mul 2 W9) = _
    rw [nat_shiftRight_eq, hlo4, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_div W9 2 2 R (fun j _ => hR_lt j)
  have hhi45 : hi45 = ∑ j ∈ Finset.range 2, R (4 + j) * 2 ^ (W9 * j) := by
    change Nat.land hi5 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 W9)) 1) = _
    rw [land_mask_eq_mod, hhi5, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    exact sum_base_split_mod W9 2 3 (fun j => R (4 + j)) (fun j _ => hR_lt _)
  have hhi678 : hi678 = ∑ j ∈ Finset.range 3, R (6 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight hi5 (Nat.mul 2 W9) = _
    rw [nat_shiftRight_eq, hhi5, show Nat.mul 2 W9 = W9 * 2 by simp [mul_comm]]
    simpa only [show ∀ j, 4 + (2 + j) = 6 + j by omega] using
      sum_base_split_div W9 2 3 (fun j => R (4 + j)) (fun j _ => hR_lt _)
  have hsplit1 : ∀ (k n : ℕ),
      Nat.land (∑ j ∈ Finset.range (1 + n), R (k + j) * 2 ^ (W9 * j))
        (Nat.sub (Nat.shiftLeft 1 W9) 1) = R k := by
    intro k n
    rw [land_mask_eq_mod]
    have h := sum_base_split_mod W9 1 n (fun j => R (k + j)) (fun j _ => hR_lt _)
    rw [mul_one] at h; simpa using h
  have hshift1 : ∀ (k n : ℕ),
      Nat.shiftRight (∑ j ∈ Finset.range (1 + n), R (k + j) * 2 ^ (W9 * j)) W9 =
        ∑ j ∈ Finset.range n, R (k + 1 + j) * 2 ^ (W9 * j) := by
    intro k n
    rw [nat_shiftRight_eq]
    have h := sum_base_split_div W9 1 n (fun j => R (k + j)) (fun j _ => hR_lt _)
    rw [mul_one] at h
    simpa only [show ∀ j, k + (1 + j) = k + 1 + j by omega] using h
  have hr0 : r0 = R 0 := by change Nat.land lo01 _ = _; rw [hlo01]; simpa using hsplit1 0 1
  have hr1 : r1 = R 1 := by change Nat.shiftRight lo01 W9 = _; rw [hlo01]; simpa using hshift1 0 1
  have hr2 : r2 = R 2 := by change Nat.land lo23 _ = _; rw [hlo23]; exact hsplit1 2 1
  have hr3 : r3 = R 3 := by change Nat.shiftRight lo23 W9 = _; rw [hlo23]; simpa using hshift1 2 1
  have hr4 : r4 = R 4 := by change Nat.land hi45 _ = _; rw [hhi45]; exact hsplit1 4 1
  have hr5 : r5 = R 5 := by change Nat.shiftRight hi45 W9 = _; rw [hhi45]; simpa using hshift1 4 1
  have hr6 : r6 = R 6 := by change Nat.land hi678 _ = _; rw [hhi678]; exact hsplit1 6 2
  have hhi78 : hi78 = ∑ j ∈ Finset.range 2, R (7 + j) * 2 ^ (W9 * j) := by
    change Nat.shiftRight hi678 W9 = _; rw [hhi678]; exact hshift1 6 2
  have hr7 : r7 = R 7 := by change Nat.land hi78 _ = _; rw [hhi78]; exact hsplit1 7 1
  have hr8 : r8 = R 8 := by change Nat.shiftRight hi78 W9 = _; rw [hhi78]; simpa using hshift1 7 1
  -- 6) Conclude coefficient-by-coefficient equality for all ia, ib
  have hhalf_eq : Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1)) = (halfNat : ℤ) := by
    simp only [halfNat, nat_shiftLeft_eq, nat_sub_eq, one_mul, Int.ofNat_eq_natCast]
  have hunpack : ∀ (j k ia : ℕ), j ≤ 8 → k = 9 - j →
      get1D (unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1)
        (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) (R j) k) ia = get2D P ia j := by
    intro j k ia hj hk
    rw [hhalf_eq, get1D_unpackRowLin W (halfNat : ℤ) k 9 (d j) (fun t _ => hd_lt j t) (by omega) ia]
    by_cases hi : ia < k
    · rw [if_pos hi, hd_cast j ia]; ring
    · rw [if_neg hi]; exact (hPdeg ia j (by omega)).symm
  intro ia ib
  change get2D
    [unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r0 9,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r1 8,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r2 7,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r3 6,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r4 5,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r5 4,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r6 3,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r7 2,
     unpackRowLin W (Nat.sub (Nat.shiftLeft 1 W) 1) (Int.ofNat (Nat.shiftLeft 1 (Nat.sub W 1))) r8 1]
    ia ib = get2D P ia ib
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  match ib with
  | 0 => exact hunpack 0 9 ia (by omega) rfl
  | 1 => exact hunpack 1 8 ia (by omega) rfl
  | 2 => exact hunpack 2 7 ia (by omega) rfl
  | 3 => exact hunpack 3 6 ia (by omega) rfl
  | 4 => exact hunpack 4 5 ia (by omega) rfl
  | 5 => exact hunpack 5 4 ia (by omega) rfl
  | 6 => exact hunpack 6 3 ia (by omega) rfl
  | 7 => exact hunpack 7 2 ia (by omega) rfl
  | 8 => exact hunpack 8 1 ia (by omega) rfl
  | ib' + 9 =>
    simp only [get2D, listGet?]
    exact (hPdeg ia (ib' + 9) (by omega)).symm

/-- **Master 2D coordinate expansion identity (fast Kronecker `expandF2DHom`)**:
`expandF2DHom F T` has total degree `≤ 8` and evaluates to `T.den^8 · F(a(v, w), b(v, w))`. -/
theorem expandF2DHom_spec {F : Poly2DInt} (hF : degLe2D F 8) {T : TriI} (hd : 0 < T.den) :
    degLe2D (expandF2DHom F T) 8 ∧
    ∀ v w : ℝ, evalPoly2D (expandF2DHom F T) v w =
      (T.den : ℝ) ^ 8 * evalPoly2D F
        (((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ))
        (((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ)) := by
  have heq := get2D_expandF2DHom_eq_ref hF hd
  obtain ⟨hdeg_ref, hev_ref⟩ := expandF2DHomRef_spec hF hd
  have hdeg : degLe2D (expandF2DHom F T) 8 := fun i j hij => by rw [heq i j]; exact hdeg_ref i j hij
  refine ⟨hdeg, fun v w => ?_⟩
  rw [← hev_ref v w, evalPoly2D_eq_sum hdeg, evalPoly2D_eq_sum hdeg_ref]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  have hd1 : degLe1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) 8 := by
    intro i hi; have := hdeg i j (by omega); unfold get2D at this
    cases hg : listGet? (expandF2DHom F T) j with | none => rfl | some r => rw [hg] at this; exact this
  have hd2 : degLe1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) 8 := by
    intro i hi; have := hdeg_ref i j (by omega); unfold get2D at this
    cases hg : listGet? (expandF2DHomRef F T) j with | none => rfl | some r => rw [hg] at this; exact this
  have hev1 := evalPoly1D_eq_sum hd1 v
  have hev2 := evalPoly1D_eq_sum hd2 v
  calc evalPoly1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) v
      = ∑ i ∈ Finset.range 9,
          (get1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) i : ℝ) * v ^ i := hev1
    _ = ∑ i ∈ Finset.range 9,
          (get1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) i : ℝ) * v ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : get1D (match listGet? (expandF2DHom F T) j with | none => [] | some r => r) i =
            get2D (expandF2DHom F T) i j := by unfold get2D; cases listGet? (expandF2DHom F T) j <;> rfl
        have h2 : get1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) i =
            get2D (expandF2DHomRef F T) i j := by unfold get2D; cases listGet? (expandF2DHomRef F T) j <;> rfl
        rw [h1, h2, heq i j]
    _ = evalPoly1D (match listGet? (expandF2DHomRef F T) j with | none => [] | some r => r) v := hev2.symm

end YuQ9.Cert.Poly3D


