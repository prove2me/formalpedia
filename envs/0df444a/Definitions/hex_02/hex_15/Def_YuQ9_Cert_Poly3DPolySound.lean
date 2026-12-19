-- Prove2me | Definitions.hex_02.hex_15.Def_YuQ9_Cert_Poly3DPolySound
-- name    : YuQ9_Cert_Poly3DPolySound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:24:14.179639+00:00
-- url     : https://prove2.me/theorems/0215b3c8-5519-53f1-8a7c-63c0787bf604
-- title:
--   YuQ9.Cert.Poly3DPolySound: verbatim lift of upstream YuQ9/Cert/Poly3DPolySound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DPolySound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 56 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_70.hex_da.Def_YuQ9_Cert_Poly3DKronSound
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
# `YuQ9.Cert.Poly3DPolySound`: Semantics, Half-Plane Geometry & Dense 1D/2D Poly Expansion

Proves:
1. Semantic definitions (`evalRatQ`, `evalLineI`, `InTri`, `evalPoly1D`, `evalPoly2D`, `evalFull`)
   and boolean decision bridges (`intLe_iff`, `intLt_iff`, `intEq_iff`, `intIsZero_iff`, `ratLe_iff`).
2. Half-plane / barycentric triangle geometry (`inBase_halfplanes`, `isPosMul_sound`,
   `checkEdgeWitness_sound`, `inTri_of_edges`, `inTri_bisect`).
3. Dense 1D/2D polynomial operations & homogenized Horner expansion (`evalPoly1D_expand1DHom`,
   `expandF2DHom_spec`).
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial Finset

/-! ## Section 1: Semantic Definitions & Boolean Bridges -/

noncomputable def evalRatQ (q : RatQ) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

noncomputable def evalLineI (L : LineI) (a b : ℝ) : ℝ :=
  (L.c0 : ℝ) + (L.ca : ℝ) * a + (L.cb : ℝ) * b

def InTri (T : TriI) (a b : ℝ) : Prop :=
  0 < T.den ∧ ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    a = (u * (T.a0 : ℝ) + v * (T.a1 : ℝ) + w * (T.a2 : ℝ)) / (T.den : ℝ) ∧
    b = (u * (T.b0 : ℝ) + v * (T.b1 : ℝ) + w * (T.b2 : ℝ)) / (T.den : ℝ)

noncomputable def evalPoly1D : Poly1DInt → ℝ → ℝ
  | [], _     => 0
  | c :: r, x => (c : ℝ) + x * evalPoly1D r x

noncomputable def evalPoly2D : Poly2DInt → ℝ → ℝ → ℝ
  | [], _, _        => 0
  | row :: rs, x, y => evalPoly1D row x + y * evalPoly2D rs x y

noncomputable def evalFTerms (terms : List (Nat × Nat × Int)) (a b : ℝ) : ℝ :=
  (terms.map fun (ia, ib, c) => (c : ℝ) * a ^ ia * b ^ ib).sum

noncomputable def evalYTerms (terms : List (Nat × Int)) (y : ℝ) : ℝ :=
  (terms.map fun (iy, c) => (c : ℝ) * y ^ iy).sum

noncomputable def evalHinges (hinges : List HingeSpec) (a b : ℝ) : ℝ :=
  (hinges.map fun h => ((h.wNum : ℝ) / (h.wDen : ℝ)) * max 0 (evalLineI h.line a b)).sum

noncomputable def evalEp3s (ep3s : List Ep3Spec) (y : ℝ) : ℝ :=
  (ep3s.map fun e => ((e.wNum : ℝ) / (e.wDen : ℝ)) * (max 0 (y - evalRatQ e.t)) ^ 3).sum

noncomputable def evalRhcs (rhcs : List RhcSpec) (a b : ℝ) : ℝ :=
  (rhcs.map fun r => ((r.wNum : ℝ) / (r.wDen : ℝ)) *
    Real.sqrt (evalLineI r.line a b / (r.rDen : ℝ))).sum

noncomputable def evalFull (spec : Poly3DSpec) (a b y : ℝ) : ℝ :=
  (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
    b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ)
  + evalHinges spec.hinges a b + evalEp3s spec.ep3s y - evalRhcs spec.rhcs a b

lemma nat_ne_of_beq_ne_true {a b : ℕ} (h : ¬Nat.beq a b = true) : a ≠ b := by
  intro heq
  subst heq
  exact h (Nat.beq_refl a)

lemma intLe_iff (a b : ℤ) : intLe a b = true ↔ a ≤ b := by
  unfold intLe
  cases h : Int.sub b a with
  | ofNat n =>
    simp only [true_iff]
    have : b - a = (n : ℤ) := h
    omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have : b - a = -(n + 1 : ℤ) := h
    omega

lemma intLt_iff (a b : ℤ) : intLt a b = true ↔ a < b := by
  unfold intLt
  cases h : Int.sub b a with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [Bool.false_eq_true, false_iff]
      have : b - a = 0 := h; omega
    | succ m =>
      simp only [true_iff]
      have : b - a = (m + 1 : ℤ) := h; omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have : b - a = -(n + 1 : ℤ) := h; omega

lemma intEq_iff (a b : ℤ) : intEq a b = true ↔ a = b := by
  unfold intEq
  cases h : Int.sub a b with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [true_iff]; have : a - b = 0 := h; omega
    | succ m =>
      simp only [Bool.false_eq_true, false_iff]; have : a - b = (m + 1 : ℤ) := h; omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]; have : a - b = -(n + 1 : ℤ) := h; omega

lemma intIsZero_iff (a : ℤ) : intIsZero a = true ↔ a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact iff_of_true rfl rfl
    | succ m => exact iff_of_false Bool.false_ne_true (by intro h; cases h)
  | negSucc n => exact iff_of_false Bool.false_ne_true (by intro h; cases h)

lemma ratLe_iff {q1 q2 : RatQ} (h1 : 0 < q1.den) (h2 : 0 < q2.den) :
    ratLe q1 q2 = true ↔ evalRatQ q1 ≤ evalRatQ q2 := by
  unfold ratLe evalRatQ
  rw [intLe_iff]
  have hd1 : (0 : ℝ) < (q1.den : ℝ) := by exact_mod_cast h1
  have hd2 : (0 : ℝ) < (q2.den : ℝ) := by exact_mod_cast h2
  rw [div_le_div_iff₀ hd1 hd2]
  change q1.num * (q2.den : ℤ) ≤ q2.num * (q1.den : ℤ) ↔ _
  exact_mod_cast Iff.rfl

lemma natPow_eq (a n : ℕ) : natPow a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natPow, ih, pow_succ]

lemma intPow_eq (a : ℤ) (n : ℕ) : intPow a n = a ^ n := by
  induction n with
  | zero => simp [intPow]
  | succ n ih => simp [intPow, ih, pow_succ]

lemma listGet?_mem {α : Type} : ∀ {l : List α} {i : ℕ} {x : α}, listGet? l i = some x → x ∈ l
  | [], _, _, h => by simp [listGet?] at h
  | y :: _, 0, x, h => by simp [listGet?] at h; subst h; simp
  | _ :: ys, i + 1, x, h => List.mem_cons_of_mem _ (listGet?_mem h)

/-! ## Section 2: Half-Plane & Barycentric Triangle Geometry -/

lemma evalLineI_neg (L : LineI) (a b : ℝ) : evalLineI (negLine L) a b = -evalLineI L a b := by
  simp only [evalLineI, negLine, int_neg_eq, Int.cast_neg]; ring

lemma inBase_halfplanes {a b : ℝ} (hab : |a| + b ≤ 1) (hb : 0 ≤ b) :
    ∀ L ∈ baseLines, 0 ≤ evalLineI L a b := by
  intro L hL
  have ha1 : a + b ≤ 1 := by linarith [le_abs_self a]
  have ha2 : -a + b ≤ 1 := by linarith [neg_le_abs a]
  simp only [baseLines, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · simp [evalLineI]; linarith
  · simp [evalLineI]; linarith
  · simp [evalLineI]; linarith

lemma isPosMul_sound {E L : LineI} (h : isPosMul E L = true) {a b : ℝ}
    (hL : 0 ≤ evalLineI L a b) : 0 ≤ evalLineI E a b := by
  unfold isPosMul at h
  simp only [Bool.and_eq_true, intEq_iff, intLt_iff, int_add_eq, int_mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hdot⟩ := h
  have h1r : (E.c0 : ℝ) * L.ca = (E.ca : ℝ) * L.c0 := by exact_mod_cast h1
  have h2r : (E.c0 : ℝ) * L.cb = (E.cb : ℝ) * L.c0 := by exact_mod_cast h2
  have h3r : (E.ca : ℝ) * L.cb = (E.cb : ℝ) * L.ca := by exact_mod_cast h3
  have hdotr : (0 : ℝ) < (E.c0 : ℝ) * L.c0 + (E.ca : ℝ) * L.ca + (E.cb : ℝ) * L.cb := by
    exact_mod_cast hdot
  set s : ℝ := (L.c0 : ℝ) ^ 2 + (L.ca : ℝ) ^ 2 + (L.cb : ℝ) ^ 2
  set t : ℝ := (E.c0 : ℝ) * L.c0 + (E.ca : ℝ) * L.ca + (E.cb : ℝ) * L.cb
  have hspos : 0 < s := by
    by_contra hle
    push Not at hle
    have hc0 : (L.c0 : ℝ) = 0 := by
      nlinarith [sq_nonneg (L.c0 : ℝ), sq_nonneg (L.ca : ℝ), sq_nonneg (L.cb : ℝ)]
    have hca : (L.ca : ℝ) = 0 := by
      nlinarith [sq_nonneg (L.c0 : ℝ), sq_nonneg (L.ca : ℝ), sq_nonneg (L.cb : ℝ)]
    have hcb : (L.cb : ℝ) = 0 := by
      nlinarith [sq_nonneg (L.c0 : ℝ), sq_nonneg (L.ca : ℝ), sq_nonneg (L.cb : ℝ)]
    have ht0 : t = 0 := by simp [t, hc0, hca, hcb]
    linarith
  have hid : s * evalLineI E a b = t * evalLineI L a b := by
    simp only [s, t, evalLineI]
    linear_combination ((L.ca : ℝ) - (L.c0 : ℝ) * a) * h1r +
      ((L.cb : ℝ) - (L.c0 : ℝ) * b) * h2r + ((L.cb : ℝ) * a - (L.ca : ℝ) * b) * h3r
  nlinarith

/-- Check edge witness implies `0 ≤ evalLineI E a b`. -/
lemma checkEdgeWitness_sound {H : List LineI} {idx : ℕ} {E : LineI}
    (hw : checkEdgeWitness H idx E = true) {a b : ℝ} (hH : ∀ L ∈ H, 0 ≤ evalLineI L a b) :
    0 ≤ evalLineI E a b := by
  unfold checkEdgeWitness at hw
  cases hg : listGet? H idx with
  | none => rw [hg] at hw; exact absurd hw Bool.false_ne_true
  | some L =>
    rw [hg] at hw
    exact isPosMul_sound hw (hH L (listGet?_mem hg))

/-- Three nonnegative inward edge lines + positive `triDet` imply `InTri T a b`. -/
theorem inTri_of_edges {T : TriI} (hd : 0 < T.den) (hdet : 0 < triDet T) {a b : ℝ}
    (he0 : 0 ≤ evalLineI (triEdge0 T) a b)
    (he1 : 0 ≤ evalLineI (triEdge1 T) a b)
    (he2 : 0 ≤ evalLineI (triEdge2 T) a b) : InTri T a b := by
  refine ⟨hd, ?_⟩
  set detR : ℝ := (triDet T : ℝ)
  have hdetR : (0 : ℝ) < detR := by dsimp only [detR]; exact_mod_cast hdet
  have hdenR : (0 : ℝ) < (T.den : ℝ) := by exact_mod_cast hd
  refine ⟨evalLineI (triEdge0 T) a b / detR, evalLineI (triEdge1 T) a b / detR,
    evalLineI (triEdge2 T) a b / detR, div_nonneg he0 hdetR.le, div_nonneg he1 hdetR.le,
    div_nonneg he2 hdetR.le, ?_, ?_, ?_⟩
  · have hsum : evalLineI (triEdge0 T) a b + evalLineI (triEdge1 T) a b +
        evalLineI (triEdge2 T) a b = detR := by
      simp only [evalLineI, triEdge0, triEdge1, triEdge2, detR, triDet,
        int_sub_eq, int_mul_eq, Int.ofNat_eq_natCast]
      push_cast; ring
    field_simp [hdetR.ne']
    linarith
  · have ha : evalLineI (triEdge0 T) a b * (T.a0 : ℝ) + evalLineI (triEdge1 T) a b * (T.a1 : ℝ) +
        evalLineI (triEdge2 T) a b * (T.a2 : ℝ) = detR * (T.den : ℝ) * a := by
      simp only [evalLineI, triEdge0, triEdge1, triEdge2, detR, triDet,
        int_sub_eq, int_mul_eq, Int.ofNat_eq_natCast]
      push_cast; ring
    field_simp [hdetR.ne', hdenR.ne']
    linarith
  · have hb : evalLineI (triEdge0 T) a b * (T.b0 : ℝ) + evalLineI (triEdge1 T) a b * (T.b1 : ℝ) +
        evalLineI (triEdge2 T) a b * (T.b2 : ℝ) = detR * (T.den : ℝ) * b := by
      simp only [evalLineI, triEdge0, triEdge1, triEdge2, detR, triDet,
        int_sub_eq, int_mul_eq, Int.ofNat_eq_natCast]
      push_cast; ring
    field_simp [hdetR.ne', hdenR.ne']
    linarith

/-- Soundness of exact edge bisection on `TriI`. -/
theorem inTri_bisect {T : TriI} (edge : ℕ) {a b : ℝ} (h : InTri T a b) :
    InTri (bisectTri T edge).1 a b ∨ InTri (bisectTri T edge).2 a b := by
  obtain ⟨hd, u, v, w, hu, hv, hw, hsum, ha, hb⟩ := h
  have hd2 : 0 < Nat.add T.den T.den := by simp only [nat_add_eq]; omega
  have hdenR : (T.den : ℝ) ≠ 0 := by positivity
  match edge with
  | 0 =>
    rcases le_total v u with hvu | huv
    · left
      refine ⟨hd2, u - v, 2 * v, w, by linarith, by linarith, hw, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring
    · right
      refine ⟨hd2, 2 * u, v - u, w, by linarith, by linarith, hw, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring
  | 1 =>
    rcases le_total w v with hwv | hvw
    · left
      refine ⟨hd2, u, v - w, 2 * w, hu, by linarith, by linarith, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring
    · right
      refine ⟨hd2, u, 2 * v, w - v, hu, by linarith, by linarith, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring
  | _ + 2 =>
    rcases le_total u w with huw | hwu
    · left
      refine ⟨hd2, 2 * u, v, w - u, by linarith, hv, by linarith, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring
    · right
      refine ⟨hd2, u - w, v, 2 * w, by linarith, hv, by linarith, by linarith, ?_, ?_⟩
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [ha]; push_cast; field_simp [hdenR]; ring
      · simp only [bisectTri, int_add_eq, nat_add_eq]; rw [hb]; push_cast; field_simp [hdenR]; ring

/-! ## Section 3: Dense 1D & 2D Polynomial Identities -/

def degLe1D (p : Poly1DInt) (d : ℕ) : Prop :=
  ∀ k, d < k → get1D p k = 0

def degLe2D (P : Poly2DInt) (d : ℕ) : Prop :=
  ∀ ia ib, d < ia + ib → get2D P ia ib = 0

lemma evalPoly1D_add1D : ∀ (p q : Poly1DInt) (x : ℝ),
    evalPoly1D (add1D p q) x = evalPoly1D p x + evalPoly1D q x
  | [], q, x => by simp [add1D, evalPoly1D]
  | a :: p, [], x => by simp [add1D, evalPoly1D]
  | a :: p, b :: q, x => by
    simp only [add1D, evalPoly1D, int_add_eq, evalPoly1D_add1D p q x]
    push_cast; ring

lemma evalPoly1D_scale1D (c : ℤ) : ∀ (p : Poly1DInt) (x : ℝ),
    evalPoly1D (scale1D c p) x = (c : ℝ) * evalPoly1D p x
  | [], x => by simp [scale1D, evalPoly1D]
  | a :: p, x => by
    simp only [scale1D, evalPoly1D, int_mul_eq, evalPoly1D_scale1D c p x]
    push_cast; ring

lemma evalPoly1D_mulLin1D (p : Poly1DInt) (c0 c1 : ℤ) (x : ℝ) :
    evalPoly1D (mulLin1D p c0 c1) x = evalPoly1D p x * ((c0 : ℝ) + (c1 : ℝ) * x) := by
  simp only [mulLin1D, evalPoly1D_add1D, evalPoly1D_scale1D, evalPoly1D]
  push_cast; ring

lemma evalPoly1D_addConst1D (p : Poly1DInt) (c : ℤ) (x : ℝ) :
    evalPoly1D (addConst1D p c) x = evalPoly1D p x + (c : ℝ) := by
  cases p with
  | nil => simp [addConst1D, evalPoly1D]
  | cons a r => simp only [addConst1D, evalPoly1D, int_add_eq]; push_cast; ring

lemma evalPoly1D_addMonom1D (p : Poly1DInt) (iy : ℕ) (c : ℤ) (x : ℝ) :
    evalPoly1D (addMonom1D p iy c) x = evalPoly1D p x + (c : ℝ) * x ^ iy := by
  unfold addMonom1D
  split_ifs with h0
  · rw [(intIsZero_iff _).mp h0]; simp
  · clear h0
    induction p generalizing iy with
    | nil =>
      induction iy with
      | zero => simp [addMonom1D.go, evalPoly1D]
      | succ k ihk => simp [addMonom1D.go, evalPoly1D, ihk, pow_succ]; ring
    | cons a r ihr =>
      cases iy with
      | zero => simp only [addMonom1D.go, evalPoly1D, int_add_eq, pow_zero, mul_one]; push_cast; ring
      | succ k => simp only [addMonom1D.go, evalPoly1D, ihr k, pow_succ]; ring

lemma evalPoly1D_yTermsToDense (terms : List (Nat × Int)) (y : ℝ) :
    evalPoly1D (yTermsToDense terms) y = evalYTerms terms y := by
  have hfold : ∀ (ts : List (Nat × Int)) (acc : Poly1DInt),
      evalPoly1D (ts.foldl (fun a (iy, c) => addMonom1D a iy c) acc) y =
        evalPoly1D acc y + evalYTerms ts y := by
    intro ts
    induction ts with
    | nil => intro acc; simp [evalYTerms]
    | cons hd tl ih =>
      intro acc
      obtain ⟨iy, c⟩ := hd
      rw [List.foldl_cons, ih, evalPoly1D_addMonom1D]
      simp only [evalYTerms, List.map_cons, List.sum_cons]
      ring
  simpa [yTermsToDense, evalPoly1D] using hfold terms []

lemma get1D_add1D : ∀ (p q : Poly1DInt) (k : ℕ), get1D (add1D p q) k = get1D p k + get1D q k
  | [], q, k => by simp [add1D, get1D]
  | a :: p, [], k => by simp [add1D, get1D]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => get1D_add1D p q k

lemma get1D_scale1D (c : ℤ) : ∀ (p : Poly1DInt) (k : ℕ), get1D (scale1D c p) k = c * get1D p k
  | [], k => by simp [scale1D, get1D]
  | a :: p, 0 => rfl
  | a :: p, k + 1 => get1D_scale1D c p k

lemma get1D_addMonom1D (p : Poly1DInt) (iy : ℕ) (c : ℤ) (k : ℕ) :
    get1D (addMonom1D p iy c) k = get1D p k + if k = iy then c else 0 := by
  unfold addMonom1D
  by_cases h0 : intIsZero c = true
  · rw [if_pos h0, (intIsZero_iff _).mp h0]; simp
  · rw [if_neg h0]
    by_cases hki : k = iy
    · subst hki; rw [if_pos rfl]
      induction p generalizing k with
      | nil =>
        induction k with
        | zero => simp [addMonom1D.go, get1D]
        | succ m ihm => simpa [addMonom1D.go, get1D] using ihm
      | cons a r ihr =>
        cases k with
        | zero => rfl
        | succ m => simpa [addMonom1D.go, get1D] using ihr m
    · rw [if_neg hki, add_zero]
      induction p generalizing iy k with
      | nil =>
        induction iy generalizing k with
        | zero => cases k with | zero => exact absurd rfl hki | succ m => simp [addMonom1D.go, get1D]
        | succ m ihm =>
          cases k with
          | zero => simp [addMonom1D.go, get1D]
          | succ j => simpa [addMonom1D.go, get1D] using ihm j (by omega)
      | cons a r ihr =>
        cases iy with
        | zero => cases k with | zero => exact absurd rfl hki | succ j => simp [addMonom1D.go, get1D]
        | succ m =>
          cases k with
          | zero => simp [addMonom1D.go, get1D]
          | succ j => exact ihr m j (by omega)

lemma degLe1D_yTermsToDense {d : ℕ} {terms : List (Nat × Int)} (h : checkYTermsDeg d terms = true) :
    degLe1D (yTermsToDense terms) d := by
  have hfold : ∀ (ts : List (Nat × Int)) (acc : Poly1DInt),
      checkYTermsDeg d ts = true → degLe1D acc d →
      degLe1D (ts.foldl (fun a (iy, c) => addMonom1D a iy c) acc) d := by
    intro ts
    induction ts with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hts ha
      obtain ⟨iy, c⟩ := hd
      simp only [checkYTermsDeg, Bool.and_eq_true, Nat.ble_eq] at hts
      refine ih _ hts.2 fun k hk => ?_
      rw [get1D_addMonom1D, ha k hk, if_neg (by omega)]; rfl
  exact hfold terms [] h fun _ _ => rfl

lemma evalPoly1D_eq_sum {p : Poly1DInt} {d : ℕ} (hd : degLe1D p d) (x : ℝ) :
    evalPoly1D p x = ∑ k ∈ Finset.range (d + 1), (get1D p k : ℝ) * x ^ k := by
  induction p generalizing d with
  | nil => simp [evalPoly1D, get1D]
  | cons a r ih =>
    cases d with
    | zero =>
      have hr0 : evalPoly1D r x = 0 := by
        have hzero : ∀ l : Poly1DInt, (∀ k, get1D l k = 0) → evalPoly1D l x = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons b l' ihl =>
            intro h
            have hb : b = 0 := h 0
            simp [evalPoly1D, hb, ihl (fun k => h (k + 1))]
        exact hzero r fun k => hd (k + 1) (by omega)
      simp [evalPoly1D, get1D, hr0]
    | succ d' =>
      have hdr : degLe1D r d' := fun k hk => hd (k + 1) (by omega)
      rw [evalPoly1D, ih hdr]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [get1D, pow_zero, mul_one, pow_succ, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Homogenized 1D Horner identity:
`evalPoly1D (expand1DHom p c0 c1 den maxDeg) s = den^maxDeg · evalPoly1D p ((c0 + c1·s) / den)`. -/
theorem evalPoly1D_expand1DHom {p : Poly1DInt} {maxDeg : ℕ} (hd : degLe1D p maxDeg)
    (c0 c1 : ℤ) {den : ℕ} (hden : 0 < den) (s : ℝ) :
    evalPoly1D (expand1DHom p c0 c1 den maxDeg) s =
      (den : ℝ) ^ maxDeg * evalPoly1D p (((c0 : ℝ) + (c1 : ℝ) * s) / (den : ℝ)) := by
  set L : ℝ := (c0 : ℝ) + (c1 : ℝ) * s
  set D : ℝ := (den : ℝ)
  have hD : D ≠ 0 := by positivity
  have hgo : ∀ (k : ℕ) (acc : Poly1DInt) (m : ℕ),
      evalPoly1D (expand1DHom.go p c0 c1 (Int.ofNat den) k acc ((den : ℤ) ^ m)) s =
        evalPoly1D acc s * L ^ k +
        ∑ j ∈ Finset.range k, (get1D p j : ℝ) * L ^ j * D ^ (m + (k - 1 - j)) := by
    intro k
    induction k with
    | zero => intro acc m; simp [expand1DHom.go]
    | succ k ih =>
      intro acc m
      unfold expand1DHom.go
      dsimp only
      have hmulpow : Int.mul ((den : ℤ) ^ m) (Int.ofNat den) = (den : ℤ) ^ (m + 1) := by
        change (den : ℤ) ^ m * (den : ℤ) = (den : ℤ) ^ (m + 1); rw [pow_succ]
      rw [hmulpow]
      have hstep : ∀ next : Poly1DInt,
          evalPoly1D next s = evalPoly1D acc s * L + (get1D p k : ℝ) * D ^ m →
          evalPoly1D (expand1DHom.go p c0 c1 (Int.ofNat den) k next ((den : ℤ) ^ (m + 1))) s =
            evalPoly1D acc s * L ^ (k + 1) +
            ∑ j ∈ Finset.range (k + 1), (get1D p j : ℝ) * L ^ j * D ^ (m + (k + 1 - 1 - j)) := by
        intro next hnext
        rw [ih next (m + 1), hnext, Finset.sum_range_succ]
        have hsub : ∀ j ∈ Finset.range k, m + 1 + (k - 1 - j) = m + (k - j) := fun j hj => by
          rw [Finset.mem_range] at hj; omega
        have hcongr : ∑ j ∈ Finset.range k, (get1D p j : ℝ) * L ^ j * D ^ (m + 1 + (k - 1 - j)) =
            ∑ j ∈ Finset.range k, (get1D p j : ℝ) * L ^ j * D ^ (m + (k - j)) :=
          Finset.sum_congr rfl fun j hj => by rw [hsub j hj]
        rw [hcongr]
        simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]
        ring
      cases acc with
      | nil =>
        refine hstep _ ?_
        split_ifs with h0
        · rw [(intIsZero_iff _).mp h0]; simp [evalPoly1D]
        · simp [evalPoly1D, D]
      | cons a r =>
        refine hstep _ ?_
        simp only [evalPoly1D_addConst1D, evalPoly1D_mulLin1D, int_mul_eq, L, D]
        push_cast; ring
  unfold expand1DHom
  dsimp only
  have hg := hgo maxDeg (if intIsZero (get1D p maxDeg) then [] else [get1D p maxDeg]) 1
  simp only [pow_one] at hg
  rw [show Int.ofNat den = (den : ℤ) from rfl]
  rw [show expand1DHom.go p c0 c1 (den : ℤ) maxDeg
      (if intIsZero (get1D p maxDeg) = true then [] else [get1D p maxDeg]) (den : ℤ) =
      expand1DHom.go p c0 c1 (Int.ofNat den) maxDeg
      (if intIsZero (get1D p maxDeg) = true then [] else [get1D p maxDeg]) (den : ℤ) from rfl]
  rw [hg]
  have hinit : evalPoly1D (if intIsZero (get1D p maxDeg) then [] else [get1D p maxDeg]) s =
      (get1D p maxDeg : ℝ) := by
    split_ifs with h0
    · rw [(intIsZero_iff _).mp h0]; simp [evalPoly1D]
    · simp [evalPoly1D]
  rw [hinit, evalPoly1D_eq_sum hd, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hexp : 1 + (maxDeg - 1 - j) = maxDeg - j := by omega
    rw [hexp, div_pow]
    have hpow : D ^ maxDeg = D ^ j * D ^ (maxDeg - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
    rw [hpow]
    field_simp [hD]
  · rw [div_pow]; field_simp [hD]

/-! ### 2D Dense Polynomials & `expandF2DHom` -/

lemma evalPoly2D_add2D : ∀ (P Q : Poly2DInt) (x y : ℝ),
    evalPoly2D (add2D P Q) x y = evalPoly2D P x y + evalPoly2D Q x y
  | [], Q, x, y => by simp [add2D, evalPoly2D]
  | r :: P, [], x, y => by simp [add2D, evalPoly2D]
  | r1 :: P, r2 :: Q, x, y => by
    simp only [add2D, evalPoly2D, evalPoly1D_add1D, evalPoly2D_add2D P Q x y]; ring

lemma evalPoly2D_scale2D (c : ℤ) : ∀ (P : Poly2DInt) (x y : ℝ),
    evalPoly2D (scale2D c P) x y = (c : ℝ) * evalPoly2D P x y
  | [], x, y => by simp [scale2D, evalPoly2D]
  | r :: P, x, y => by
    simp only [scale2D, evalPoly2D, evalPoly1D_scale1D, evalPoly2D_scale2D c P x y]; ring

lemma evalPoly2D_mulLin2D (P : Poly2DInt) (c0 cv cw : ℤ) (x y : ℝ) :
    evalPoly2D (mulLin2D P c0 cv cw) x y =
      evalPoly2D P x y * ((c0 : ℝ) + (cv : ℝ) * x + (cw : ℝ) * y) := by
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt),
      evalPoly2D (mulLin2D.go c0 cv cw Q prev) x y =
        evalPoly2D Q x y * ((c0 : ℝ) + (cv : ℝ) * x + (cw : ℝ) * y) +
        (cw : ℝ) * evalPoly1D prev x := by
    intro Q
    induction Q with
    | nil =>
      intro prev
      cases prev with
      | nil => simp [mulLin2D.go, evalPoly2D, evalPoly1D]
      | cons a r => simp only [mulLin2D.go, evalPoly2D, evalPoly1D_scale1D]; ring
    | cons r rs ih =>
      intro prev
      simp only [mulLin2D.go, evalPoly2D, evalPoly1D_add1D, evalPoly1D_mulLin1D,
        evalPoly1D_scale1D, ih r]
      ring
  simpa [mulLin2D, evalPoly1D] using hgo P []

lemma evalPoly2D_addConst2D (P : Poly2DInt) (c : ℤ) (x y : ℝ) :
    evalPoly2D (addConst2D P c) x y = evalPoly2D P x y + (c : ℝ) := by
  cases P with
  | nil => simp [addConst2D, evalPoly2D, evalPoly1D]
  | cons r rs => simp only [addConst2D, evalPoly2D, evalPoly1D_addConst1D]; ring

lemma evalPoly2D_addMonom2D (P : Poly2DInt) (ia ib : ℕ) (c : ℤ) (a b : ℝ) :
    evalPoly2D (addMonom2D P ia ib c) a b = evalPoly2D P a b + (c : ℝ) * a ^ ia * b ^ ib := by
  unfold addMonom2D
  split_ifs with h0
  · rw [(intIsZero_iff _).mp h0]; simp
  · clear h0
    have hcol : ∀ (r : Poly1DInt) (k : ℕ),
        evalPoly1D (addMonom2D.addCol c r k) a = evalPoly1D r a + (c : ℝ) * a ^ k := by
      intro r
      induction r with
      | nil =>
        intro k; induction k with
        | zero => simp [addMonom2D.addCol, evalPoly1D]
        | succ m ihm => simp [addMonom2D.addCol, evalPoly1D, ihm, pow_succ]; ring
      | cons x xs ih =>
        intro k; cases k with
        | zero => simp only [addMonom2D.addCol, evalPoly1D, int_add_eq, pow_zero, mul_one]; push_cast; ring
        | succ m => simp only [addMonom2D.addCol, evalPoly1D, ih m, pow_succ]; ring
    induction P generalizing ib with
    | nil =>
      induction ib with
      | zero => simp [addMonom2D.addRow, evalPoly2D, hcol, evalPoly1D]
      | succ j ihj => simp [addMonom2D.addRow, evalPoly2D, evalPoly1D, ihj, pow_succ]; ring
    | cons r rs ihr =>
      cases ib with
      | zero => simp only [addMonom2D.addRow, evalPoly2D, hcol, pow_zero, mul_one]; ring
      | succ j => simp only [addMonom2D.addRow, evalPoly2D, ihr j, pow_succ]; ring

lemma evalPoly2D_fTermsToDense (terms : List (Nat × Nat × Int)) (a b : ℝ) :
    evalPoly2D (fTermsToDense terms) a b = evalFTerms terms a b := by
  have hfold : ∀ (ts : List (Nat × Nat × Int)) (acc : Poly2DInt),
      evalPoly2D (ts.foldl (fun p (ia, ib, c) => addMonom2D p ia ib c) acc) a b =
        evalPoly2D acc a b + evalFTerms ts a b := by
    intro ts
    induction ts with
    | nil => intro acc; simp [evalFTerms]
    | cons hd tl ih =>
      intro acc
      obtain ⟨ia, ib, c⟩ := hd
      rw [List.foldl_cons, ih, evalPoly2D_addMonom2D]
      simp only [evalFTerms, List.map_cons, List.sum_cons]
      ring
  simpa [fTermsToDense, evalPoly2D] using hfold terms []

lemma get2D_add2D : ∀ (P Q : Poly2DInt) (ia ib : ℕ),
    get2D (add2D P Q) ia ib = get2D P ia ib + get2D Q ia ib
  | [], Q, ia, ib => by simp [add2D, get2D, listGet?]
  | r :: P, [], ia, ib => by simp [add2D, get2D, listGet?]
  | r1 :: P, r2 :: Q, ia, 0 => by simp [add2D, get2D, listGet?, get1D_add1D]
  | r1 :: P, r2 :: Q, ia, ib + 1 => by
    simpa [add2D, get2D, listGet?] using get2D_add2D P Q ia ib

lemma get2D_scale2D (c : ℤ) : ∀ (P : Poly2DInt) (ia ib : ℕ),
    get2D (scale2D c P) ia ib = c * get2D P ia ib
  | [], ia, ib => by simp [scale2D, get2D, listGet?]
  | r :: P, ia, 0 => by simp [scale2D, get2D, listGet?, get1D_scale1D]
  | r :: P, ia, ib + 1 => by
    simpa [scale2D, get2D, listGet?] using get2D_scale2D c P ia ib

lemma get2D_addMonom2D (P : Poly2DInt) (ia ib : ℕ) (c : ℤ) (ja jb : ℕ) :
    get2D (addMonom2D P ia ib c) ja jb = get2D P ja jb + if ja = ia ∧ jb = ib then c else 0 := by
  unfold addMonom2D
  by_cases h0 : intIsZero c = true
  · rw [if_pos h0, (intIsZero_iff _).mp h0]; simp
  · rw [if_neg h0]
    by_cases hji : ja = ia ∧ jb = ib
    · rw [if_pos hji]; obtain ⟨rfl, rfl⟩ := hji
      have hcol : ∀ (r : Poly1DInt) (k : ℕ), get1D (addMonom2D.addCol c r k) k = get1D r k + c := by
        intro r; induction r with
        | nil =>
          intro k; induction k with
          | zero => simp [addMonom2D.addCol, get1D]
          | succ m ihm => simpa [addMonom2D.addCol, get1D] using ihm
        | cons x xs ih =>
          intro k; cases k with | zero => rfl | succ m => exact ih m
      induction P generalizing jb with
      | nil =>
        induction jb with
        | zero => simp [addMonom2D.addRow, get2D, listGet?, hcol, get1D]
        | succ j ihj => simpa [addMonom2D.addRow, get2D, listGet?] using ihj
      | cons r rs ihr =>
        cases jb with
        | zero => simp [addMonom2D.addRow, get2D, listGet?, hcol]
        | succ j => simpa [addMonom2D.addRow, get2D, listGet?] using ihr j
    · rw [if_neg hji, add_zero]
      have hcol_ne : ∀ (r : Poly1DInt) (k j : ℕ), j ≠ k → get1D (addMonom2D.addCol c r k) j = get1D r j := by
        intro r; induction r with
        | nil =>
          intro k; induction k with
          | zero => intro j hj; cases j with | zero => exact absurd rfl hj | succ m => simp [addMonom2D.addCol, get1D]
          | succ m ihm => intro j hj; cases j with | zero => simp [addMonom2D.addCol, get1D] | succ l => simpa [addMonom2D.addCol, get1D] using ihm l (by omega)
        | cons x xs ih =>
          intro k j hj; cases k with
          | zero => cases j with | zero => exact absurd rfl hj | succ l => simp [addMonom2D.addCol, get1D]
          | succ m => cases j with | zero => simp [addMonom2D.addCol, get1D] | succ l => exact ih m l (by omega)
      induction P generalizing ib jb with
      | nil =>
        induction ib generalizing jb with
        | zero =>
          cases jb with
          | zero => simp [addMonom2D.addRow, get2D, listGet?, hcol_ne [] ia ja (by intro h; exact hji ⟨h, rfl⟩), get1D]
          | succ l => simp [addMonom2D.addRow, get2D, listGet?]
        | succ m ihm =>
          cases jb with
          | zero => simp [addMonom2D.addRow, get2D, listGet?, get1D]
          | succ l => simpa [addMonom2D.addRow, get2D, listGet?] using ihm l (by intro ⟨h1, h2⟩; exact hji ⟨h1, by omega⟩)
      | cons r rs ihr =>
        cases ib with
        | zero =>
          cases jb with
          | zero => simp [addMonom2D.addRow, get2D, listGet?, hcol_ne r ia ja (by intro h; exact hji ⟨h, rfl⟩)]
          | succ l => simp [addMonom2D.addRow, get2D, listGet?]
        | succ m =>
          cases jb with
          | zero => simp [addMonom2D.addRow, get2D, listGet?]
          | succ l => simpa [addMonom2D.addRow, get2D, listGet?] using ihr m l (by intro ⟨h1, h2⟩; exact hji ⟨h1, by omega⟩)

lemma degLe2D_fTermsToDense {terms : List (Nat × Nat × Int)} (h : checkFTermsDeg terms = true) :
    degLe2D (fTermsToDense terms) 8 := by
  have hfold : ∀ (ts : List (Nat × Nat × Int)) (acc : Poly2DInt),
      checkFTermsDeg ts = true → degLe2D acc 8 →
      degLe2D (ts.foldl (fun p (ia, ib, c) => addMonom2D p ia ib c) acc) 8 := by
    intro ts; induction ts with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hts ha
      obtain ⟨ia, ib, c⟩ := hd
      simp only [checkFTermsDeg, Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hts
      refine ih _ hts.2 fun ja jb hgt => ?_
      rw [get2D_addMonom2D, ha ja jb hgt, if_neg (by omega)]; rfl
  exact hfold terms [] h fun _ _ _ => rfl

lemma degLe2D_add2D {P Q : Poly2DInt} {d : ℕ} (hP : degLe2D P d) (hQ : degLe2D Q d) :
    degLe2D (add2D P Q) d := fun ia ib h => by rw [get2D_add2D, hP ia ib h, hQ ia ib h]; rfl

lemma degLe2D_addConst2D {P : Poly2DInt} {d : ℕ} (hP : degLe2D P d) (c : ℤ) :
    degLe2D (addConst2D P c) d := by
  intro ia ib h
  cases P with
  | nil =>
    cases ib with
    | zero => cases ia with | zero => omega | succ _ => simp [addConst2D, get2D, listGet?, get1D]
    | succ _ => simp [addConst2D, get2D, listGet?]
  | cons r rs =>
    cases ib with
    | zero =>
      cases ia with
      | zero => omega
      | succ k =>
        have := hP (k + 1) 0 h
        cases r with
        | nil => simp [addConst2D, addConst1D, get2D, listGet?, get1D]
        | cons a r' => simpa [addConst2D, addConst1D, get2D, listGet?, get1D] using this
    | succ j => simpa [addConst2D, get2D, listGet?] using hP ia (j + 1) h

lemma degLe2D_mulLin2D {P : Poly2DInt} {d : ℕ} (hP : degLe2D P d) (c0 cv cw : ℤ) :
    degLe2D (mulLin2D P c0 cv cw) (d + 1) := by
  have h1 : ∀ (r : Poly1DInt) (k : ℕ),
      get1D (mulLin1D r c0 cv) k = c0 * get1D r k + if k = 0 then 0 else cv * get1D r (k - 1) := by
    intro r k
    unfold mulLin1D
    rw [get1D_add1D, get1D_scale1D]
    cases k with
    | zero => simp [get1D]
    | succ m => simp [get1D, get1D_scale1D]
  have hgo : ∀ (Q : Poly2DInt) (prev : Poly1DInt) (ia ib : ℕ),
      get2D (mulLin2D.go c0 cv cw Q prev) ia ib =
        (c0 * get2D Q ia ib + if ia = 0 then 0 else cv * get2D Q (ia - 1) ib) +
        cw * (match ib with | 0 => get1D prev ia | j + 1 => get2D Q ia j) := by
    intro Q
    induction Q with
    | nil =>
      intro prev ia ib
      cases prev with
      | nil => cases ib <;> simp [mulLin2D.go, get2D, listGet?, get1D]
      | cons a r =>
        cases ib with
        | zero => simp [mulLin2D.go, get2D, listGet?, get1D_scale1D]
        | succ j => simp [mulLin2D.go, get2D, listGet?]
    | cons r rs ih =>
      intro prev ia ib
      cases ib with
      | zero =>
        simp only [mulLin2D.go, get2D, listGet?, get1D_add1D, h1, get1D_scale1D]
      | succ j =>
        cases j with
        | zero => simpa only [mulLin2D.go, get2D, listGet?] using ih r ia 0
        | succ j' => simpa only [mulLin2D.go, get2D, listGet?] using ih r ia (j' + 1)
  intro ia ib hgt
  unfold mulLin2D
  rw [hgo P [] ia ib]
  have h0 : get2D P ia ib = 0 := hP ia ib (by omega)
  have hia : (if ia = 0 then 0 else cv * get2D P (ia - 1) ib) = 0 := by
    split_ifs with hz
    · rfl
    · rw [hP (ia - 1) ib (by omega)]; ring
  have hib : (match ib with | 0 => get1D [] ia | j + 1 => get2D P ia j) = 0 := by
    cases ib with
    | zero => rfl
    | succ j => exact hP ia j (by omega)
  rw [h0, hia, hib]; ring

/-- Homogenized 2D row Horner evaluation & degree bound. -/
lemma expandRow2DHom_spec (row : Poly1DInt) (a0 da1 da2 : ℤ) {denV : ℕ} (hden : 0 < denV) (deg : ℕ)
    (hrow : degLe1D row deg) :
    degLe2D (expandRow2DHom row a0 da1 da2 denV deg) deg ∧
    ∀ v w : ℝ, evalPoly2D (expandRow2DHom row a0 da1 da2 denV deg) v w =
      (denV : ℝ) ^ deg * evalPoly1D row (((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) / (denV : ℝ)) := by
  have hgo : ∀ (k : ℕ) (acc : Poly2DInt) (m dacc : ℕ),
      degLe2D acc dacc →
      degLe2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc ((denV : ℤ) ^ m)) (dacc + k) ∧
      ∀ v w : ℝ,
        evalPoly2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k acc ((denV : ℤ) ^ m)) v w =
          evalPoly2D acc v w * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ k +
          ∑ j ∈ Finset.range k,
            (get1D row j : ℝ) * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ j *
              (denV : ℝ) ^ (m + (k - 1 - j)) := by
    intro k
    induction k with
    | zero => intro acc m dacc ha; exact ⟨ha, fun _ _ => by simp [expandRow2DHom.go]⟩
    | succ k ih =>
      intro acc m dacc ha
      unfold expandRow2DHom.go
      dsimp only
      have hmulpow : Int.mul ((denV : ℤ) ^ m) (Int.ofNat denV) = (denV : ℤ) ^ (m + 1) := by
        change (denV : ℤ) ^ m * (denV : ℤ) = (denV : ℤ) ^ (m + 1); rw [pow_succ]
      rw [hmulpow]
      have hstep : ∀ next : Poly2DInt,
          degLe2D next (dacc + 1) →
          (∀ v w : ℝ, evalPoly2D next v w =
            evalPoly2D acc v w * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) +
            (get1D row k : ℝ) * (denV : ℝ) ^ m) →
          degLe2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k next ((denV : ℤ) ^ (m + 1))) (dacc + (k + 1)) ∧
          ∀ v w : ℝ,
            evalPoly2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) k next ((denV : ℤ) ^ (m + 1))) v w =
              evalPoly2D acc v w * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ (k + 1) +
              ∑ j ∈ Finset.range (k + 1),
                (get1D row j : ℝ) * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ j *
                  (denV : ℝ) ^ (m + (k + 1 - 1 - j)) := by
        intro next hnd hnev
        obtain ⟨hdeg, hev⟩ := ih next (m + 1) (dacc + 1) hnd
        refine ⟨by rwa [show dacc + (k + 1) = dacc + 1 + k by omega], fun v w => ?_⟩
        rw [hev v w, hnev v w, Finset.sum_range_succ]
        have hsub : ∀ j ∈ Finset.range k, m + 1 + (k - 1 - j) = m + (k - j) := fun j hj => by
          rw [Finset.mem_range] at hj; omega
        have hcongr : ∑ j ∈ Finset.range k,
            (get1D row j : ℝ) * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ j *
              (denV : ℝ) ^ (m + 1 + (k - 1 - j)) =
            ∑ j ∈ Finset.range k,
            (get1D row j : ℝ) * ((a0 : ℝ) + (da1 : ℝ) * v + (da2 : ℝ) * w) ^ j *
              (denV : ℝ) ^ (m + (k - j)) :=
          Finset.sum_congr rfl fun j hj => by rw [hsub j hj]
        rw [hcongr]
        simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]
        ring
      cases acc with
      | nil =>
        refine hstep _ ?_ ?_
        · split_ifs
          · exact fun _ _ _ => rfl
          · intro ia ib hgt
            cases ib with
            | zero => cases ia with | zero => omega | succ _ => simp [get2D, listGet?, get1D]
            | succ _ => simp [get2D, listGet?]
        · intro v w
          split_ifs with h0
          · rw [(intIsZero_iff _).mp h0]; simp [evalPoly2D]
          · simp [evalPoly2D, evalPoly1D]
      | cons r rs =>
        refine hstep _ (degLe2D_addConst2D (degLe2D_mulLin2D ha a0 da1 da2) _) ?_
        intro v w
        simp only [evalPoly2D_addConst2D, evalPoly2D_mulLin2D, int_mul_eq]; push_cast; ring
  unfold expandRow2DHom
  dsimp only
  have hinit_deg : degLe2D (if intIsZero (get1D row deg) then [] else [[get1D row deg]]) 0 := by
    split_ifs
    · exact fun _ _ _ => rfl
    · intro ia ib hgt
      cases ib with
      | zero => cases ia with | zero => omega | succ _ => simp [get2D, listGet?, get1D]
      | succ _ => simp [get2D, listGet?]
  have hg := hgo deg (if intIsZero (get1D row deg) then [] else [[get1D row deg]]) 1 0 hinit_deg
  simp only [pow_one, zero_add] at hg
  obtain ⟨hdeg, hev⟩ := hg
  refine ⟨hdeg, fun v w => ?_⟩
  change evalPoly2D (expandRow2DHom.go row a0 da1 da2 (Int.ofNat denV) deg
    (if intIsZero (get1D row deg) = true then [] else [[get1D row deg]]) (denV : ℤ)) v w = _
  rw [hev v w]
  have hinit_ev : evalPoly2D (if intIsZero (get1D row deg) then [] else [[get1D row deg]]) v w =
      (get1D row deg : ℝ) := by
    split_ifs with h0
    · rw [(intIsZero_iff _).mp h0]; simp [evalPoly2D]
    · simp [evalPoly2D, evalPoly1D]
  rw [hinit_ev, evalPoly1D_eq_sum hrow, Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm]
  have hD : (denV : ℝ) ≠ 0 := by positivity
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hexp : 1 + (deg - 1 - j) = deg - j := by omega
    rw [hexp, div_pow]
    have hpow : (denV : ℝ) ^ deg = (denV : ℝ) ^ j * (denV : ℝ) ^ (deg - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    rw [hpow]; field_simp [hD]
  · rw [div_pow]; field_simp [hD]

lemma evalPoly2D_eq_sum {P : Poly2DInt} {d : ℕ} (hd : degLe2D P d) (a b : ℝ) :
    evalPoly2D P a b =
      ∑ q ∈ Finset.range (d + 1),
        evalPoly1D (match listGet? P q with | none => [] | some r => r) a * b ^ q := by
  induction P generalizing d with
  | nil => simp [evalPoly2D, listGet?, evalPoly1D]
  | cons r rs ih =>
    cases d with
    | zero =>
      have hrs0 : evalPoly2D rs a b = 0 := by
        have hzero : ∀ Q : Poly2DInt, (∀ ia ib, get2D Q ia ib = 0) → evalPoly2D Q a b = 0 := by
          intro Q; induction Q with
          | nil => intro _; rfl
          | cons r' rs' ihq =>
            intro h
            have hr'0 : evalPoly1D r' a = 0 := by
              have h1 : ∀ l : Poly1DInt, (∀ k, get1D l k = 0) → evalPoly1D l a = 0 := by
                intro l; induction l with
                | nil => intro _; rfl
                | cons c l' ihl =>
                  intro hl
                  have hc0 : c = 0 := hl 0
                  simp [evalPoly1D, hc0, ihl (fun k => hl (k + 1))]
              exact h1 r' fun k => h k 0
            simp [evalPoly2D, hr'0, ihq (fun ia ib => h ia (ib + 1))]
        exact hzero rs fun ia ib => hd ia (ib + 1) (by omega)
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      simp only [evalPoly2D, Finset.sum_range_one, listGet?, pow_zero, mul_one, hrs0, mul_zero, add_zero]
    | succ d' =>
      have hdrs : degLe2D rs d' := fun ia ib h => hd ia (ib + 1) (by omega)
      rw [evalPoly2D, ih hdrs]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [listGet?, pow_zero, mul_one, pow_succ, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring

/-- **Master 2D coordinate expansion identity (reference Horner)**: `expandF2DHomRef F T` has total degree `≤ 8`
and evaluates to `T.den^8 · F(a(v, w), b(v, w))`. -/
theorem expandF2DHomRef_spec {F : Poly2DInt} (hF : degLe2D F 8) {T : TriI} (hd : 0 < T.den) :
    degLe2D (expandF2DHomRef F T) 8 ∧
    ∀ v w : ℝ, evalPoly2D (expandF2DHomRef F T) v w =
      (T.den : ℝ) ^ 8 * evalPoly2D F
        (((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ))
        (((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ)) := by
  have hrow_deg : ∀ q ≤ 8, degLe1D (match listGet? F q with | none => [] | some r => r) (8 - q) := by
    intro q hq k hk
    have hgt : 8 < k + q := by omega
    have hz := hF k q hgt
    unfold get2D at hz
    cases hg : listGet? F q with
    | none => rfl
    | some r => rw [hg] at hz; exact hz
  have hgo : ∀ (q : ℕ) (hq : q ≤ 8) (acc : Poly2DInt),
      degLe2D acc (8 - q) →
      degLe2D (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
        (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q acc) 8 ∧
      ∀ v w : ℝ,
        let aV := ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ)
        let Lb := (T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w
        evalPoly2D (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
          (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q acc) v w =
          evalPoly2D acc v w * Lb ^ q +
          ∑ j ∈ Finset.range q,
            (T.den : ℝ) ^ (8 - j) *
              evalPoly1D (match listGet? F j with | none => [] | some r => r) aV * Lb ^ j := by
    intro q
    induction q with
    | zero => intro _ acc ha; exact ⟨by simpa only [expandF2DHomRef.go, Nat.sub_zero] using ha, fun _ _ => by simp [expandF2DHomRef.go]⟩
    | succ q ih =>
      intro hq acc ha
      unfold expandF2DHomRef.go
      dsimp only
      obtain ⟨hQq_deg, hQq_ev⟩ :=
        expandRow2DHom_spec (match listGet? F q with | none => [] | some r => r)
          T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) hd (8 - q) (hrow_deg q (by omega))
      have hstep : ∀ next : Poly2DInt,
          degLe2D next (8 - q) →
          (∀ v w : ℝ, evalPoly2D next v w =
            evalPoly2D acc v w * ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) +
            (T.den : ℝ) ^ (8 - q) *
              evalPoly1D (match listGet? F q with | none => [] | some r => r)
                (((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ))) →
          degLe2D (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
            (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q next) 8 ∧
          ∀ v w : ℝ,
            let aV := ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ)
            let Lb := (T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w
            evalPoly2D (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
              (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) q next) v w =
              evalPoly2D acc v w * Lb ^ (q + 1) +
              ∑ j ∈ Finset.range (q + 1),
                (T.den : ℝ) ^ (8 - j) *
                  evalPoly1D (match listGet? F j with | none => [] | some r => r) aV * Lb ^ j := by
        intro next hnd hnev
        obtain ⟨hdeg, hev⟩ := ih (by omega) next hnd
        refine ⟨hdeg, fun v w => ?_⟩
        dsimp only
        rw [hev v w, hnev v w, Finset.sum_range_succ, pow_succ]
        ring
      cases acc with
      | nil =>
        refine hstep _ hQq_deg fun v w => ?_
        rw [evalPoly2D, zero_mul, zero_add]
        have hq := hQq_ev v w
        simp only [int_sub_eq, Int.cast_sub] at hq
        exact hq
      | cons r rs =>
        have hm := degLe2D_mulLin2D ha T.b0 (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0)
        rw [show 8 - (q + 1) + 1 = 8 - q by omega] at hm
        refine hstep _ (degLe2D_add2D hm hQq_deg) fun v w => ?_
        simp only [evalPoly2D_add2D, evalPoly2D_mulLin2D]
        have hq := hQq_ev v w
        change evalPoly2D (r :: rs) v w * _ +
            evalPoly2D (expandRow2DHom (match listGet? F q with | none => [] | some r => r)
              T.a0 (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0) T.den (8 - q)) v w = _
        rw [hq]
        simp only [int_sub_eq, Int.cast_sub]
  unfold expandF2DHomRef
  dsimp only
  set row8 := match listGet? F 8 with | none => [] | some r => r
  have hinit_deg : degLe2D (if intIsZero (get1D row8 0) then [] else [[get1D row8 0]]) (8 - 8) := by
    split_ifs
    · exact fun _ _ _ => rfl
    · intro ia ib hgt
      cases ib with
      | zero => cases ia with | zero => omega | succ _ => simp [get2D, listGet?, get1D]
      | succ _ => simp [get2D, listGet?]
  obtain ⟨hdeg, hev⟩ := hgo 8 (le_refl 8) (if intIsZero (get1D row8 0) then [] else [[get1D row8 0]]) hinit_deg
  refine ⟨hdeg, fun v w => ?_⟩
  change evalPoly2D (expandF2DHomRef.go F T (Int.sub T.a1 T.a0) (Int.sub T.a2 T.a0)
    (Int.sub T.b1 T.b0) (Int.sub T.b2 T.b0) 8
    (if intIsZero (get1D row8 0) = true then [] else [[get1D row8 0]])) v w = _
  rw [hev v w]
  have hinit_ev : evalPoly2D (if intIsZero (get1D row8 0) then [] else [[get1D row8 0]]) v w =
      evalPoly1D row8 (((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ)) := by
    rw [evalPoly1D_eq_sum (hrow_deg 8 (le_refl 8))]
    rw [show 8 - 8 + 1 = 1 from rfl]
    simp only [Finset.sum_range_one, pow_zero, mul_one, row8]
    split_ifs with h0
    · rw [(intIsZero_iff _).mp h0]; simp [evalPoly2D]
    · simp [evalPoly2D, evalPoly1D]
  rw [hinit_ev]
  conv_rhs => rw [evalPoly2D_eq_sum hF, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  rw [add_comm]
  have hD : (T.den : ℝ) ≠ 0 := by positivity
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [div_pow]
    have hpow : (T.den : ℝ) ^ 8 = (T.den : ℝ) ^ j * (T.den : ℝ) ^ (8 - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    rw [hpow]; field_simp [hD]
  · rw [div_pow]; field_simp [hD]; dsimp only [row8]; ring

end YuQ9.Cert.Poly3D


