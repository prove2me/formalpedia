-- Prove2me | Definitions.hex_27.hex_e3.Def_YuQ9_Cert_KronSOSSound
-- name    : YuQ9_Cert_KronSOSSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T02:28:54.386317+00:00
-- url     : https://prove2.me/theorems/27e3ea4c-9904-52ff-96c4-30243c27a0fc
-- title:
--   YuQ9.Cert.KronSOSSound: verbatim lift of upstream YuQ9/Cert/KronSOSSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/KronSOSSound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 26 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_ad.hex_af.Def_YuQ9_Cert_KronSOSPolySound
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
import Mathlib.Data.Fintype.Fin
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
# `YuQ9.Cert.KronSOSSound`: Soundness of Barycentric Triangle/Prism Bernstein, Triangle-by-Line Splitting & Putinar SOS

Completes the soundness proofs over `ℝ` for `YuQ9.Cert.KronSOS` (importing `YuQ9.Cert.KronSOSPolySound`
for Parts (a) & (b)):
* **Part (c1) (Barycentric Affine Triangle & Prism Bernstein Positivity):**
  - `MemTri2D`, `memTri2D_fundTri_iff`: membership in `conv(v0, v1, v2)` and equivalence with
    `|a| + b ≤ 1 ∧ 0 ≤ b` on `fundTri`.
  - `checkTriLineSignGe_sound`, `checkTriLineSignLe_sound`: constant sign of an affine line on a triangle.
  - `checkTriBernstein_sound`, `checkTriBernsteinAuto_sound`: 2-variable Kronecker check on the
    dehomogenized (`w = 1`) barycentric Bernstein polynomial proves `∀ (a, b) ∈ T, 0 ≤ P(a, b)`.
  - `checkPrismNonneg_sound`, `checkPrismNonnegAuto_sound`: unbounded prism `T × [0, ∞)`.
  - `checkPrismBernstein_sound`, `checkPrismBernsteinAuto_sound`: compact prism `T × [yLo, yHi]`
    via bi-homogeneous `(w = 1, s = 1)` dehomogenization (exact on all edges and endpoints!).
* **Part (c2) (Triangle Subdivision & Exact Triangle-by-Line Splitting):**
  - `triangleSplitTree_sound`: soundness of `checkTriTree` (`splitEdge`, `splitMid4`, `splitLine2`,
    `splitLine3` — exact 2/3/4-triangle subdivisions with zero general convex-hull machinery!).
  - `polygonCover_sound`: covers the entire fundamental domain `{(a, b) : |a| + b ≤ 1, b ≥ 0}`.
* **Part (d) (Putinar / Preordering SOS Positivity):**
  - `checkPutinarSOS_sound`: combines `checkLDLt` + `checkPolyEqKron` on any semialgebraic set
    `K = {x : ∀ g ∈ gs, g(x) ≥ 0}`.
  - `checkPutinarFactoredSOS_sound`: direct factored weighted-squares Putinar SOS soundness.
* **Fast `decide +kernel` smoke `example`s** exercising all five engines (`< 1s` total).
-/

set_option autoImplicit false

namespace YuQ9.Cert

open scoped BigOperators
open MvPolynomial

/-! ## Raw Primitive Rewrite Helpers -/

private theorem nat_add_eq' (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq' (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq' (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq' (a b : Nat) : Nat.div a b = a / b := rfl
private theorem int_mul_eq' (a b : Int) : Int.mul a b = a * b := rfl

/-! ## Part (c1): Affine Triangles, Lines, and Fundamental Domain -/

/-- Membership `(a, b) ∈ conv(T.v0, T.v1, T.v2)`. -/
def MemTri2D (T : Tri2Q) (a b : ℝ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    a = u * T.v0.a.toReal + v * T.v1.a.toReal + w * T.v2.a.toReal ∧
    b = u * T.v0.b.toReal + v * T.v1.b.toReal + w * T.v2.b.toReal

/-- Real value of an affine line `L(a, b) = ca * a + cb * b + c0`. -/
noncomputable def lineEvalReal (L : Line2Q) (a b : ℝ) : ℝ :=
  L.ca.toReal * a + L.cb.toReal * b + L.c0.toReal

/-- Fundamental triangle `fundTri = conv((-1,0), (1,0), (0,1))` equals `{(a, b) : |a| + b ≤ 1, b ≥ 0}`. -/
theorem memTri2D_fundTri_iff (a b : ℝ) :
    MemTri2D fundTri a b ↔ |a| + b ≤ 1 ∧ 0 ≤ b := by
  have hv0a : fundTri.v0.a.toReal = -1 := by simp [fundTri, QInt.toReal]
  have hv0b : fundTri.v0.b.toReal = 0 := by simp [fundTri, QInt.toReal]
  have hv1a : fundTri.v1.a.toReal = 1 := by simp [fundTri, QInt.toReal]
  have hv1b : fundTri.v1.b.toReal = 0 := by simp [fundTri, QInt.toReal]
  have hv2a : fundTri.v2.a.toReal = 0 := by simp [fundTri, QInt.toReal]
  have hv2b : fundTri.v2.b.toReal = 1 := by simp [fundTri, QInt.toReal]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩
    rw [hv0a, hv1a, hv2a] at ha
    rw [hv0b, hv1b, hv2b] at hb
    have ha' : a = v - u := by linarith
    have hb' : b = w := by linarith
    refine ⟨?_, by linarith⟩
    have habs : |a| ≤ u + v := by
      rw [ha', abs_le]
      constructor <;> linarith
    linarith
  · rintro ⟨hab, hb0⟩
    have ha_le : -a ≤ 1 - b := by linarith [neg_le_abs a]
    have ha_ge : a ≤ 1 - b := by linarith [le_abs_self a]
    refine ⟨(1 - b - a) / 2, (1 - b + a) / 2, b, by linarith, by linarith, hb0, by ring, ?_, ?_⟩
    · rw [hv0a, hv1a, hv2a]; ring
    · rw [hv0b, hv1b, hv2b]; ring

theorem ptValid_iff (p : Pt2Q) : ptValid p = true ↔ p.a.valid = true ∧ p.b.valid = true := by
  simp [ptValid, band_eq_true]

theorem triValid_iff (T : Tri2Q) :
    triValid T = true ↔ ptValid T.v0 = true ∧ ptValid T.v1 = true ∧ ptValid T.v2 = true := by
  simp [triValid, band_eq_true]

theorem lineValid_iff (L : Line2Q) :
    lineValid L = true ↔ L.ca.valid = true ∧ L.cb.valid = true ∧ L.c0.valid = true := by
  simp [lineValid, band_eq_true]

theorem lineEvalQ_spec {L : Line2Q} {p : Pt2Q} (hL : lineValid L = true) (hp : ptValid p = true) :
    (lineEvalQ L p).valid = true ∧
    (lineEvalQ L p).toReal = lineEvalReal L p.a.toReal p.b.toReal := by
  rw [lineValid_iff] at hL
  rw [ptValid_iff] at hp
  have hm1 : (qMul L.ca p.a).valid = true := qMul_valid hL.1 hp.1
  have hm2 : (qMul L.cb p.b).valid = true := qMul_valid hL.2.1 hp.2
  have ha1 : (qAdd (qMul L.ca p.a) (qMul L.cb p.b)).valid = true := qAdd_valid hm1 hm2
  refine ⟨qAdd_valid ha1 hL.2.2, ?_⟩
  unfold lineEvalQ lineEvalReal
  rw [qAdd_toReal ha1 hL.2.2, qAdd_toReal hm1 hm2, qMul_toReal, qMul_toReal]

theorem checkTriLineSignGe_sound {L : Line2Q} {T : Tri2Q}
    (hok : checkTriLineSignGe L T = true) {a b : ℝ} (hmem : MemTri2D T a b) :
    0 ≤ lineEvalReal L a b := by
  simp only [checkTriLineSignGe, band_eq_true] at hok
  obtain ⟨hL, hT, h0, h1, h2⟩ := hok
  rw [triValid_iff] at hT
  have hs0 : 0 ≤ lineEvalReal L T.v0.a.toReal T.v0.b.toReal := by
    have := (qLe_sound h0).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.1).2] at this; exact this
  have hs1 : 0 ≤ lineEvalReal L T.v1.a.toReal T.v1.b.toReal := by
    have := (qLe_sound h1).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.2.1).2] at this; exact this
  have hs2 : 0 ≤ lineEvalReal L T.v2.a.toReal T.v2.b.toReal := by
    have := (qLe_sound h2).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.2.2).2] at this; exact this
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  have hlin : lineEvalReal L a b =
      u * lineEvalReal L T.v0.a.toReal T.v0.b.toReal +
      v * lineEvalReal L T.v1.a.toReal T.v1.b.toReal +
      w * lineEvalReal L T.v2.a.toReal T.v2.b.toReal := by
    unfold lineEvalReal
    rw [ha, hb]
    have : L.c0.toReal = (u + v + w) * L.c0.toReal := by rw [hsum, one_mul]
    linarith
  rw [hlin]
  nlinarith

theorem checkTriLineSignLe_sound {L : Line2Q} {T : Tri2Q}
    (hok : checkTriLineSignLe L T = true) {a b : ℝ} (hmem : MemTri2D T a b) :
    lineEvalReal L a b ≤ 0 := by
  simp only [checkTriLineSignLe, band_eq_true] at hok
  obtain ⟨hL, hT, h0, h1, h2⟩ := hok
  rw [triValid_iff] at hT
  have hs0 : lineEvalReal L T.v0.a.toReal T.v0.b.toReal ≤ 0 := by
    have := (qLe_sound h0).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.1).2] at this; exact this
  have hs1 : lineEvalReal L T.v1.a.toReal T.v1.b.toReal ≤ 0 := by
    have := (qLe_sound h1).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.2.1).2] at this; exact this
  have hs2 : lineEvalReal L T.v2.a.toReal T.v2.b.toReal ≤ 0 := by
    have := (qLe_sound h2).2.2
    rw [QInt.zero_toReal, (lineEvalQ_spec hL hT.2.2).2] at this; exact this
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  have hlin : lineEvalReal L a b =
      u * lineEvalReal L T.v0.a.toReal T.v0.b.toReal +
      v * lineEvalReal L T.v1.a.toReal T.v1.b.toReal +
      w * lineEvalReal L T.v2.a.toReal T.v2.b.toReal := by
    unfold lineEvalReal
    rw [ha, hb]
    have : L.c0.toReal = (u + v + w) * L.c0.toReal := by rw [hsum, one_mul]
    linarith
  rw [hlin]
  nlinarith

/-! ## Common Denominators & General Homogeneity Dehomogenization Lemma -/

theorem scaleCoord_toReal {M : Nat} {q : QInt} (hq : q.valid = true) (hdvd : q.d ∣ M) :
    (scaleCoord M q : ℝ) = (M : ℝ) * q.toReal := by
  have hqd : (q.d : ℝ) ≠ 0 := (QInt.d_pos hq).ne'
  have hdiv : ((M / q.d : Nat) : ℝ) * (q.d : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  unfold scaleCoord QInt.toReal
  simp only [int_mul_eq', nat_div_eq', Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  calc (q.n : ℝ) * ((M / q.d : Nat) : ℝ)
      = (q.n : ℝ) * (((M / q.d : Nat) : ℝ) * (q.d : ℝ)) / (q.d : ℝ) := by field_simp [hqd]
    _ = (M : ℝ) * ((q.n : ℝ) / (q.d : ℝ)) := by rw [hdiv]; ring

theorem triDenom_spec {T : Tri2Q} (hT : triValid T = true) :
    0 < triDenom T ∧
    T.v0.a.d ∣ triDenom T ∧ T.v0.b.d ∣ triDenom T ∧
    T.v1.a.d ∣ triDenom T ∧ T.v1.b.d ∣ triDenom T ∧
    T.v2.a.d ∣ triDenom T ∧ T.v2.b.d ∣ triDenom T := by
  rw [triValid_iff, ptValid_iff, ptValid_iff, ptValid_iff] at hT
  obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hT
  rw [QInt.valid_iff] at h0a h0b h1a h1b h2a h2b
  set L0 := natLcm T.v0.a.d T.v0.b.d
  set L1 := natLcm T.v1.a.d T.v1.b.d
  set L2 := natLcm T.v2.a.d T.v2.b.d
  set L12 := natLcm L1 L2
  have hL0 : 0 < L0 := natLcm_pos h0a h0b
  have hL1 : 0 < L1 := natLcm_pos h1a h1b
  have hL2 : 0 < L2 := natLcm_pos h2a h2b
  have hL12 : 0 < L12 := natLcm_pos hL1 hL2
  refine ⟨natLcm_pos hL0 hL12,
    (natLcm_dvd_left h0a).trans (natLcm_dvd_left hL0),
    (natLcm_dvd_right h0a).trans (natLcm_dvd_left hL0),
    (natLcm_dvd_left h1a).trans ((natLcm_dvd_left hL1).trans (natLcm_dvd_right hL0)),
    (natLcm_dvd_right h1a).trans ((natLcm_dvd_left hL1).trans (natLcm_dvd_right hL0)),
    (natLcm_dvd_left h2a).trans ((natLcm_dvd_right hL1).trans (natLcm_dvd_right hL0)),
    (natLcm_dvd_right h2a).trans ((natLcm_dvd_right hL1).trans (natLcm_dvd_right hL0))⟩

/-- **Master Dehomogenization Lemma (`coeff_nonneg_of_proj_inj`):**
if a specialization algebra hom `φ : ℤ[X_0..X_{k₁-1}] →ₐ ℤ[X_0..X_{k₂-1}]` maps every monomial
`monomial s c` to `monomial (proj s) c`, and `proj` is injective on `F.support` (as holds for
`w = 1` on any homogeneous polynomial, or `(w = 1, s = 1)` on any bi-homogeneous polynomial!),
then nonnegativity of all coefficients of `φ F` implies nonnegativity of ALL coefficients of `F`. -/
theorem coeff_nonneg_of_proj_inj {k₁ k₂ : Nat}
    (φ : MvPolynomial (Fin k₁) ℤ →ₐ[ℤ] MvPolynomial (Fin k₂) ℤ)
    (proj : (Fin k₁ →₀ ℕ) → (Fin k₂ →₀ ℕ))
    (hφ : ∀ s c, φ (MvPolynomial.monomial s c) = MvPolynomial.monomial (proj s) c)
    {F : MvPolynomial (Fin k₁) ℤ}
    (hinj : ∀ s₁ ∈ F.support, ∀ s₂ ∈ F.support, proj s₁ = proj s₂ → s₁ = s₂)
    (hnn : ∀ n, 0 ≤ (φ F).coeff n) :
    ∀ m, 0 ≤ F.coeff m := by
  intro m
  by_cases hm : m ∈ F.support
  · have hcoeff : (φ F).coeff (proj m) = F.coeff m := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hφ, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro s hs hne
        rw [hφ, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact hne (hinj s hs m hm heq)
      · intro hnot; exact absurd hm hnot
    rw [← hcoeff]
    exact hnn (proj m)
  · rw [MvPolynomial.notMem_support_iff.mp hm]

/-- If every coefficient of `F : MvPolynomial (Fin k) ℤ` is `≥ 0`, then `aeval x F ≥ 0` on `[0, ∞)^k`. -/
theorem aeval_nonneg_of_coeff_nonneg {k : Nat} {F : MvPolynomial (Fin k) ℤ}
    (hnn : ∀ m, 0 ≤ F.coeff m) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ MvPolynomial.aeval x F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_nonneg fun m _ => ?_
  have hc : (0 : ℝ) ≤ (algebraMap ℤ ℝ (F.coeff m)) := by
    rw [eq_intCast]; exact_mod_cast hnn m
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

/-! ## Barycentric Triangle Homogenization & `checkTriBernstein_sound` -/

private theorem aeval_C_real {k : Nat} (x : Fin k → ℝ) (c : ℤ) :
    MvPolynomial.aeval x (MvPolynomial.C c) = (c : ℝ) := by
  simp

private noncomputable def evalW1_3 : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℤ)]

private theorem evalW1_3_C (c : ℤ) : evalW1_3 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalW1_3]

private noncomputable def projW1_3 (s : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![s 0, s 1]

private theorem evalW1_3_monomial (s : Fin 3 →₀ ℕ) (c : ℤ) :
    evalW1_3 (MvPolynomial.monomial s c) = MvPolynomial.monomial (projW1_3 s) c := by
  rw [MvPolynomial.monomial_eq, map_mul, evalW1_3_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
  simp only [evalW1_3, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [projW1_3]

private theorem homog3_add {d : Nat} {F1 F2 : MvPolynomial (Fin 3) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (F1 + F2).support, m 0 + m 1 + m 2 = d := fun m hm =>
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h1 m) (h2 m)

private theorem homog3_neg {d : Nat} {F : MvPolynomial (Fin 3) ℤ}
    (h : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (-F).support, m 0 + m 1 + m 2 = d := fun m hm => by
  rw [MvPolynomial.support_neg] at hm; exact h m hm

private theorem homog3_sub {d : Nat} {F1 F2 : MvPolynomial (Fin 3) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (F1 - F2).support, m 0 + m 1 + m 2 = d := by
  rw [sub_eq_add_neg]; exact homog3_add h1 (homog3_neg h2)

private theorem homog3_mul {d1 d2 : Nat} {F1 F2 : MvPolynomial (Fin 3) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d1)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d2) :
    ∀ m ∈ (F1 * F2).support, m 0 + m 1 + m 2 = d1 + d2 := by
  intro m hm
  have hmem := MvPolynomial.support_mul F1 F2 hm
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  simp only [Finsupp.add_apply]
  have := h1 a ha; have := h2 b hb; omega

private theorem homog3_pow {d : Nat} {F : MvPolynomial (Fin 3) ℤ}
    (h : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) :
    ∀ n m, m ∈ (F ^ n).support → m 0 + m 1 + m 2 = d * n
  | 0, m, hm => by
    have h1 : (1 : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C 1 := rfl
    rw [pow_zero, h1] at hm
    by_cases h0 : (1 : ℤ) = 0
    · omega
    · rw [MvPolynomial.support_C, if_neg h0, Finset.mem_singleton] at hm
      subst hm; simp
  | n + 1, m, hm => by
    rw [pow_succ] at hm
    have := homog3_mul (homog3_pow h n) h m hm
    omega

private theorem homog3_lin (c0 c1 c2 : ℤ) :
    ∀ m ∈ (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ).support,
      m 0 + m 1 + m 2 = 1 := by
  have hterm : ∀ (c : ℤ) (i : Fin 3),
      ∀ m ∈ (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 3) ℤ).support,
        m 0 + m 1 + m 2 = 1 := by
    intro c i m hm
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hmEq
    fin_cases i <;> simp
  exact homog3_add (homog3_add (hterm c0 0) (hterm c1 1)) (hterm c2 2)

private theorem sparseMaxDegAB_ge :
    ∀ (ts : List (Int × List Nat)) (acc : Nat), acc ≤ sparseMaxDegAB ts acc
  | [], _ => le_rfl
  | (_, _) :: ts, acc =>
    (le_max_left acc _).trans (sparseMaxDegAB_ge ts _)

private theorem sparseMaxDegAB_mem :
    ∀ (ts : List (Int × List Nat)) (acc : Nat) (p : Int × List Nat),
      p ∈ ts → getNatD p.2 0 + getNatD p.2 1 ≤ sparseMaxDegAB ts acc
  | [], _, _, hp => nomatch hp
  | (c, exps) :: ts, acc, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (le_max_right acc (getNatD exps 0 + getNatD exps 1)).trans (sparseMaxDegAB_ge ts _)
    · exact sparseMaxDegAB_mem ts _ p hp'

private theorem homogSparseTri_spec
    {Ua Ub S : PolyExpr} {Ua3 Ub3 S3 : MvPolynomial (Fin 3) ℤ}
    (hUaH : ∀ m ∈ Ua3.support, m 0 + m 1 + m 2 = 1)
    (hUbH : ∀ m ∈ Ub3.support, m 0 + m 1 + m 2 = 1)
    (hSH  : ∀ m ∈ S3.support,  m 0 + m 1 + m 2 = 1)
    (hUaW : evalW1_3 Ua3 = toMvPoly 2 Ua)
    (hUbW : evalW1_3 Ub3 = toMvPoly 2 Ub)
    (hSW  : evalW1_3 S3  = toMvPoly 2 S)
    {M : ℕ} {a b : ℝ} {u v w : ℝ}
    (hUaE : MvPolynomial.aeval ![u, v, w] Ua3 = (M : ℝ) * a)
    (hUbE : MvPolynomial.aeval ![u, v, w] Ub3 = (M : ℝ) * b)
    (hSE  : MvPolynomial.aeval ![u, v, w] S3  = (M : ℝ))
    (D : Nat) :
    ∀ (ts : List (Int × List Nat)),
      (∀ p ∈ ts, getNatD p.2 0 + getNatD p.2 1 ≤ D) →
      ∃ F : MvPolynomial (Fin 3) ℤ,
        (∀ m ∈ F.support, m 0 + m 1 + m 2 = D) ∧
        evalW1_3 F = toMvPoly 2 (homogSparseTri Ua Ub S D ts) ∧
        MvPolynomial.aeval ![u, v, w] F = (M : ℝ) ^ D * evalReal 2 (.sparse ts) ![a, b] := by
  intro ts
  induction ts with
  | nil =>
    intro _
    refine ⟨0, fun m hm => by simp at hm, by simp [homogSparseTri, toMvPoly], ?_⟩
    simp [evalReal_sparse_nil]
  | cons p ts ih =>
    rcases p with ⟨c, exps⟩
    intro hle
    have hD : getNatD exps 0 + getNatD exps 1 ≤ D := hle (c, exps) (List.mem_cons_self ..)
    set ea := getNatD exps 0
    set eb := getNatD exps 1
    set rem := D - (ea + eb)
    set Ft : MvPolynomial (Fin 3) ℤ := MvPolynomial.C c * (Ua3 ^ ea * (Ub3 ^ eb * S3 ^ rem))
    have hFtH : ∀ m ∈ Ft.support, m 0 + m 1 + m 2 = D := by
      have hC : ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 3) ℤ).support, m 0 + m 1 + m 2 = 0 := by
        intro m hm
        by_cases hc : c = 0
        · subst hc; simp at hm
        · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp
      have h1 := homog3_mul hC (homog3_mul (homog3_pow hUaH ea)
        (homog3_mul (homog3_pow hUbH eb) (homog3_pow hSH rem)))
      intro m hm
      have := h1 m hm
      omega
    have hFtW : evalW1_3 Ft =
        toMvPoly 2 (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.pow S rem)))) := by
      simp only [Ft, toMvPoly, map_mul, map_pow, evalW1_3_C, hUaW, hUbW, hSW]
    have hFtE : MvPolynomial.aeval ![u, v, w] Ft =
        (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb)) := by
      simp only [Ft, map_mul, map_pow, aeval_C_real, hUaE, hUbE, hSE]
      rw [mul_pow, mul_pow]
      have hpow : (M : ℝ) ^ ea * (M : ℝ) ^ eb * (M : ℝ) ^ rem = (M : ℝ) ^ D := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (c : ℝ) * ((M : ℝ) ^ ea * a ^ ea * ((M : ℝ) ^ eb * b ^ eb * (M : ℝ) ^ rem))
          = ((M : ℝ) ^ ea * (M : ℝ) ^ eb * (M : ℝ) ^ rem) * ((c : ℝ) * (a ^ ea * b ^ eb)) := by ring
        _ = (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb)) := by rw [hpow]
    cases ts with
    | nil =>
      refine ⟨Ft, hFtH, by simpa [homogSparseTri, nat_sub_eq', nat_add_eq'] using hFtW, ?_⟩
      rw [evalReal_sparse_cons, evalReal_sparse_nil, add_zero, Fin.prod_univ_two]
      simpa [ea, eb] using hFtE
    | cons p2 ts' =>
      obtain ⟨Frest, hrestH, hrestW, hrestE⟩ := ih (fun q hq => hle q (List.mem_cons_of_mem _ hq))
      refine ⟨Ft + Frest, homog3_add hFtH hrestH, ?_, ?_⟩
      · change evalW1_3 (Ft + Frest) = toMvPoly 2 (.add
          (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.pow S rem))))
          (homogSparseTri Ua Ub S D (p2 :: ts')))
        rw [map_add, toMvPoly, hFtW, hrestW]
      · rw [map_add, hFtE, hrestE]
        rw [evalReal_sparse_cons 2 c exps (p2 :: ts'), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        change (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb)) + (M : ℝ) ^ D * evalReal 2 (.sparse (p2 :: ts')) ![a, b] =
          (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb) + evalReal 2 (.sparse (p2 :: ts')) ![a, b])
        ring

private theorem homogTriAux_spec
    {Ua Ub S : PolyExpr} {Ua3 Ub3 S3 : MvPolynomial (Fin 3) ℤ}
    (hUaH : ∀ m ∈ Ua3.support, m 0 + m 1 + m 2 = 1)
    (hUbH : ∀ m ∈ Ub3.support, m 0 + m 1 + m 2 = 1)
    (hSH  : ∀ m ∈ S3.support,  m 0 + m 1 + m 2 = 1)
    (hUaW : evalW1_3 Ua3 = toMvPoly 2 Ua)
    (hUbW : evalW1_3 Ub3 = toMvPoly 2 Ub)
    (hSW  : evalW1_3 S3  = toMvPoly 2 S)
    {M : ℕ} {a b : ℝ} {u v w : ℝ}
    (hUaE : MvPolynomial.aeval ![u, v, w] Ua3 = (M : ℝ) * a)
    (hUbE : MvPolynomial.aeval ![u, v, w] Ub3 = (M : ℝ) * b)
    (hSE  : MvPolynomial.aeval ![u, v, w] S3  = (M : ℝ)) :
    ∀ (e : PolyExpr), varsInRange 2 e = true →
      ∃ F : MvPolynomial (Fin 3) ℤ,
        (∀ m ∈ F.support, m 0 + m 1 + m 2 = (homogTriAux Ua Ub S e).1) ∧
        evalW1_3 F = toMvPoly 2 (homogTriAux Ua Ub S e).2 ∧
        MvPolynomial.aeval ![u, v, w] F = (M : ℝ) ^ (homogTriAux Ua Ub S e).1 * evalReal 2 e ![a, b] := by
  intro e
  induction e with
  | const c =>
    intro _
    refine ⟨MvPolynomial.C c, ?_, by simp [homogTriAux, toMvPoly], by simp [homogTriAux]⟩
    intro m hm
    by_cases hc : c = 0
    · subst hc; simp at hm
    · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp [homogTriAux]
  | var idx =>
    intro hvars
    simp only [varsInRange, Nat.blt_eq] at hvars
    match idx with
    | 0 => exact ⟨Ua3, hUaH, hUaW, by simp [homogTriAux, hUaE]⟩
    | 1 => exact ⟨Ub3, hUbH, hUbW, by simp [homogTriAux, hUbE]⟩
    | idx + 2 => omega
  | neg e ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    refine ⟨-F, homog3_neg hH, by simp [homogTriAux, toMvPoly, hW], ?_⟩
    simp [homogTriAux, hE]
  | add e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    simp only [homogTriAux, alignHomog]
    set d1 := (homogTriAux Ua Ub S e1).1
    set d2 := (homogTriAux Ua Ub S e2).1
    by_cases hle : d1 ≤ d2
    · have hble : Nat.ble d1 d2 = true := Nat.ble_eq.mpr hle
      rw [hble, bsel_true]
      by_cases heq : d1 = d2
      · have hbeq : Nat.beq d1 d2 = true := Nat.beq_eq.mpr heq
        rw [hbeq, bsel_true]
        refine ⟨F1 + F2, homog3_add hH1 (by simpa [heq] using hH2),
          by simp [toMvPoly, hW1, hW2], ?_⟩
        rw [map_add, hE1, hE2, ← heq, evalReal_add]; ring
      · have hbeq : Nat.beq d1 d2 = false := by
          cases h : Nat.beq d1 d2 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heq
        rw [hbeq, bsel_false]
        refine ⟨F1 * S3 ^ (d2 - d1) + F2, ?_, ?_, ?_⟩
        · have h1 := homog3_mul hH1 (homog3_pow hSH (d2 - d1))
          exact homog3_add (fun m hm => by have := h1 m hm; omega) hH2
        · simp only [toMvPoly, nat_sub_eq', map_add, map_mul, map_pow, hW1, hW2, hSW]
        · rw [map_add, map_mul, map_pow, hE1, hE2, hSE, evalReal_add]
          have hp : (M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1) = (M : ℝ) ^ d2 := by
            rw [← pow_add]; congr 1; omega
          calc (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] * (M : ℝ) ^ (d2 - d1) + (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b]
              = ((M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1)) * evalReal 2 e1 ![a, b] + (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b] := by ring
            _ = (M : ℝ) ^ d2 * (evalReal 2 e1 ![a, b] + evalReal 2 e2 ![a, b]) := by rw [hp]; ring
    · have hble : Nat.ble d1 d2 = false := by
        cases h : Nat.ble d1 d2 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hle
      rw [hble, bsel_false]
      refine ⟨F1 + F2 * S3 ^ (d1 - d2), ?_, ?_, ?_⟩
      · have h2 := homog3_mul hH2 (homog3_pow hSH (d1 - d2))
        exact homog3_add hH1 (fun m hm => by have := h2 m hm; omega)
      · simp only [toMvPoly, nat_sub_eq', map_add, map_mul, map_pow, hW1, hW2, hSW]
      · rw [map_add, map_mul, map_pow, hE1, hE2, hSE, evalReal_add]
        have hp : (M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2) = (M : ℝ) ^ d1 := by
          rw [← pow_add]; congr 1; omega
        calc (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] + (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b] * (M : ℝ) ^ (d1 - d2)
            = (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] + ((M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2)) * evalReal 2 e2 ![a, b] := by ring
          _ = (M : ℝ) ^ d1 * (evalReal 2 e1 ![a, b] + evalReal 2 e2 ![a, b]) := by rw [hp]; ring
  | sub e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    simp only [homogTriAux, alignHomog]
    set d1 := (homogTriAux Ua Ub S e1).1
    set d2 := (homogTriAux Ua Ub S e2).1
    by_cases hle : d1 ≤ d2
    · have hble : Nat.ble d1 d2 = true := Nat.ble_eq.mpr hle
      rw [hble, bsel_true]
      by_cases heq : d1 = d2
      · have hbeq : Nat.beq d1 d2 = true := Nat.beq_eq.mpr heq
        rw [hbeq, bsel_true]
        refine ⟨F1 - F2, homog3_sub hH1 (by simpa [heq] using hH2),
          by simp [toMvPoly, hW1, hW2], ?_⟩
        rw [map_sub, hE1, hE2, ← heq, evalReal_sub]; ring
      · have hbeq : Nat.beq d1 d2 = false := by
          cases h : Nat.beq d1 d2 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heq
        rw [hbeq, bsel_false]
        refine ⟨F1 * S3 ^ (d2 - d1) - F2, ?_, ?_, ?_⟩
        · have h1 := homog3_mul hH1 (homog3_pow hSH (d2 - d1))
          exact homog3_sub (fun m hm => by have := h1 m hm; omega) hH2
        · simp only [toMvPoly, nat_sub_eq', map_sub, map_mul, map_pow, hW1, hW2, hSW]
        · rw [map_sub, map_mul, map_pow, hE1, hE2, hSE, evalReal_sub]
          have hp : (M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1) = (M : ℝ) ^ d2 := by
            rw [← pow_add]; congr 1; omega
          calc (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] * (M : ℝ) ^ (d2 - d1) - (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b]
              = ((M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1)) * evalReal 2 e1 ![a, b] - (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b] := by ring
            _ = (M : ℝ) ^ d2 * (evalReal 2 e1 ![a, b] - evalReal 2 e2 ![a, b]) := by rw [hp]; ring
    · have hble : Nat.ble d1 d2 = false := by
        cases h : Nat.ble d1 d2 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hle
      rw [hble, bsel_false]
      refine ⟨F1 - F2 * S3 ^ (d1 - d2), ?_, ?_, ?_⟩
      · have h2 := homog3_mul hH2 (homog3_pow hSH (d1 - d2))
        exact homog3_sub hH1 (fun m hm => by have := h2 m hm; omega)
      · simp only [toMvPoly, nat_sub_eq', map_sub, map_mul, map_pow, hW1, hW2, hSW]
      · rw [map_sub, map_mul, map_pow, hE1, hE2, hSE, evalReal_sub]
        have hp : (M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2) = (M : ℝ) ^ d1 := by
          rw [← pow_add]; congr 1; omega
        calc (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] - (M : ℝ) ^ d2 * evalReal 2 e2 ![a, b] * (M : ℝ) ^ (d1 - d2)
            = (M : ℝ) ^ d1 * evalReal 2 e1 ![a, b] - ((M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2)) * evalReal 2 e2 ![a, b] := by ring
          _ = (M : ℝ) ^ d1 * (evalReal 2 e1 ![a, b] - evalReal 2 e2 ![a, b]) := by rw [hp]; ring
  | mul e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    refine ⟨F1 * F2, homog3_mul hH1 hH2, by simp [homogTriAux, toMvPoly, hW1, hW2], ?_⟩
    simp only [homogTriAux, nat_add_eq', map_mul, hE1, hE2, evalReal_mul, pow_add]
    ring
  | pow e n ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    refine ⟨F ^ n, homog3_pow hH n, by simp [homogTriAux, toMvPoly, hW], ?_⟩
    simp only [homogTriAux, nat_mul_eq', map_pow, hE, evalReal_pow, mul_pow, pow_mul]
  | sparse ts =>
    intro _
    exact homogSparseTri_spec hUaH hUbH hSH hUaW hUbW hSW hUaE hUbE hSE
      (sparseMaxDegAB ts 0) ts (fun p hp => sparseMaxDegAB_mem ts 0 p hp)

private theorem evalW1_3_lin_eq (c0 c1 c2 : ℤ) :
    evalW1_3 (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2) =
    toMvPoly 2 (PolyExpr.sparse [(c0, [1, 0]), (c1, [0, 1]), (c2, [0, 0])]) := by
  simp only [map_add, map_mul, evalW1_3_C, toMvPoly, sparseToMvPoly, Fin.prod_univ_two, getNatD,
    pow_one, pow_zero, mul_one, one_mul, add_zero]
  simp only [evalW1_3, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  ring

/-- **Barycentric Affine Triangle Bernstein Positivity Soundness (`checkTriBernstein_sound`):**
if `checkTriBernstein B elev T e = true`, then `0 ≤ evalReal 2 e ![a, b]` for EVERY `(a, b) ∈ T`
(including all edges and corners!). -/
theorem checkTriBernstein_sound {B elev : Nat} {T : Tri2Q} {e : PolyExpr}
    (hok : checkTriBernstein B elev T e = true) {a b : ℝ} (hmem : MemTri2D T a b) :
    0 ≤ evalReal 2 e ![a, b] := by
  simp only [checkTriBernstein, band_eq_true] at hok
  obtain ⟨hT, hvars, hkron⟩ := hok
  obtain ⟨hMpos, hd0a, hd0b, hd1a, hd1b, hd2a, hd2b⟩ := triDenom_spec hT
  have hTv := hT
  rw [triValid_iff, ptValid_iff, ptValid_iff, ptValid_iff] at hTv
  obtain ⟨⟨hv0a, hv0b⟩, ⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩ := hTv
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  set M := triDenom T
  set Ua3 : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.C (scaleCoord M T.v0.a) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord M T.v1.a) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord M T.v2.a) * MvPolynomial.X 2
  set Ub3 : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.C (scaleCoord M T.v0.b) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord M T.v1.b) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord M T.v2.b) * MvPolynomial.X 2
  set S3 : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 0 +
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 1 +
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 2
  set S1_3 : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2
  have hUaE : MvPolynomial.aeval ![u, v, w] Ua3 = (M : ℝ) * a := by
    simp only [Ua3, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0a hd0a, scaleCoord_toReal hv1a hd1a, scaleCoord_toReal hv2a hd2a, ha]
    ring
  have hUbE : MvPolynomial.aeval ![u, v, w] Ub3 = (M : ℝ) * b := by
    simp only [Ub3, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0b hd0b, scaleCoord_toReal hv1b hd1b, scaleCoord_toReal hv2b hd2b, hb]
    ring
  have hSE : MvPolynomial.aeval ![u, v, w] S3 = (M : ℝ) := by
    simp only [S3, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.ofNat_eq_natCast, Int.cast_natCast]
    calc (M : ℝ) * u + (M : ℝ) * v + (M : ℝ) * w = (M : ℝ) * (u + v + w) := by ring
      _ = (M : ℝ) := by rw [hsum, mul_one]
  obtain ⟨F0, hF0H, hF0W, hF0E⟩ := homogTriAux_spec
    (homog3_lin _ _ _) (homog3_lin _ _ _) (homog3_lin _ _ _)
    (evalW1_3_lin_eq _ _ _) (evalW1_3_lin_eq _ _ _) (evalW1_3_lin_eq _ _ _)
    hUaE hUbE hSE e hvars
  set d0 := (homogTriAux _ _ _ e).1
  have hF_full : ∃ F : MvPolynomial (Fin 3) ℤ,
      (∀ m ∈ F.support, m 0 + m 1 + m 2 = d0 + elev) ∧
      evalW1_3 F = toMvPoly 2 (homogTriExpr T elev e) ∧
      MvPolynomial.aeval ![u, v, w] F = (M : ℝ) ^ d0 * evalReal 2 e ![a, b] := by
    cases elev with
    | zero =>
      exact ⟨F0, by simpa using hF0H, hF0W, hF0E⟩
    | succ k =>
      refine ⟨F0 * S1_3 ^ (k + 1), ?_, ?_, ?_⟩
      · have h1 := homog3_mul hF0H (homog3_pow (homog3_lin 1 1 1) (k + 1))
        intro m hm; have := h1 m hm; omega
      · simp only [homogTriExpr, toMvPoly, map_mul, map_pow, hF0W]
        congr 2
        exact evalW1_3_lin_eq 1 1 1
      · rw [map_mul, map_pow, hF0E]
        have hS1E : MvPolynomial.aeval ![u, v, w] S1_3 = 1 := by
          simp only [S1_3, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Int.cast_one, one_mul]
          exact hsum
        rw [hS1E, one_pow, mul_one]
  obtain ⟨F, hFH, hFW, hFE⟩ := hF_full
  have hcoeff_nn : ∀ m, 0 ≤ F.coeff m := by
    refine coeff_nonneg_of_proj_inj evalW1_3 projW1_3 evalW1_3_monomial ?_ ?_
    · intro s1 hs1 s2 hs2 heq
      have h1 := hFH s1 hs1
      have h2 := hFH s2 hs2
      have h0 : s1 0 = s2 0 := by simpa [projW1_3] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1' : s1 1 = s2 1 := by simpa [projW1_3] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      ext i; fin_cases i
      · exact h0
      · exact h1'
      · change s1 2 = s2 2; omega
    · intro n
      rw [hFW]
      exact checkNonnegKron_sound hkron n
  have hval_nn : 0 ≤ MvPolynomial.aeval ![u, v, w] F :=
    aeval_nonneg_of_coeff_nonneg hcoeff_nn (fun i => by fin_cases i <;> assumption)
  rw [hFE] at hval_nn
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ d0 := by positivity
  exact nonneg_of_mul_nonneg_right hval_nn hMpow_pos

theorem checkTriBernsteinAuto_sound {elev : Nat} {T : Tri2Q} {e : PolyExpr}
    (hok : checkTriBernsteinAuto elev T e = true) {a b : ℝ} (hmem : MemTri2D T a b) :
    0 ≤ evalReal 2 e ![a, b] :=
  checkTriBernstein_sound hok hmem

/-! ## Unbounded Prism `T × [0, ∞)` (`checkPrismNonneg_sound`) -/

private noncomputable def evalW1_4 : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 2]

private theorem evalW1_4_C (c : ℤ) : evalW1_4 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalW1_4]

private noncomputable def projW1_4 (s : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![s 0, s 1, s 3]

private theorem evalW1_4_monomial (s : Fin 4 →₀ ℕ) (c : ℤ) :
    evalW1_4 (MvPolynomial.monomial s c) = MvPolynomial.monomial (projW1_4 s) c := by
  rw [MvPolynomial.monomial_eq, map_mul, evalW1_4_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_four]
  simp only [evalW1_4, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [projW1_4]

private theorem homog4_add {d : Nat} {F1 F2 : MvPolynomial (Fin 4) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (F1 + F2).support, m 0 + m 1 + m 2 = d := fun m hm =>
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h1 m) (h2 m)

private theorem homog4_neg {d : Nat} {F : MvPolynomial (Fin 4) ℤ}
    (h : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (-F).support, m 0 + m 1 + m 2 = d := fun m hm => by
  rw [MvPolynomial.support_neg] at hm; exact h m hm

private theorem homog4_sub {d : Nat} {F1 F2 : MvPolynomial (Fin 4) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d) :
    ∀ m ∈ (F1 - F2).support, m 0 + m 1 + m 2 = d := by
  rw [sub_eq_add_neg]; exact homog4_add h1 (homog4_neg h2)

private theorem homog4_mul {d1 d2 : Nat} {F1 F2 : MvPolynomial (Fin 4) ℤ}
    (h1 : ∀ m ∈ F1.support, m 0 + m 1 + m 2 = d1)
    (h2 : ∀ m ∈ F2.support, m 0 + m 1 + m 2 = d2) :
    ∀ m ∈ (F1 * F2).support, m 0 + m 1 + m 2 = d1 + d2 := by
  intro m hm
  have hmem := MvPolynomial.support_mul F1 F2 hm
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  simp only [Finsupp.add_apply]
  have := h1 a ha; have := h2 b hb; omega

private theorem homog4_pow {d : Nat} {F : MvPolynomial (Fin 4) ℤ}
    (h : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) :
    ∀ n m, m ∈ (F ^ n).support → m 0 + m 1 + m 2 = d * n
  | 0, m, hm => by
    have h1 : (1 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 1 := rfl
    rw [pow_zero, h1] at hm
    by_cases h0 : (1 : ℤ) = 0
    · omega
    · rw [MvPolynomial.support_C, if_neg h0, Finset.mem_singleton] at hm
      subst hm; simp
  | n + 1, m, hm => by
    rw [pow_succ] at hm
    have := homog4_mul (homog4_pow h n) h m hm
    omega

private theorem homog4_lin (c0 c1 c2 : ℤ) :
    ∀ m ∈ (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ).support,
      m 0 + m 1 + m 2 = 1 := by
  have hterm : ∀ (c : ℤ) (i : Fin 3),
      ∀ m ∈ (MvPolynomial.C c * MvPolynomial.X i.castSucc : MvPolynomial (Fin 4) ℤ).support,
        m 0 + m 1 + m 2 = 1 := by
    intro c i m hm
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hmEq
    fin_cases i <;> simp
  exact homog4_add (homog4_add (hterm c0 0) (hterm c1 1)) (hterm c2 2)

private theorem homog4_X3 :
    ∀ m ∈ (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ).support, m 0 + m 1 + m 2 = 0 := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private theorem evalW1_4_lin_eq (c0 c1 c2 : ℤ) :
    evalW1_4 (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2) =
    toMvPoly 3 (PolyExpr.sparse [(c0, [1, 0, 0]), (c1, [0, 1, 0]), (c2, [0, 0, 0])]) := by
  simp only [map_add, map_mul, evalW1_4_C, toMvPoly, sparseToMvPoly, Fin.prod_univ_three, getNatD,
    pow_one, pow_zero, mul_one, one_mul, add_zero]
  simp only [evalW1_4, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  ring

private theorem homogSparsePrismUnb_spec
    {Ua Ub S : PolyExpr} {Ua4 Ub4 S4 : MvPolynomial (Fin 4) ℤ}
    (hUaH : ∀ m ∈ Ua4.support, m 0 + m 1 + m 2 = 1)
    (hUbH : ∀ m ∈ Ub4.support, m 0 + m 1 + m 2 = 1)
    (hSH  : ∀ m ∈ S4.support,  m 0 + m 1 + m 2 = 1)
    (hUaW : evalW1_4 Ua4 = toMvPoly 3 Ua)
    (hUbW : evalW1_4 Ub4 = toMvPoly 3 Ub)
    (hSW  : evalW1_4 S4  = toMvPoly 3 S)
    {M : ℕ} {a b y u v w : ℝ}
    (hUaE : MvPolynomial.aeval ![u, v, w, y] Ua4 = (M : ℝ) * a)
    (hUbE : MvPolynomial.aeval ![u, v, w, y] Ub4 = (M : ℝ) * b)
    (hSE  : MvPolynomial.aeval ![u, v, w, y] S4  = (M : ℝ))
    (D : Nat) :
    ∀ (ts : List (Int × List Nat)),
      (∀ p ∈ ts, getNatD p.2 0 + getNatD p.2 1 ≤ D) →
      ∃ F : MvPolynomial (Fin 4) ℤ,
        (∀ m ∈ F.support, m 0 + m 1 + m 2 = D) ∧
        evalW1_4 F = toMvPoly 3 (homogSparsePrismUnb Ua Ub S D ts) ∧
        MvPolynomial.aeval ![u, v, w, y] F = (M : ℝ) ^ D * evalReal 3 (.sparse ts) ![a, b, y] := by
  intro ts
  induction ts with
  | nil =>
    intro _
    exact ⟨0, fun m hm => by simp at hm, by simp [homogSparsePrismUnb, toMvPoly],
      by simp [evalReal_sparse_nil]⟩
  | cons p ts ih =>
    rcases p with ⟨c, exps⟩
    intro hle
    have hD : getNatD exps 0 + getNatD exps 1 ≤ D := hle (c, exps) (List.mem_cons_self ..)
    set ea := getNatD exps 0
    set eb := getNatD exps 1
    set ey := getNatD exps 2
    set rem := D - (ea + eb)
    set Ft : MvPolynomial (Fin 4) ℤ :=
      MvPolynomial.C c * (Ua4 ^ ea * (Ub4 ^ eb * (S4 ^ rem * (MvPolynomial.X 3) ^ ey)))
    have hFtH : ∀ m ∈ Ft.support, m 0 + m 1 + m 2 = D := by
      have hC : ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) ℤ).support, m 0 + m 1 + m 2 = 0 := by
        intro m hm
        by_cases hc : c = 0
        · subst hc; simp at hm
        · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp
      have h1 := homog4_mul hC (homog4_mul (homog4_pow hUaH ea)
        (homog4_mul (homog4_pow hUbH eb)
          (homog4_mul (homog4_pow hSH rem) (homog4_pow homog4_X3 ey))))
      intro m hm; have := h1 m hm; omega
    have hFtW : evalW1_4 Ft =
        toMvPoly 3 (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow S rem) (.pow (.var 2) ey))))) := by
      simp only [Ft, toMvPoly, map_mul, map_pow, evalW1_4_C, hUaW, hUbW, hSW]
      have hX3 : evalW1_4 (MvPolynomial.X 3) = MvPolynomial.X 2 := by
        simp [evalW1_4]
      rw [hX3]
      simp
    have hFtE : MvPolynomial.aeval ![u, v, w, y] Ft =
        (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by
      simp only [Ft, map_mul, map_pow, aeval_C_real, MvPolynomial.aeval_X,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hUaE, hUbE, hSE]
      rw [mul_pow, mul_pow]
      have hpow : (M : ℝ) ^ ea * (M : ℝ) ^ eb * (M : ℝ) ^ rem = (M : ℝ) ^ D := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (c : ℝ) * ((M : ℝ) ^ ea * a ^ ea * ((M : ℝ) ^ eb * b ^ eb * ((M : ℝ) ^ rem * y ^ ey)))
          = ((M : ℝ) ^ ea * (M : ℝ) ^ eb * (M : ℝ) ^ rem) * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by ring
        _ = (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by rw [hpow]
    cases ts with
    | nil =>
      refine ⟨Ft, hFtH, by simpa [homogSparsePrismUnb, nat_sub_eq', nat_add_eq'] using hFtW, ?_⟩
      rw [evalReal_sparse_cons, evalReal_sparse_nil, add_zero, Fin.prod_univ_three]
      simpa [ea, eb, ey] using hFtE
    | cons p2 ts' =>
      obtain ⟨Frest, hrestH, hrestW, hrestE⟩ := ih (fun q hq => hle q (List.mem_cons_of_mem _ hq))
      refine ⟨Ft + Frest, homog4_add hFtH hrestH, ?_, ?_⟩
      · change evalW1_4 (Ft + Frest) = toMvPoly 3 (.add
          (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow S rem) (.pow (.var 2) ey)))))
          (homogSparsePrismUnb Ua Ub S D (p2 :: ts')))
        rw [map_add, toMvPoly, hFtW, hrestW]
      · rw [map_add, hFtE, hrestE]
        rw [evalReal_sparse_cons 3 c exps (p2 :: ts'), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        change (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) +
            (M : ℝ) ^ D * evalReal 3 (.sparse (p2 :: ts')) ![a, b, y] =
          (M : ℝ) ^ D * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey) +
            evalReal 3 (.sparse (p2 :: ts')) ![a, b, y])
        ring

private theorem homogPrismUnbAux_spec
    {Ua Ub S : PolyExpr} {Ua4 Ub4 S4 : MvPolynomial (Fin 4) ℤ}
    (hUaH : ∀ m ∈ Ua4.support, m 0 + m 1 + m 2 = 1)
    (hUbH : ∀ m ∈ Ub4.support, m 0 + m 1 + m 2 = 1)
    (hSH  : ∀ m ∈ S4.support,  m 0 + m 1 + m 2 = 1)
    (hUaW : evalW1_4 Ua4 = toMvPoly 3 Ua)
    (hUbW : evalW1_4 Ub4 = toMvPoly 3 Ub)
    (hSW  : evalW1_4 S4  = toMvPoly 3 S)
    {M : ℕ} {a b y u v w : ℝ}
    (hUaE : MvPolynomial.aeval ![u, v, w, y] Ua4 = (M : ℝ) * a)
    (hUbE : MvPolynomial.aeval ![u, v, w, y] Ub4 = (M : ℝ) * b)
    (hSE  : MvPolynomial.aeval ![u, v, w, y] S4  = (M : ℝ)) :
    ∀ (e : PolyExpr), varsInRange 3 e = true →
      ∃ F : MvPolynomial (Fin 4) ℤ,
        (∀ m ∈ F.support, m 0 + m 1 + m 2 = (homogPrismUnbAux Ua Ub S e).1) ∧
        evalW1_4 F = toMvPoly 3 (homogPrismUnbAux Ua Ub S e).2 ∧
        MvPolynomial.aeval ![u, v, w, y] F = (M : ℝ) ^ (homogPrismUnbAux Ua Ub S e).1 * evalReal 3 e ![a, b, y] := by
  intro e
  induction e with
  | const c =>
    intro _
    refine ⟨MvPolynomial.C c, ?_, by simp [homogPrismUnbAux, toMvPoly], by simp [homogPrismUnbAux]⟩
    intro m hm
    by_cases hc : c = 0
    · subst hc; simp at hm
    · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp [homogPrismUnbAux]
  | var idx =>
    intro hvars
    simp only [varsInRange, Nat.blt_eq] at hvars
    match idx with
    | 0 => exact ⟨Ua4, hUaH, hUaW, by simp [homogPrismUnbAux, hUaE]⟩
    | 1 => exact ⟨Ub4, hUbH, hUbW, by simp [homogPrismUnbAux, hUbE]⟩
    | 2 => exact ⟨MvPolynomial.X 3, homog4_X3, by simp [homogPrismUnbAux, evalW1_4, toMvPoly],
            by simp [homogPrismUnbAux]⟩
    | idx + 3 => omega
  | neg e ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    exact ⟨-F, homog4_neg hH, by simp [homogPrismUnbAux, toMvPoly, hW], by simp [homogPrismUnbAux, hE]⟩
  | add e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    simp only [homogPrismUnbAux, alignHomog]
    set d1 := (homogPrismUnbAux Ua Ub S e1).1
    set d2 := (homogPrismUnbAux Ua Ub S e2).1
    by_cases hle : d1 ≤ d2
    · have hble : Nat.ble d1 d2 = true := Nat.ble_eq.mpr hle
      rw [hble, bsel_true]
      by_cases heq : d1 = d2
      · have hbeq : Nat.beq d1 d2 = true := Nat.beq_eq.mpr heq
        rw [hbeq, bsel_true]
        refine ⟨F1 + F2, homog4_add hH1 (by simpa [heq] using hH2),
          by simp [toMvPoly, hW1, hW2], ?_⟩
        rw [map_add, hE1, hE2, ← heq, evalReal_add]; ring
      · have hbeq : Nat.beq d1 d2 = false := by
          cases h : Nat.beq d1 d2 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heq
        rw [hbeq, bsel_false]
        refine ⟨F1 * S4 ^ (d2 - d1) + F2, ?_, ?_, ?_⟩
        · have h1 := homog4_mul hH1 (homog4_pow hSH (d2 - d1))
          exact homog4_add (fun m hm => by have := h1 m hm; omega) hH2
        · simp only [toMvPoly, nat_sub_eq', map_add, map_mul, map_pow, hW1, hW2, hSW]
        · rw [map_add, map_mul, map_pow, hE1, hE2, hSE, evalReal_add]
          have hp : (M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1) = (M : ℝ) ^ d2 := by
            rw [← pow_add]; congr 1; omega
          calc (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] * (M : ℝ) ^ (d2 - d1) + (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y]
              = ((M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1)) * evalReal 3 e1 ![a, b, y] + (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y] := by ring
            _ = (M : ℝ) ^ d2 * (evalReal 3 e1 ![a, b, y] + evalReal 3 e2 ![a, b, y]) := by rw [hp]; ring
    · have hble : Nat.ble d1 d2 = false := by
        cases h : Nat.ble d1 d2 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hle
      rw [hble, bsel_false]
      refine ⟨F1 + F2 * S4 ^ (d1 - d2), ?_, ?_, ?_⟩
      · have h2 := homog4_mul hH2 (homog4_pow hSH (d1 - d2))
        exact homog4_add hH1 (fun m hm => by have := h2 m hm; omega)
      · simp only [toMvPoly, nat_sub_eq', map_add, map_mul, map_pow, hW1, hW2, hSW]
      · rw [map_add, map_mul, map_pow, hE1, hE2, hSE, evalReal_add]
        have hp : (M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2) = (M : ℝ) ^ d1 := by
          rw [← pow_add]; congr 1; omega
        calc (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] + (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y] * (M : ℝ) ^ (d1 - d2)
            = (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] + ((M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2)) * evalReal 3 e2 ![a, b, y] := by ring
          _ = (M : ℝ) ^ d1 * (evalReal 3 e1 ![a, b, y] + evalReal 3 e2 ![a, b, y]) := by rw [hp]; ring
  | sub e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    simp only [homogPrismUnbAux, alignHomog]
    set d1 := (homogPrismUnbAux Ua Ub S e1).1
    set d2 := (homogPrismUnbAux Ua Ub S e2).1
    by_cases hle : d1 ≤ d2
    · have hble : Nat.ble d1 d2 = true := Nat.ble_eq.mpr hle
      rw [hble, bsel_true]
      by_cases heq : d1 = d2
      · have hbeq : Nat.beq d1 d2 = true := Nat.beq_eq.mpr heq
        rw [hbeq, bsel_true]
        refine ⟨F1 - F2, homog4_sub hH1 (by simpa [heq] using hH2),
          by simp [toMvPoly, hW1, hW2], ?_⟩
        rw [map_sub, hE1, hE2, ← heq, evalReal_sub]; ring
      · have hbeq : Nat.beq d1 d2 = false := by
          cases h : Nat.beq d1 d2 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heq
        rw [hbeq, bsel_false]
        refine ⟨F1 * S4 ^ (d2 - d1) - F2, ?_, ?_, ?_⟩
        · have h1 := homog4_mul hH1 (homog4_pow hSH (d2 - d1))
          exact homog4_sub (fun m hm => by have := h1 m hm; omega) hH2
        · simp only [toMvPoly, nat_sub_eq', map_sub, map_mul, map_pow, hW1, hW2, hSW]
        · rw [map_sub, map_mul, map_pow, hE1, hE2, hSE, evalReal_sub]
          have hp : (M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1) = (M : ℝ) ^ d2 := by
            rw [← pow_add]; congr 1; omega
          calc (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] * (M : ℝ) ^ (d2 - d1) - (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y]
              = ((M : ℝ) ^ d1 * (M : ℝ) ^ (d2 - d1)) * evalReal 3 e1 ![a, b, y] - (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y] := by ring
            _ = (M : ℝ) ^ d2 * (evalReal 3 e1 ![a, b, y] - evalReal 3 e2 ![a, b, y]) := by rw [hp]; ring
    · have hble : Nat.ble d1 d2 = false := by
        cases h : Nat.ble d1 d2 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) hle
      rw [hble, bsel_false]
      refine ⟨F1 - F2 * S4 ^ (d1 - d2), ?_, ?_, ?_⟩
      · have h2 := homog4_mul hH2 (homog4_pow hSH (d1 - d2))
        exact homog4_sub hH1 (fun m hm => by have := h2 m hm; omega)
      · simp only [toMvPoly, nat_sub_eq', map_sub, map_mul, map_pow, hW1, hW2, hSW]
      · rw [map_sub, map_mul, map_pow, hE1, hE2, hSE, evalReal_sub]
        have hp : (M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2) = (M : ℝ) ^ d1 := by
          rw [← pow_add]; congr 1; omega
        calc (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] - (M : ℝ) ^ d2 * evalReal 3 e2 ![a, b, y] * (M : ℝ) ^ (d1 - d2)
            = (M : ℝ) ^ d1 * evalReal 3 e1 ![a, b, y] - ((M : ℝ) ^ d2 * (M : ℝ) ^ (d1 - d2)) * evalReal 3 e2 ![a, b, y] := by ring
          _ = (M : ℝ) ^ d1 * (evalReal 3 e1 ![a, b, y] - evalReal 3 e2 ![a, b, y]) := by rw [hp]; ring
  | mul e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    refine ⟨F1 * F2, homog4_mul hH1 hH2, by simp [homogPrismUnbAux, toMvPoly, hW1, hW2], ?_⟩
    simp only [homogPrismUnbAux, nat_add_eq', map_mul, hE1, hE2, evalReal_mul, pow_add]
    ring
  | pow e n ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    refine ⟨F ^ n, homog4_pow hH n, by simp [homogPrismUnbAux, toMvPoly, hW], ?_⟩
    simp only [homogPrismUnbAux, nat_mul_eq', map_pow, hE, evalReal_pow, mul_pow, pow_mul]
  | sparse ts =>
    intro _
    exact homogSparsePrismUnb_spec hUaH hUbH hSH hUaW hUbW hSW hUaE hUbE hSE
      (sparseMaxDegAB ts 0) ts (fun p hp => sparseMaxDegAB_mem ts 0 p hp)

/-- **Unbounded Triangular Prism Positivity Soundness (`checkPrismNonneg_sound`):**
if `checkPrismNonneg B elev T e = true`, then `0 ≤ evalReal 3 e ![a, b, y]` for all `(a, b) ∈ T`
and all `y ≥ 0`. -/
theorem checkPrismNonneg_sound {B elev : Nat} {T : Tri2Q} {e : PolyExpr}
    (hok : checkPrismNonneg B elev T e = true) {a b y : ℝ}
    (hmem : MemTri2D T a b) (hy : 0 ≤ y) :
    0 ≤ evalReal 3 e ![a, b, y] := by
  simp only [checkPrismNonneg, band_eq_true] at hok
  obtain ⟨hT, hvars, hkron⟩ := hok
  obtain ⟨hMpos, hd0a, hd0b, hd1a, hd1b, hd2a, hd2b⟩ := triDenom_spec hT
  have hTv := hT
  rw [triValid_iff, ptValid_iff, ptValid_iff, ptValid_iff] at hTv
  obtain ⟨⟨hv0a, hv0b⟩, ⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩ := hTv
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  set M := triDenom T
  set Ua4 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.C (scaleCoord M T.v0.a) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord M T.v1.a) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord M T.v2.a) * MvPolynomial.X 2
  set Ub4 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.C (scaleCoord M T.v0.b) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord M T.v1.b) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord M T.v2.b) * MvPolynomial.X 2
  set S4 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 0 +
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 1 +
    MvPolynomial.C (Int.ofNat M) * MvPolynomial.X 2
  set S1_4 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2
  have hUaE : MvPolynomial.aeval ![u, v, w, y] Ua4 = (M : ℝ) * a := by
    simp only [Ua4, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0a hd0a, scaleCoord_toReal hv1a hd1a, scaleCoord_toReal hv2a hd2a, ha]
    ring
  have hUbE : MvPolynomial.aeval ![u, v, w, y] Ub4 = (M : ℝ) * b := by
    simp only [Ub4, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0b hd0b, scaleCoord_toReal hv1b hd1b, scaleCoord_toReal hv2b hd2b, hb]
    ring
  have hSE : MvPolynomial.aeval ![u, v, w, y] S4 = (M : ℝ) := by
    simp only [S4, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.ofNat_eq_natCast, Int.cast_natCast]
    calc (M : ℝ) * u + (M : ℝ) * v + (M : ℝ) * w = (M : ℝ) * (u + v + w) := by ring
      _ = (M : ℝ) := by rw [hsum, mul_one]
  obtain ⟨F0, hF0H, hF0W, hF0E⟩ := homogPrismUnbAux_spec
    (homog4_lin _ _ _) (homog4_lin _ _ _) (homog4_lin _ _ _)
    (evalW1_4_lin_eq _ _ _) (evalW1_4_lin_eq _ _ _) (evalW1_4_lin_eq _ _ _)
    hUaE hUbE hSE e hvars
  set d0 := (homogPrismUnbAux _ _ _ e).1
  have hF_full : ∃ F : MvPolynomial (Fin 4) ℤ,
      (∀ m ∈ F.support, m 0 + m 1 + m 2 = d0 + elev) ∧
      evalW1_4 F = toMvPoly 3 (homogPrismNonnegExpr T elev e) ∧
      MvPolynomial.aeval ![u, v, w, y] F = (M : ℝ) ^ d0 * evalReal 3 e ![a, b, y] := by
    cases elev with
    | zero => exact ⟨F0, by simpa using hF0H, hF0W, hF0E⟩
    | succ k =>
      refine ⟨F0 * S1_4 ^ (k + 1), ?_, ?_, ?_⟩
      · have h1 := homog4_mul hF0H (homog4_pow (homog4_lin 1 1 1) (k + 1))
        intro m hm; have := h1 m hm; omega
      · simp only [homogPrismNonnegExpr, toMvPoly, map_mul, map_pow, hF0W]
        congr 2
        exact evalW1_4_lin_eq 1 1 1
      · rw [map_mul, map_pow, hF0E]
        have hS1E : MvPolynomial.aeval ![u, v, w, y] S1_4 = 1 := by
          simp only [S1_4, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Int.cast_one, one_mul]
          exact hsum
        rw [hS1E, one_pow, mul_one]
  obtain ⟨F, hFH, hFW, hFE⟩ := hF_full
  have hcoeff_nn : ∀ m, 0 ≤ F.coeff m := by
    refine coeff_nonneg_of_proj_inj evalW1_4 projW1_4 evalW1_4_monomial ?_ ?_
    · intro s1 hs1 s2 hs2 heq
      have h1 := hFH s1 hs1; have h2 := hFH s2 hs2
      have h0 : s1 0 = s2 0 := by simpa [projW1_4] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h1' : s1 1 = s2 1 := by simpa [projW1_4] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h3 : s1 3 = s2 3 := by simpa [projW1_4] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      ext i; fin_cases i
      · exact h0
      · exact h1'
      · change s1 2 = s2 2; omega
      · exact h3
    · intro n; rw [hFW]; exact checkNonnegKron_sound hkron n
  have hval_nn : 0 ≤ MvPolynomial.aeval ![u, v, w, y] F :=
    aeval_nonneg_of_coeff_nonneg hcoeff_nn (fun i => by fin_cases i <;> assumption)
  rw [hFE] at hval_nn
  exact nonneg_of_mul_nonneg_right hval_nn (by positivity)

theorem checkPrismNonnegAuto_sound {elev : Nat} {T : Tri2Q} {e : PolyExpr}
    (hok : checkPrismNonnegAuto elev T e = true) {a b y : ℝ}
    (hmem : MemTri2D T a b) (hy : 0 ≤ y) :
    0 ≤ evalReal 3 e ![a, b, y] :=
  checkPrismNonneg_sound hok hmem hy

/-! ## Compact Triangular Prism `T × [yLo, yHi]` (`checkPrismBernstein_sound`) -/

private noncomputable def evalW1S1_5 : MvPolynomial (Fin 5) ℤ →ₐ[ℤ] MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 3) ℤ),
    (1 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 2]

private theorem evalW1S1_5_C (c : ℤ) : evalW1S1_5 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalW1S1_5]

private noncomputable def projW1S1_5 (s : Fin 5 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![s 0, s 1, s 4]

private theorem evalW1S1_5_monomial (s : Fin 5 →₀ ℕ) (c : ℤ) :
    evalW1S1_5 (MvPolynomial.monomial s c) = MvPolynomial.monomial (projW1S1_5 s) c := by
  rw [MvPolynomial.monomial_eq, map_mul, evalW1S1_5_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_five]
  simp only [evalW1S1_5, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [projW1S1_5]

private def BiHomog5 (dab dy : Nat) (F : MvPolynomial (Fin 5) ℤ) : Prop :=
  ∀ m ∈ F.support, m 0 + m 1 + m 2 = dab ∧ m 3 + m 4 = dy

private theorem biHomog5_add {da dy : Nat} {F1 F2 : MvPolynomial (Fin 5) ℤ}
    (h1 : BiHomog5 da dy F1) (h2 : BiHomog5 da dy F2) : BiHomog5 da dy (F1 + F2) := fun m hm =>
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h1 m) (h2 m)

private theorem biHomog5_neg {da dy : Nat} {F : MvPolynomial (Fin 5) ℤ}
    (h : BiHomog5 da dy F) : BiHomog5 da dy (-F) := fun m hm => by
  rw [MvPolynomial.support_neg] at hm; exact h m hm

private theorem biHomog5_sub {da dy : Nat} {F1 F2 : MvPolynomial (Fin 5) ℤ}
    (h1 : BiHomog5 da dy F1) (h2 : BiHomog5 da dy F2) : BiHomog5 da dy (F1 - F2) := by
  rw [sub_eq_add_neg]; exact biHomog5_add h1 (biHomog5_neg h2)

private theorem biHomog5_mul {da1 dy1 da2 dy2 : Nat} {F1 F2 : MvPolynomial (Fin 5) ℤ}
    (h1 : BiHomog5 da1 dy1 F1) (h2 : BiHomog5 da2 dy2 F2) :
    BiHomog5 (da1 + da2) (dy1 + dy2) (F1 * F2) := by
  intro m hm
  have hmem := MvPolynomial.support_mul F1 F2 hm
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  simp only [Finsupp.add_apply]
  have ⟨h1a, h1y⟩ := h1 a ha
  have ⟨h2a, h2y⟩ := h2 b hb
  omega

private theorem biHomog5_pow {da dy : Nat} {F : MvPolynomial (Fin 5) ℤ}
    (h : BiHomog5 da dy F) : ∀ n, BiHomog5 (da * n) (dy * n) (F ^ n)
  | 0 => fun m hm => by
    have h1 : (1 : MvPolynomial (Fin 5) ℤ) = MvPolynomial.C 1 := rfl
    rw [pow_zero, h1] at hm
    by_cases h0 : (1 : ℤ) = 0
    · omega
    · rw [MvPolynomial.support_C, if_neg h0, Finset.mem_singleton] at hm
      subst hm; simp
  | n + 1 => fun m hm => by
    rw [pow_succ] at hm
    have ⟨ha, hy⟩ := biHomog5_mul (biHomog5_pow h n) h m hm
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ⟨ha, hy⟩

private theorem biHomog5_linAB (c0 c1 c2 : ℤ) :
    BiHomog5 1 0 (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2) := by
  have hterm : ∀ (c : ℤ) (i : Fin 3),
      BiHomog5 1 0 (MvPolynomial.C c * MvPolynomial.X (⟨i.val, by omega⟩ : Fin 5)) := by
    intro c i m hm
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hmEq
    fin_cases i <;> simp
  exact biHomog5_add (biHomog5_add (hterm c0 0) (hterm c1 1)) (hterm c2 2)

private theorem biHomog5_linY (c0 c1 : ℤ) :
    BiHomog5 0 1 (MvPolynomial.C c0 * MvPolynomial.X 3 + MvPolynomial.C c1 * MvPolynomial.X 4) := by
  have h3 : BiHomog5 0 1 (MvPolynomial.C c0 * MvPolynomial.X 3) := by
    intro m hm
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hmEq
    simp
  have h4 : BiHomog5 0 1 (MvPolynomial.C c1 * MvPolynomial.X 4) := by
    intro m hm
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
    have hmEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hmEq
    simp
  exact biHomog5_add h3 h4

private theorem evalW1S1_5_linAB (c0 c1 c2 : ℤ) :
    evalW1S1_5 (MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
      MvPolynomial.C c2 * MvPolynomial.X 2) =
    toMvPoly 3 (PolyExpr.sparse [(c0, [1, 0, 0]), (c1, [0, 1, 0]), (c2, [0, 0, 0])]) := by
  simp only [map_add, map_mul, evalW1S1_5_C, toMvPoly, sparseToMvPoly, Fin.prod_univ_three, getNatD,
    pow_one, pow_zero, mul_one, one_mul, add_zero]
  simp only [evalW1S1_5, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  ring

private theorem evalW1S1_5_linY (c0 c1 : ℤ) :
    evalW1S1_5 (MvPolynomial.C c0 * MvPolynomial.X 3 + MvPolynomial.C c1 * MvPolynomial.X 4) =
    toMvPoly 3 (PolyExpr.sparse [(c0, [0, 0, 0]), (c1, [0, 0, 1])]) := by
  simp only [map_add, map_mul, evalW1S1_5_C, toMvPoly, sparseToMvPoly, Fin.prod_univ_three, getNatD,
    pow_one, pow_zero, mul_one, one_mul, add_zero]
  simp only [evalW1S1_5, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.head_cons, mul_one]

private theorem sparseMaxDegY_ge :
    ∀ (ts : List (Int × List Nat)) (acc : Nat), acc ≤ sparseMaxDegY ts acc
  | [], _ => le_rfl
  | (_, _) :: ts, acc => (le_max_left acc _).trans (sparseMaxDegY_ge ts _)

private theorem sparseMaxDegY_mem :
    ∀ (ts : List (Int × List Nat)) (acc : Nat) (p : Int × List Nat),
      p ∈ ts → getNatD p.2 2 ≤ sparseMaxDegY ts acc
  | [], _, _, hp => nomatch hp
  | (c, exps) :: ts, acc, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (le_max_right acc (getNatD exps 2)).trans (sparseMaxDegY_ge ts _)
    · exact sparseMaxDegY_mem ts _ p hp'

private theorem liftBiHomog5
    {Sab Sy : PolyExpr} {Sab5 Sy5 : MvPolynomial (Fin 5) ℤ}
    (hSabH : BiHomog5 1 0 Sab5) (hSyH : BiHomog5 0 1 Sy5)
    (hSabW : evalW1S1_5 Sab5 = toMvPoly 3 Sab) (hSyW : evalW1S1_5 Sy5 = toMvPoly 3 Sy)
    {Mab My : ℕ} {x5 : Fin 5 → ℝ}
    (hSabE : MvPolynomial.aeval x5 Sab5 = (Mab : ℝ))
    (hSyE : MvPolynomial.aeval x5 Sy5 = (My : ℝ))
    {da1 dy1 da dy : Nat} (hda : da1 ≤ da) (hdy : dy1 ≤ dy)
    {h1 : PolyExpr} {F1 : MvPolynomial (Fin 5) ℤ} {val : ℝ}
    (hH1 : BiHomog5 da1 dy1 F1) (hW1 : evalW1S1_5 F1 = toMvPoly 3 h1)
    (hE1 : MvPolynomial.aeval x5 F1 = (Mab : ℝ) ^ da1 * (My : ℝ) ^ dy1 * val) :
    let h1a := bsel (Nat.beq da1 da) h1 (.mul h1 (.pow Sab (Nat.sub da da1)))
    let h1b := bsel (Nat.beq dy1 dy) h1a (.mul h1a (.pow Sy (Nat.sub dy dy1)))
    ∃ F : MvPolynomial (Fin 5) ℤ,
      BiHomog5 da dy F ∧
      evalW1S1_5 F = toMvPoly 3 h1b ∧
      MvPolynomial.aeval x5 F = (Mab : ℝ) ^ da * (My : ℝ) ^ dy * val := by
  intro h1a h1b
  have hstep1 : ∃ Fa : MvPolynomial (Fin 5) ℤ,
      BiHomog5 da dy1 Fa ∧
      evalW1S1_5 Fa = toMvPoly 3 h1a ∧
      MvPolynomial.aeval x5 Fa = (Mab : ℝ) ^ da * (My : ℝ) ^ dy1 * val := by
    by_cases heqa : da1 = da
    · have hbeq : Nat.beq da1 da = true := Nat.beq_eq.mpr heqa
      refine ⟨F1, by simpa [heqa] using hH1, by simp [h1a, hbeq, bsel_true, hW1], by simpa [heqa] using hE1⟩
    · have hbeq : Nat.beq da1 da = false := by
        cases h : Nat.beq da1 da with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heqa
      refine ⟨F1 * Sab5 ^ (da - da1), ?_, ?_, ?_⟩
      · intro m hm; have ⟨ha, hy⟩ := biHomog5_mul hH1 (biHomog5_pow hSabH (da - da1)) m hm; omega
      · simp only [h1a, hbeq, bsel_false, toMvPoly, nat_sub_eq', map_mul, map_pow, hW1, hSabW]
      · rw [map_mul, map_pow, hE1, hSabE]
        have hp : (Mab : ℝ) ^ da1 * (Mab : ℝ) ^ (da - da1) = (Mab : ℝ) ^ da := by
          rw [← pow_add]; congr 1; omega
        calc (Mab : ℝ) ^ da1 * (My : ℝ) ^ dy1 * val * (Mab : ℝ) ^ (da - da1)
            = ((Mab : ℝ) ^ da1 * (Mab : ℝ) ^ (da - da1)) * (My : ℝ) ^ dy1 * val := by ring
          _ = (Mab : ℝ) ^ da * (My : ℝ) ^ dy1 * val := by rw [hp]
  obtain ⟨Fa, hFaH, hFaW, hFaE⟩ := hstep1
  by_cases heqy : dy1 = dy
  · have hbeq : Nat.beq dy1 dy = true := Nat.beq_eq.mpr heqy
    exact ⟨Fa, by simpa [heqy] using hFaH, by simp [h1b, hbeq, bsel_true, hFaW], by simpa [heqy] using hFaE⟩
  · have hbeq : Nat.beq dy1 dy = false := by
      cases h : Nat.beq dy1 dy with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) heqy
    refine ⟨Fa * Sy5 ^ (dy - dy1), ?_, ?_, ?_⟩
    · intro m hm; have ⟨ha, hy⟩ := biHomog5_mul hFaH (biHomog5_pow hSyH (dy - dy1)) m hm; omega
    · simp only [h1b, hbeq, bsel_false, toMvPoly, nat_sub_eq', map_mul, map_pow, hFaW, hSyW]
    · rw [map_mul, map_pow, hFaE, hSyE]
      have hp : (My : ℝ) ^ dy1 * (My : ℝ) ^ (dy - dy1) = (My : ℝ) ^ dy := by
        rw [← pow_add]; congr 1; omega
      calc (Mab : ℝ) ^ da * (My : ℝ) ^ dy1 * val * (My : ℝ) ^ (dy - dy1)
          = (Mab : ℝ) ^ da * ((My : ℝ) ^ dy1 * (My : ℝ) ^ (dy - dy1)) * val := by ring
        _ = (Mab : ℝ) ^ da * (My : ℝ) ^ dy * val := by rw [hp]

private theorem homogSparsePrism_spec
    {Ua Ub Sab Uy Sy : PolyExpr} {Ua5 Ub5 Sab5 Uy5 Sy5 : MvPolynomial (Fin 5) ℤ}
    (hUaH : BiHomog5 1 0 Ua5) (hUbH : BiHomog5 1 0 Ub5) (hSabH : BiHomog5 1 0 Sab5)
    (hUyH : BiHomog5 0 1 Uy5) (hSyH : BiHomog5 0 1 Sy5)
    (hUaW : evalW1S1_5 Ua5 = toMvPoly 3 Ua) (hUbW : evalW1S1_5 Ub5 = toMvPoly 3 Ub)
    (hSabW : evalW1S1_5 Sab5 = toMvPoly 3 Sab) (hUyW : evalW1S1_5 Uy5 = toMvPoly 3 Uy)
    (hSyW : evalW1S1_5 Sy5 = toMvPoly 3 Sy)
    {Mab My : ℕ} {a b y : ℝ} {x5 : Fin 5 → ℝ}
    (hUaE : MvPolynomial.aeval x5 Ua5 = (Mab : ℝ) * a)
    (hUbE : MvPolynomial.aeval x5 Ub5 = (Mab : ℝ) * b)
    (hSabE : MvPolynomial.aeval x5 Sab5 = (Mab : ℝ))
    (hUyE : MvPolynomial.aeval x5 Uy5 = (My : ℝ) * y)
    (hSyE : MvPolynomial.aeval x5 Sy5 = (My : ℝ))
    (Dab Dy : Nat) :
    ∀ (ts : List (Int × List Nat)),
      (∀ p ∈ ts, getNatD p.2 0 + getNatD p.2 1 ≤ Dab ∧ getNatD p.2 2 ≤ Dy) →
      ∃ F : MvPolynomial (Fin 5) ℤ,
        BiHomog5 Dab Dy F ∧
        evalW1S1_5 F = toMvPoly 3 (homogSparsePrism Ua Ub Sab Uy Sy Dab Dy ts) ∧
        MvPolynomial.aeval x5 F = (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * evalReal 3 (.sparse ts) ![a, b, y] := by
  intro ts
  induction ts with
  | nil =>
    intro _
    exact ⟨0, fun m hm => by simp at hm, by simp [homogSparsePrism, toMvPoly],
      by simp [evalReal_sparse_nil]⟩
  | cons p ts ih =>
    rcases p with ⟨c, exps⟩
    intro hle
    obtain ⟨hDab, hDy⟩ := hle (c, exps) (List.mem_cons_self ..)
    set ea := getNatD exps 0
    set eb := getNatD exps 1
    set ey := getNatD exps 2
    set remAB := Dab - (ea + eb)
    set remY := Dy - ey
    set Ft : MvPolynomial (Fin 5) ℤ :=
      MvPolynomial.C c * (Ua5 ^ ea * (Ub5 ^ eb * (Sab5 ^ remAB * (Uy5 ^ ey * Sy5 ^ remY))))
    have hFtH : BiHomog5 Dab Dy Ft := by
      have hC : BiHomog5 0 0 (MvPolynomial.C c : MvPolynomial (Fin 5) ℤ) := by
        intro m hm
        by_cases hc : c = 0
        · subst hc; simp at hm
        · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp
      have h1 := biHomog5_mul hC (biHomog5_mul (biHomog5_pow hUaH ea)
        (biHomog5_mul (biHomog5_pow hUbH eb) (biHomog5_mul (biHomog5_pow hSabH remAB)
          (biHomog5_mul (biHomog5_pow hUyH ey) (biHomog5_pow hSyH remY)))))
      intro m hm; have ⟨ha', hy'⟩ := h1 m hm; omega
    have hFtW : evalW1S1_5 Ft =
        toMvPoly 3 (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb)
          (.mul (.pow Sab remAB) (.mul (.pow Uy ey) (.pow Sy remY)))))) := by
      simp only [Ft, toMvPoly, map_mul, map_pow, evalW1S1_5_C, hUaW, hUbW, hSabW, hUyW, hSyW]
    have hFtE : MvPolynomial.aeval x5 Ft =
        (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by
      simp only [Ft, map_mul, map_pow, aeval_C_real, hUaE, hUbE, hSabE, hUyE, hSyE]
      rw [mul_pow, mul_pow, mul_pow]
      have hp1 : (Mab : ℝ) ^ ea * (Mab : ℝ) ^ eb * (Mab : ℝ) ^ remAB = (Mab : ℝ) ^ Dab := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp2 : (My : ℝ) ^ ey * (My : ℝ) ^ remY = (My : ℝ) ^ Dy := by
        rw [← pow_add]; congr 1; omega
      calc (c : ℝ) * ((Mab : ℝ) ^ ea * a ^ ea * ((Mab : ℝ) ^ eb * b ^ eb * ((Mab : ℝ) ^ remAB *
              ((My : ℝ) ^ ey * y ^ ey * (My : ℝ) ^ remY))))
          = ((Mab : ℝ) ^ ea * (Mab : ℝ) ^ eb * (Mab : ℝ) ^ remAB) *
              ((My : ℝ) ^ ey * (My : ℝ) ^ remY) * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by ring
        _ = (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) := by rw [hp1, hp2]
    cases ts with
    | nil =>
      refine ⟨Ft, hFtH, by simpa [homogSparsePrism, nat_sub_eq', nat_add_eq'] using hFtW, ?_⟩
      rw [evalReal_sparse_cons, evalReal_sparse_nil, add_zero, Fin.prod_univ_three]
      simpa [ea, eb, ey] using hFtE
    | cons p2 ts' =>
      obtain ⟨Frest, hrestH, hrestW, hrestE⟩ := ih (fun q hq => hle q (List.mem_cons_of_mem _ hq))
      refine ⟨Ft + Frest, biHomog5_add hFtH hrestH, ?_, ?_⟩
      · change evalW1S1_5 (Ft + Frest) = toMvPoly 3 (.add
          (.mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb)
            (.mul (.pow Sab remAB) (.mul (.pow Uy ey) (.pow Sy remY))))))
          (homogSparsePrism Ua Ub Sab Uy Sy Dab Dy (p2 :: ts')))
        rw [map_add, toMvPoly, hFtW, hrestW]
      · rw [map_add, hFtE, hrestE]
        rw [evalReal_sparse_cons 3 c exps (p2 :: ts'), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        change (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey)) +
            (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * evalReal 3 (.sparse (p2 :: ts')) ![a, b, y] =
          (Mab : ℝ) ^ Dab * (My : ℝ) ^ Dy * ((c : ℝ) * (a ^ ea * b ^ eb * y ^ ey) +
            evalReal 3 (.sparse (p2 :: ts')) ![a, b, y])
        ring

private theorem homogPrismAux_spec
    {Ua Ub Sab Uy Sy : PolyExpr} {Ua5 Ub5 Sab5 Uy5 Sy5 : MvPolynomial (Fin 5) ℤ}
    (hUaH : BiHomog5 1 0 Ua5) (hUbH : BiHomog5 1 0 Ub5) (hSabH : BiHomog5 1 0 Sab5)
    (hUyH : BiHomog5 0 1 Uy5) (hSyH : BiHomog5 0 1 Sy5)
    (hUaW : evalW1S1_5 Ua5 = toMvPoly 3 Ua) (hUbW : evalW1S1_5 Ub5 = toMvPoly 3 Ub)
    (hSabW : evalW1S1_5 Sab5 = toMvPoly 3 Sab) (hUyW : evalW1S1_5 Uy5 = toMvPoly 3 Uy)
    (hSyW : evalW1S1_5 Sy5 = toMvPoly 3 Sy)
    {Mab My : ℕ} {a b y : ℝ} {x5 : Fin 5 → ℝ}
    (hUaE : MvPolynomial.aeval x5 Ua5 = (Mab : ℝ) * a)
    (hUbE : MvPolynomial.aeval x5 Ub5 = (Mab : ℝ) * b)
    (hSabE : MvPolynomial.aeval x5 Sab5 = (Mab : ℝ))
    (hUyE : MvPolynomial.aeval x5 Uy5 = (My : ℝ) * y)
    (hSyE : MvPolynomial.aeval x5 Sy5 = (My : ℝ)) :
    ∀ (e : PolyExpr), varsInRange 3 e = true →
      let p := homogPrismAux Ua Ub Sab Uy Sy e
      ∃ F : MvPolynomial (Fin 5) ℤ,
        BiHomog5 p.1 p.2.1 F ∧
        evalW1S1_5 F = toMvPoly 3 p.2.2 ∧
        MvPolynomial.aeval x5 F = (Mab : ℝ) ^ p.1 * (My : ℝ) ^ p.2.1 * evalReal 3 e ![a, b, y] := by
  intro e
  induction e with
  | const c =>
    intro _
    refine ⟨MvPolynomial.C c, ?_, by simp [homogPrismAux, toMvPoly], by simp [homogPrismAux]⟩
    intro m hm
    by_cases hc : c = 0
    · subst hc; simp at hm
    · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm; subst hm; simp [homogPrismAux]
  | var idx =>
    intro hvars
    simp only [varsInRange, Nat.blt_eq] at hvars
    match idx with
    | 0 => exact ⟨Ua5, hUaH, hUaW, by simp [homogPrismAux, hUaE]⟩
    | 1 => exact ⟨Ub5, hUbH, hUbW, by simp [homogPrismAux, hUbE]⟩
    | 2 => exact ⟨Uy5, hUyH, hUyW, by simp [homogPrismAux, hUyE]⟩
    | idx + 3 => omega
  | neg e ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    refine ⟨-F, biHomog5_neg hH, by simp [homogPrismAux, toMvPoly, hW], ?_⟩
    simp [homogPrismAux, hE]
  | add e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    obtain ⟨G1, hG1H, hG1W, hG1E⟩ := liftBiHomog5 hSabH hSyH hSabW hSyW hSabE hSyE
      (le_max_left _ _) (le_max_left _ _) hH1 hW1 hE1
    obtain ⟨G2, hG2H, hG2W, hG2E⟩ := liftBiHomog5 hSabH hSyH hSabW hSyW hSabE hSyE
      (le_max_right _ _) (le_max_right _ _) hH2 hW2 hE2
    refine ⟨G1 + G2, biHomog5_add hG1H hG2H, ?_, ?_⟩
    · simp only [homogPrismAux, alignBiHomog, toMvPoly, map_add]
      rw [hG1W, hG2W]
    · simp only [homogPrismAux, alignBiHomog, map_add, hG1E, hG2E, evalReal_add]
      ring
  | sub e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    obtain ⟨G1, hG1H, hG1W, hG1E⟩ := liftBiHomog5 hSabH hSyH hSabW hSyW hSabE hSyE
      (le_max_left _ _) (le_max_left _ _) hH1 hW1 hE1
    obtain ⟨G2, hG2H, hG2W, hG2E⟩ := liftBiHomog5 hSabH hSyH hSabW hSyW hSabE hSyE
      (le_max_right _ _) (le_max_right _ _) hH2 hW2 hE2
    refine ⟨G1 - G2, biHomog5_sub hG1H hG2H, ?_, ?_⟩
    · simp only [homogPrismAux, alignBiHomog, toMvPoly, map_sub]
      rw [hG1W, hG2W]
    · simp only [homogPrismAux, alignBiHomog, map_sub, hG1E, hG2E, evalReal_sub]
      ring
  | mul e1 e2 ih1 ih2 =>
    intro hvars
    simp only [varsInRange, band_eq_true] at hvars
    obtain ⟨F1, hH1, hW1, hE1⟩ := ih1 hvars.1
    obtain ⟨F2, hH2, hW2, hE2⟩ := ih2 hvars.2
    refine ⟨F1 * F2, biHomog5_mul hH1 hH2, by simp [homogPrismAux, toMvPoly, hW1, hW2], ?_⟩
    simp only [homogPrismAux, nat_add_eq', map_mul, hE1, hE2, evalReal_mul, pow_add]
    ring
  | pow e n ih =>
    intro hvars
    obtain ⟨F, hH, hW, hE⟩ := ih hvars
    refine ⟨F ^ n, biHomog5_pow hH n, by simp [homogPrismAux, toMvPoly, hW], ?_⟩
    simp only [homogPrismAux, nat_mul_eq', map_pow, hE, evalReal_pow, mul_pow, pow_mul]
  | sparse ts =>
    intro _
    exact homogSparsePrism_spec hUaH hUbH hSabH hUyH hSyH hUaW hUbW hSabW hUyW hSyW
      hUaE hUbE hSabE hUyE hSyE (sparseMaxDegAB ts 0) (sparseMaxDegY ts 0) ts
      (fun p hp => ⟨sparseMaxDegAB_mem ts 0 p hp, sparseMaxDegY_mem ts 0 p hp⟩)

/-- **Compact Triangular Prism Bernstein Positivity Soundness (`checkPrismBernstein_sound`):**
if `checkPrismBernstein B elevAB elevY T yLo yHi e = true`, then `0 ≤ evalReal 3 e ![a, b, y]`
for EVERY `(a, b) ∈ T` and EVERY `y ∈ [yLo, yHi]` (including all boundary edges and `y = yHi`!). -/
theorem checkPrismBernstein_sound {B elevAB elevY : Nat} {T : Tri2Q} {yLo yHi : QInt} {e : PolyExpr}
    (hok : checkPrismBernstein B elevAB elevY T yLo yHi e = true) {a b y : ℝ}
    (hmem : MemTri2D T a b) (hy1 : yLo.toReal ≤ y) (hy2 : y ≤ yHi.toReal) :
    0 ≤ evalReal 3 e ![a, b, y] := by
  simp only [checkPrismBernstein, band_eq_true] at hok
  obtain ⟨hT, hyLe, hvars, hkron⟩ := hok
  obtain ⟨hyLoV, hyHiV, hyLoLe⟩ := qLe_sound hyLe
  obtain ⟨hMabPos, hd0a, hd0b, hd1a, hd1b, hd2a, hd2b⟩ := triDenom_spec hT
  have hyLoD : 0 < yLo.d := (QInt.valid_iff yLo).mp hyLoV
  have hyHiD : 0 < yHi.d := (QInt.valid_iff yHi).mp hyHiV
  set Mab := triDenom T
  set My := natLcm yLo.d yHi.d
  have hMyPos : 0 < My := natLcm_pos hyLoD hyHiD
  have hdyLo : yLo.d ∣ My := natLcm_dvd_left hyLoD
  have hdyHi : yHi.d ∣ My := natLcm_dvd_right hyLoD
  have hTv := hT
  rw [triValid_iff, ptValid_iff, ptValid_iff, ptValid_iff] at hTv
  obtain ⟨⟨hv0a, hv0b⟩, ⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩ := hTv
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  -- Represent `y = s * yLo + t * yHi` with `s, t ≥ 0, s + t = 1` (works even when `yLo = yHi`!).
  obtain ⟨s, t, hs, ht, hst, hyEq⟩ :
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ y = s * yLo.toReal + t * yHi.toReal := by
    by_cases heq : yLo.toReal = yHi.toReal
    · exact ⟨1, 0, by norm_num, by norm_num, by ring, by linarith⟩
    · have hpos : 0 < yHi.toReal - yLo.toReal := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
      refine ⟨(yHi.toReal - y) / (yHi.toReal - yLo.toReal), (y - yLo.toReal) / (yHi.toReal - yLo.toReal),
        div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le, ?_, ?_⟩
      · field_simp [hpos.ne']; ring
      · field_simp [hpos.ne']; ring
  set x5 : Fin 5 → ℝ := ![u, v, w, s, t]
  set Ua5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C (scaleCoord Mab T.v0.a) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord Mab T.v1.a) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord Mab T.v2.a) * MvPolynomial.X 2
  set Ub5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C (scaleCoord Mab T.v0.b) * MvPolynomial.X 0 +
    MvPolynomial.C (scaleCoord Mab T.v1.b) * MvPolynomial.X 1 +
    MvPolynomial.C (scaleCoord Mab T.v2.b) * MvPolynomial.X 2
  set Sab5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C (Int.ofNat Mab) * MvPolynomial.X 0 +
    MvPolynomial.C (Int.ofNat Mab) * MvPolynomial.X 1 +
    MvPolynomial.C (Int.ofNat Mab) * MvPolynomial.X 2
  set Uy5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C (scaleCoord My yLo) * MvPolynomial.X 3 +
    MvPolynomial.C (scaleCoord My yHi) * MvPolynomial.X 4
  set Sy5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C (Int.ofNat My) * MvPolynomial.X 3 +
    MvPolynomial.C (Int.ofNat My) * MvPolynomial.X 4
  set S1ab5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C 1 * MvPolynomial.X 2
  set S1y5 : MvPolynomial (Fin 5) ℤ :=
    MvPolynomial.C 1 * MvPolynomial.X 3 + MvPolynomial.C 1 * MvPolynomial.X 4
  have hUaE : MvPolynomial.aeval x5 Ua5 = (Mab : ℝ) * a := by
    simp only [x5, Ua5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0a hd0a, scaleCoord_toReal hv1a hd1a, scaleCoord_toReal hv2a hd2a, ha]; ring
  have hUbE : MvPolynomial.aeval x5 Ub5 = (Mab : ℝ) * b := by
    simp only [x5, Ub5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hv0b hd0b, scaleCoord_toReal hv1b hd1b, scaleCoord_toReal hv2b hd2b, hb]; ring
  have hSabE : MvPolynomial.aeval x5 Sab5 = (Mab : ℝ) := by
    simp only [x5, Sab5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.ofNat_eq_natCast, Int.cast_natCast]
    calc (Mab : ℝ) * u + (Mab : ℝ) * v + (Mab : ℝ) * w = (Mab : ℝ) * (u + v + w) := by ring
      _ = (Mab : ℝ) := by rw [hsum, mul_one]
  have hUyE : MvPolynomial.aeval x5 Uy5 = (My : ℝ) * y := by
    simp only [x5, Uy5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    rw [scaleCoord_toReal hyLoV hdyLo, scaleCoord_toReal hyHiV hdyHi, hyEq]; ring
  have hSyE : MvPolynomial.aeval x5 Sy5 = (My : ℝ) := by
    simp only [x5, Sy5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
      Int.ofNat_eq_natCast, Int.cast_natCast]
    calc (My : ℝ) * s + (My : ℝ) * t = (My : ℝ) * (s + t) := by ring
      _ = (My : ℝ) := by rw [hst, mul_one]
  obtain ⟨F0, hF0H, hF0W, hF0E⟩ := homogPrismAux_spec
    (biHomog5_linAB _ _ _) (biHomog5_linAB _ _ _) (biHomog5_linAB _ _ _)
    (biHomog5_linY _ _) (biHomog5_linY _ _)
    (evalW1S1_5_linAB _ _ _) (evalW1S1_5_linAB _ _ _) (evalW1S1_5_linAB _ _ _)
    (evalW1S1_5_linY _ _) (evalW1S1_5_linY _ _)
    hUaE hUbE hSabE hUyE hSyE e hvars
  set UaE := PolyExpr.sparse [(scaleCoord Mab T.v0.a, [1, 0, 0]), (scaleCoord Mab T.v1.a, [0, 1, 0]), (scaleCoord Mab T.v2.a, [0, 0, 0])]
  set UbE := PolyExpr.sparse [(scaleCoord Mab T.v0.b, [1, 0, 0]), (scaleCoord Mab T.v1.b, [0, 1, 0]), (scaleCoord Mab T.v2.b, [0, 0, 0])]
  set SabE := PolyExpr.sparse [(Int.ofNat Mab, [1, 0, 0]), (Int.ofNat Mab, [0, 1, 0]), (Int.ofNat Mab, [0, 0, 0])]
  set UyE := PolyExpr.sparse [(scaleCoord My yLo, [0, 0, 0]), (scaleCoord My yHi, [0, 0, 1])]
  set SyE := PolyExpr.sparse [(Int.ofNat My, [0, 0, 0]), (Int.ofNat My, [0, 0, 1])]
  set p0 := homogPrismAux UaE UbE SabE UyE SyE e
  have hS1abE : MvPolynomial.aeval x5 S1ab5 = 1 := by
    simp only [x5, S1ab5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Int.cast_one, one_mul]
    exact hsum
  have hS1yE : MvPolynomial.aeval x5 S1y5 = 1 := by
    simp only [x5, S1y5, map_add, map_mul, aeval_C_real, MvPolynomial.aeval_X,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
      Int.cast_one, one_mul]
    exact hst
  have hStepFull : ∃ F : MvPolynomial (Fin 5) ℤ,
      BiHomog5 (p0.1 + elevAB) (p0.2.1 + elevY) F ∧
      evalW1S1_5 F = toMvPoly 3 (homogPrismExpr T yLo yHi elevAB elevY e) ∧
      MvPolynomial.aeval x5 F = (Mab : ℝ) ^ p0.1 * (My : ℝ) ^ p0.2.1 * evalReal 3 e ![a, b, y] := by
    refine ⟨F0 * S1ab5 ^ elevAB * S1y5 ^ elevY, ?_, ?_, ?_⟩
    · have h1 := biHomog5_mul hF0H (biHomog5_pow (biHomog5_linAB 1 1 1) elevAB)
      have h2 := biHomog5_mul h1 (biHomog5_pow (biHomog5_linY 1 1) elevY)
      intro m hm; have ⟨ha', hy'⟩ := h2 m hm; omega
    · rw [map_mul, map_mul, map_pow, map_pow, hF0W, evalW1S1_5_linAB 1 1 1, evalW1S1_5_linY 1 1]
      unfold homogPrismExpr
      cases elevAB <;> cases elevY <;> simp [toMvPoly, p0, UaE, UbE, SabE, UyE, SyE, Mab, My]
    · rw [map_mul, map_mul, map_pow, map_pow, hF0E, hS1abE, hS1yE, one_pow, one_pow, mul_one, mul_one]
  obtain ⟨F, hFH, hFW, hFE⟩ := hStepFull
  have hcoeff_nn : ∀ m, 0 ≤ F.coeff m := by
    refine coeff_nonneg_of_proj_inj evalW1S1_5 projW1S1_5 evalW1S1_5_monomial ?_ ?_
    · intro s1 hs1 s2 hs2 heq
      have ⟨h1a, h1y⟩ := hFH s1 hs1
      have ⟨h2a, h2y⟩ := hFH s2 hs2
      have h0 : s1 0 = s2 0 := by simpa [projW1S1_5] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h1' : s1 1 = s2 1 := by simpa [projW1S1_5] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h4 : s1 4 = s2 4 := by simpa [projW1S1_5] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
      ext i; fin_cases i
      · exact h0
      · exact h1'
      · change s1 2 = s2 2; omega
      · change s1 3 = s2 3; omega
      · exact h4
    · intro n; rw [hFW]; exact checkNonnegKron_sound hkron n
  have hval_nn : 0 ≤ MvPolynomial.aeval x5 F :=
    aeval_nonneg_of_coeff_nonneg hcoeff_nn (fun i => by fin_cases i <;> assumption)
  rw [hFE] at hval_nn
  exact nonneg_of_mul_nonneg_right hval_nn (by positivity)

theorem checkPrismBernsteinAuto_sound {elevAB elevY : Nat} {T : Tri2Q} {yLo yHi : QInt} {e : PolyExpr}
    (hok : checkPrismBernsteinAuto elevAB elevY T yLo yHi e = true) {a b y : ℝ}
    (hmem : MemTri2D T a b) (hy1 : yLo.toReal ≤ y) (hy2 : y ≤ yHi.toReal) :
    0 ≤ evalReal 3 e ![a, b, y] :=
  checkPrismBernstein_sound hok hmem hy1 hy2

/-! ## Part (c2): Exact Triangle-by-Line Splitting & Subdivision Tree Soundness -/

private theorem memTri2D_rot1 {v0 v1 v2 : Pt2Q} {a b : ℝ} :
    MemTri2D ⟨v0, v1, v2⟩ a b → MemTri2D ⟨v1, v2, v0⟩ a b := by
  rintro ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩
  exact ⟨v, w, u, hv, hw, hu, by linarith, by linarith, by linarith⟩

private theorem memTri2D_rot2 {v0 v1 v2 : Pt2Q} {a b : ℝ} :
    MemTri2D ⟨v0, v1, v2⟩ a b → MemTri2D ⟨v2, v0, v1⟩ a b :=
  fun h => memTri2D_rot1 (memTri2D_rot1 h)

private theorem interpEdgePt_toReal {p q : Pt2Q} {t : QInt}
    (hp : ptValid p = true) (hq : ptValid q = true) (ht : t.valid = true) :
    (interpEdgePt p q t).a.toReal = (1 - t.toReal) * p.a.toReal + t.toReal * q.a.toReal ∧
    (interpEdgePt p q t).b.toReal = (1 - t.toReal) * p.b.toReal + t.toReal * q.b.toReal := by
  rw [ptValid_iff] at hp hq
  have homt : (qSubN QInt.one t).valid = true := qSubN_valid QInt.one_valid ht
  have homtR : (qSubN QInt.one t).toReal = 1 - t.toReal := by
    rw [qSubN_toReal QInt.one_valid ht, QInt.one_toReal]
  unfold interpEdgePt
  constructor
  · rw [qAddN_toReal (qMulN_valid homt hp.1) (qMulN_valid ht hq.1),
        qMulN_toReal homt hp.1, qMulN_toReal ht hq.1, homtR]
  · rw [qAddN_toReal (qMulN_valid homt hp.2) (qMulN_valid ht hq.2),
        qMulN_toReal homt hp.2, qMulN_toReal ht hq.2, homtR]

private theorem midPtQ_toReal {p q : Pt2Q} (hp : ptValid p = true) (hq : ptValid q = true) :
    (midPtQ p q).a.toReal = (p.a.toReal + q.a.toReal) / 2 ∧
    (midPtQ p q).b.toReal = (p.b.toReal + q.b.toReal) / 2 := by
  rw [ptValid_iff] at hp hq
  exact ⟨qMid_toReal hp.1 hq.1, qMid_toReal hp.2 hq.2⟩

private theorem oppSigns_sound {x y : QInt} (h : oppSigns x y = true) :
    x.valid = true ∧ y.valid = true ∧
    ((x.toReal < 0 ∧ 0 < y.toReal) ∨ (0 < x.toReal ∧ y.toReal < 0)) := by
  simp only [oppSigns, bor_eq_true, band_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨hx, _, hxl⟩ := qLt_sound h1
    have ⟨_, hy, hyl⟩ := qLt_sound h2
    rw [QInt.zero_toReal] at hxl hyl
    exact ⟨hx, hy, Or.inl ⟨hxl, hyl⟩⟩
  · have ⟨_, hx, hxl⟩ := qLt_sound h1
    have ⟨hy, _, hyl⟩ := qLt_sound h2
    rw [QInt.zero_toReal] at hxl hyl
    exact ⟨hx, hy, Or.inr ⟨hxl, hyl⟩⟩

private theorem interpLinePt_spec {p q : Pt2Q} {sp sq : QInt}
    (hp : ptValid p = true) (hq : ptValid q = true) (hopp : oppSigns sp sq = true) :
    let α := sp.toReal / (sp.toReal - sq.toReal)
    0 < α ∧ α < 1 ∧
    (interpLinePt p q sp sq).a.toReal = (1 - α) * p.a.toReal + α * q.a.toReal ∧
    (interpLinePt p q sp sq).b.toReal = (1 - α) * p.b.toReal + α * q.b.toReal := by
  obtain ⟨hsp, hsq, hsigns⟩ := oppSigns_sound hopp
  rw [ptValid_iff] at hp hq
  have hneR : sq.toReal - sp.toReal ≠ 0 := by rcases hsigns with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hdenV : (qSubN sq sp).valid = true := qSubN_valid hsq hsp
  have hdenR : (qSubN sq sp).toReal = sq.toReal - sp.toReal := qSubN_toReal hsq hsp
  have hdenNe : (qSubN sq sp).n ≠ 0 := by
    intro h0
    have : (qSubN sq sp).toReal = 0 := by unfold QInt.toReal; rw [h0]; simp
    exact hneR (hdenR ▸ this)
  have hα0 : 0 < sp.toReal / (sp.toReal - sq.toReal) := by
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos_of_neg_of_neg h1 (by linarith)
    · exact div_pos h1 (by linarith)
  have hα1 : sp.toReal / (sp.toReal - sq.toReal) < 1 := by
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  refine ⟨hα0, hα1, ?_, ?_⟩
  · unfold interpLinePt
    rw [qDivN_toReal (qSubN_valid (qMulN_valid hsq hp.1) (qMulN_valid hsp hq.1)) hdenV hdenNe,
        qSubN_toReal (qMulN_valid hsq hp.1) (qMulN_valid hsp hq.1),
        qMulN_toReal hsq hp.1, qMulN_toReal hsp hq.1, hdenR]
    have hne' : sp.toReal - sq.toReal ≠ 0 := fun h => hneR (by linarith)
    field_simp [hneR, hne']; ring
  · unfold interpLinePt
    rw [qDivN_toReal (qSubN_valid (qMulN_valid hsq hp.2) (qMulN_valid hsp hq.2)) hdenV hdenNe,
        qSubN_toReal (qMulN_valid hsq hp.2) (qMulN_valid hsp hq.2),
        qMulN_toReal hsq hp.2, qMulN_toReal hsp hq.2, hdenR]
    have hne' : sp.toReal - sq.toReal ≠ 0 := fun h => hneR (by linarith)
    field_simp [hneR, hne']; ring

/-- **Exact 2-triangle edge-split covering lemma (`tri_splitEdge_cover`):**
for any `t ∈ [0, 1]` and `m = (1 - t) v0 + t v1`, `Δ(v0, v1, v2) ⊆ Δ(v0, m, v2) ∪ Δ(m, v1, v2)`. -/
theorem tri_splitEdge_cover {v0 v1 v2 m : Pt2Q} {t a b : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hma : m.a.toReal = (1 - t) * v0.a.toReal + t * v1.a.toReal)
    (hmb : m.b.toReal = (1 - t) * v0.b.toReal + t * v1.b.toReal)
    (hmem : MemTri2D ⟨v0, v1, v2⟩ a b) :
    MemTri2D ⟨v0, m, v2⟩ a b ∨ MemTri2D ⟨m, v1, v2⟩ a b := by
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  dsimp only at ha hb
  by_cases htzero : t = 0
  · right
    refine ⟨u, v, w, hu, hv, hw, hsum, ?_, ?_⟩
    · dsimp only; rw [hma, htzero]; linarith
    · dsimp only; rw [hmb, htzero]; linarith
  · by_cases htone : t = 1
    · left
      refine ⟨u, v, w, hu, hv, hw, hsum, ?_, ?_⟩
      · dsimp only; rw [hma, htone]; linarith
      · dsimp only; rw [hmb, htone]; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      have homtpos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 htone]
      rcases le_total ((1 - t) * v) (t * u) with hle | hge
      · left
        refine ⟨u - (1 - t) * v / t, v / t, w, ?_, div_nonneg hv htpos.le, hw, ?_, ?_, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ htpos]; linarith
        · field_simp [htpos.ne']
          calc _ = t * (u + v + w) := by ring
            _ = t := by rw [hsum, mul_one]
        · dsimp only; rw [hma, ha]; field_simp [htpos.ne']; ring
        · dsimp only; rw [hmb, hb]; field_simp [htpos.ne']; ring
      · right
        refine ⟨u / (1 - t), v - t * u / (1 - t), w, div_nonneg hu homtpos.le, ?_, hw, ?_, ?_, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ homtpos]; linarith
        · field_simp [homtpos.ne']
          calc _ = (1 - t) * (u + v + w) := by ring
            _ = 1 - t := by rw [hsum, mul_one]
        · dsimp only; rw [hma, ha]; field_simp [homtpos.ne']; ring
        · dsimp only; rw [hmb, hb]; field_simp [homtpos.ne']; ring

/-- **Exact 4-triangle midpoint subdivision covering lemma (`tri_splitMid4_cover`).** -/
theorem tri_splitMid4_cover {v0 v1 v2 m01 m12 m20 : Pt2Q} {a b : ℝ}
    (hm01a : m01.a.toReal = (v0.a.toReal + v1.a.toReal) / 2)
    (hm01b : m01.b.toReal = (v0.b.toReal + v1.b.toReal) / 2)
    (hm12a : m12.a.toReal = (v1.a.toReal + v2.a.toReal) / 2)
    (hm12b : m12.b.toReal = (v1.b.toReal + v2.b.toReal) / 2)
    (hm20a : m20.a.toReal = (v2.a.toReal + v0.a.toReal) / 2)
    (hm20b : m20.b.toReal = (v2.b.toReal + v0.b.toReal) / 2)
    (hmem : MemTri2D ⟨v0, v1, v2⟩ a b) :
    MemTri2D ⟨v0, m01, m20⟩ a b ∨ MemTri2D ⟨v1, m12, m01⟩ a b ∨
    MemTri2D ⟨v2, m20, m12⟩ a b ∨ MemTri2D ⟨m01, m12, m20⟩ a b := by
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  dsimp only at ha hb
  have huEq : 2 * u - 1 + v + w = u := by linarith
  have hvEq : 2 * v - 1 + w + u = v := by linarith
  have hwEq : 2 * w - 1 + u + v = w := by linarith
  by_cases hu' : 1 / 2 ≤ u
  · left
    refine ⟨2 * u - 1, 2 * v, 2 * w, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · dsimp only; rw [hm01a, hm20a, ha]
      calc u * v0.a.toReal + v * v1.a.toReal + w * v2.a.toReal
          = (2 * u - 1 + v + w) * v0.a.toReal + v * v1.a.toReal + w * v2.a.toReal := by rw [huEq]
        _ = (2 * u - 1) * v0.a.toReal + 2 * v * ((v0.a.toReal + v1.a.toReal) / 2) +
              2 * w * ((v2.a.toReal + v0.a.toReal) / 2) := by ring
    · dsimp only; rw [hm01b, hm20b, hb]
      calc u * v0.b.toReal + v * v1.b.toReal + w * v2.b.toReal
          = (2 * u - 1 + v + w) * v0.b.toReal + v * v1.b.toReal + w * v2.b.toReal := by rw [huEq]
        _ = (2 * u - 1) * v0.b.toReal + 2 * v * ((v0.b.toReal + v1.b.toReal) / 2) +
              2 * w * ((v2.b.toReal + v0.b.toReal) / 2) := by ring
  · by_cases hv' : 1 / 2 ≤ v
    · right; left
      refine ⟨2 * v - 1, 2 * w, 2 * u, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
      · dsimp only; rw [hm12a, hm01a, ha]
        calc u * v0.a.toReal + v * v1.a.toReal + w * v2.a.toReal
            = u * v0.a.toReal + (2 * v - 1 + w + u) * v1.a.toReal + w * v2.a.toReal := by rw [hvEq]
          _ = (2 * v - 1) * v1.a.toReal + 2 * w * ((v1.a.toReal + v2.a.toReal) / 2) +
                2 * u * ((v0.a.toReal + v1.a.toReal) / 2) := by ring
      · dsimp only; rw [hm12b, hm01b, hb]
        calc u * v0.b.toReal + v * v1.b.toReal + w * v2.b.toReal
            = u * v0.b.toReal + (2 * v - 1 + w + u) * v1.b.toReal + w * v2.b.toReal := by rw [hvEq]
          _ = (2 * v - 1) * v1.b.toReal + 2 * w * ((v1.b.toReal + v2.b.toReal) / 2) +
                2 * u * ((v0.b.toReal + v1.b.toReal) / 2) := by ring
    · by_cases hw' : 1 / 2 ≤ w
      · right; right; left
        refine ⟨2 * w - 1, 2 * u, 2 * v, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
        · dsimp only; rw [hm20a, hm12a, ha]
          calc u * v0.a.toReal + v * v1.a.toReal + w * v2.a.toReal
              = u * v0.a.toReal + v * v1.a.toReal + (2 * w - 1 + u + v) * v2.a.toReal := by rw [hwEq]
            _ = (2 * w - 1) * v2.a.toReal + 2 * u * ((v2.a.toReal + v0.a.toReal) / 2) +
                  2 * v * ((v1.a.toReal + v2.a.toReal) / 2) := by ring
        · dsimp only; rw [hm20b, hm12b, hb]
          calc u * v0.b.toReal + v * v1.b.toReal + w * v2.b.toReal
              = u * v0.b.toReal + v * v1.b.toReal + (2 * w - 1 + u + v) * v2.b.toReal := by rw [hwEq]
            _ = (2 * w - 1) * v2.b.toReal + 2 * u * ((v2.b.toReal + v0.b.toReal) / 2) +
                  2 * v * ((v1.b.toReal + v2.b.toReal) / 2) := by ring
      · right; right; right
        push Not at hu' hv' hw'
        have hm0 : 1 - v - w = u := by linarith
        have hm1 : 1 - w - u = v := by linarith
        have hm2 : 1 - u - v = w := by linarith
        refine ⟨1 - 2 * w, 1 - 2 * u, 1 - 2 * v, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
        · dsimp only; rw [hm01a, hm12a, hm20a, ha]
          calc u * v0.a.toReal + v * v1.a.toReal + w * v2.a.toReal
              = (1 - v - w) * v0.a.toReal + (1 - w - u) * v1.a.toReal + (1 - u - v) * v2.a.toReal := by
                rw [hm0, hm1, hm2]
            _ = (1 - 2 * w) * ((v0.a.toReal + v1.a.toReal) / 2) +
                (1 - 2 * u) * ((v1.a.toReal + v2.a.toReal) / 2) +
                (1 - 2 * v) * ((v2.a.toReal + v0.a.toReal) / 2) := by ring
        · dsimp only; rw [hm01b, hm12b, hm20b, hb]
          calc u * v0.b.toReal + v * v1.b.toReal + w * v2.b.toReal
              = (1 - v - w) * v0.b.toReal + (1 - w - u) * v1.b.toReal + (1 - u - v) * v2.b.toReal := by
                rw [hm0, hm1, hm2]
            _ = (1 - 2 * w) * ((v0.b.toReal + v1.b.toReal) / 2) +
                (1 - 2 * u) * ((v1.b.toReal + v2.b.toReal) / 2) +
                (1 - 2 * v) * ((v2.b.toReal + v0.b.toReal) / 2) := by ring

/-- **Exact 3-triangle line-cut covering lemma (`tri_splitLine3_cover`):**
when a line cuts edges `(v0, v1)` at `m1 = (1 - α) v0 + α v1` (`0 < α < 1`) and `(v0, v2)` at
`m2 = (1 - β) v0 + β v2` (`0 < β < 1`), `Δ(v0, v1, v2)` is covered by the 1 triangle `Δ(v0, m1, m2)`
on the `v0`-side and the 2 triangles `Δ(m1, v1, v2)`, `Δ(m1, v2, m2)` triangulating the opposite quad. -/
theorem tri_splitLine3_cover {v0 v1 v2 m1 m2 : Pt2Q} {α β a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm1a : m1.a.toReal = (1 - α) * v0.a.toReal + α * v1.a.toReal)
    (hm1b : m1.b.toReal = (1 - α) * v0.b.toReal + α * v1.b.toReal)
    (hm2a : m2.a.toReal = (1 - β) * v0.a.toReal + β * v2.a.toReal)
    (hm2b : m2.b.toReal = (1 - β) * v0.b.toReal + β * v2.b.toReal)
    (hmem : MemTri2D ⟨v0, v1, v2⟩ a b) :
    MemTri2D ⟨v0, m1, m2⟩ a b ∨ MemTri2D ⟨m1, v1, v2⟩ a b ∨ MemTri2D ⟨m1, v2, m2⟩ a b := by
  obtain ⟨u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hmem
  dsimp only at ha hb
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  rcases le_total (v / α + w / β) 1 with hside | hquad
  · left
    refine ⟨1 - v / α - w / β, v / α, w / β, by linarith, div_nonneg hv hα0.le,
      div_nonneg hw hβ0.le, by ring, ?_, ?_⟩
    · dsimp only; rw [hm1a, hm2a, ha]
      have huEq : u = 1 - v - w := by linarith
      rw [huEq]; field_simp [hα0.ne', hβ0.ne']; ring
    · dsimp only; rw [hm1b, hm2b, hb]
      have huEq : u = 1 - v - w := by linarith
      rw [huEq]; field_simp [hα0.ne', hβ0.ne']; ring
  · rcases le_total (u * α) (v * (1 - α)) with hq1 | hq2
    · right; left
      refine ⟨u / (1 - α), v - α * u / (1 - α), w, div_nonneg hu h1α.le, ?_, hw, ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ h1α]; linarith
      · field_simp [h1α.ne']
        calc _ = (1 - α) * (u + v + w) := by ring
          _ = 1 - α := by rw [hsum, mul_one]
      · dsimp only; rw [hm1a, ha]; field_simp [h1α.ne']; ring
      · dsimp only; rw [hm1b, hb]; field_simp [h1α.ne']; ring
    · right; right
      set μ1 := v / α
      set μ3 := (u - (1 - α) * v / α) / (1 - β)
      set μ2 := 1 - μ1 - μ3
      have hμ1 : 0 ≤ μ1 := div_nonneg hv hα0.le
      have hμ3 : 0 ≤ μ3 := by
        refine div_nonneg ?_ h1β.le
        rw [sub_nonneg, div_le_iff₀ hα0]
        linarith
      have hμ2 : 0 ≤ μ2 := by
        have hident : μ2 = β * (v / α + w / β - 1) / (1 - β) := by
          dsimp [μ2, μ1, μ3]
          have huEq : u = 1 - v - w := by linarith
          rw [huEq]; field_simp [hα0.ne', hβ0.ne', h1β.ne']; ring
        rw [hident]
        exact div_nonneg (mul_nonneg hβ0.le (by linarith)) h1β.le
      refine ⟨μ1, μ2, μ3, hμ1, hμ2, hμ3, by ring, ?_, ?_⟩
      · dsimp only; rw [hm1a, hm2a, ha]
        dsimp [μ2, μ1, μ3]
        have huEq : u = 1 - v - w := by linarith
        rw [huEq]; field_simp [hα0.ne', h1β.ne']; ring
      · dsimp only; rw [hm1b, hm2b, hb]
        dsimp [μ2, μ1, μ3]
        have huEq : u = 1 - v - w := by linarith
        rw [huEq]; field_simp [hα0.ne', h1β.ne']; ring

/-- **Universal Triangle Subdivision & Line-Splitting Tree Soundness (`triangleSplitTree_sound`):**
if `checkTriTree leafOK T tree = true` and every leaf triangle passing `leafOK` implies `Goal`,
then `Goal` holds on ALL of `T = conv(v0, v1, v2)`. -/
theorem triangleSplitTree_sound {α : Type} {leafOK : Tri2Q → α → Bool} {Goal : ℝ → ℝ → Prop}
    (hleaf : ∀ T p, triValid T = true → leafOK T p = true → ∀ a b, MemTri2D T a b → Goal a b) :
    ∀ (tree : TriTree α) (T : Tri2Q),
      checkTriTree leafOK T tree = true → ∀ a b, MemTri2D T a b → Goal a b := by
  intro tree
  induction tree with
  | leaf payload =>
    intro T hok a b hmem
    simp only [checkTriTree, band_eq_true] at hok
    exact hleaf T payload hok.1 hok.2 a b hmem
  | splitEdge edge t tLo tHi ihLo ihHi =>
    intro T hok a b hmem
    simp only [checkTriTree, band_eq_true] at hok
    obtain ⟨hT, ⟨ht0, ht1⟩, hch⟩ := hok
    have ⟨_, htV, ht0R⟩ := qLe_sound ht0
    have ⟨_, _, ht1R⟩ := qLe_sound ht1
    rw [QInt.zero_toReal] at ht0R
    rw [QInt.one_toReal] at ht1R
    rw [triValid_iff] at hT
    cases edge with
    | e01 =>
      simp only [band_eq_true] at hch
      obtain ⟨hma, hmb⟩ := interpEdgePt_toReal hT.1 hT.2.1 htV
      rcases tri_splitEdge_cover ht0R ht1R hma hmb hmem with h1 | h2
      · exact ihLo _ hch.1 a b h1
      · exact ihHi _ hch.2 a b h2
    | e12 =>
      simp only [band_eq_true] at hch
      obtain ⟨hma, hmb⟩ := interpEdgePt_toReal hT.2.1 hT.2.2 htV
      rcases tri_splitEdge_cover ht0R ht1R hma hmb (memTri2D_rot1 hmem) with h1 | h2
      · exact ihLo _ hch.1 a b (memTri2D_rot2 h1)
      · exact ihHi _ hch.2 a b (memTri2D_rot2 h2)
    | e20 =>
      simp only [band_eq_true] at hch
      obtain ⟨hma, hmb⟩ := interpEdgePt_toReal hT.2.2 hT.1 htV
      rcases tri_splitEdge_cover ht0R ht1R hma hmb (memTri2D_rot2 hmem) with h1 | h2
      · exact ihLo _ hch.1 a b (memTri2D_rot2 h1)
      · exact ihHi _ hch.2 a b (memTri2D_rot2 h2)
  | splitMid4 t0 t1 t2 tMid ih0 ih1 ih2 ihMid =>
    intro T hok a b hmem
    simp only [checkTriTree, band_eq_true] at hok
    obtain ⟨hT, h0, h1, h2, hM⟩ := hok
    rw [triValid_iff] at hT
    obtain ⟨h01a, h01b⟩ := midPtQ_toReal hT.1 hT.2.1
    obtain ⟨h12a, h12b⟩ := midPtQ_toReal hT.2.1 hT.2.2
    obtain ⟨h20a, h20b⟩ := midPtQ_toReal hT.2.2 hT.1
    rcases tri_splitMid4_cover h01a h01b h12a h12b h20a h20b hmem with c0 | c1 | c2 | cM
    · exact ih0 _ h0 a b c0
    · exact ih1 _ h1 a b c1
    · exact ih2 _ h2 a b c2
    · exact ihMid _ hM a b cM
  | splitLine2 L t1 t2 ih1 ih2 =>
    intro T hok a b hmem
    simp only [checkTriTree, band_eq_true] at hok
    obtain ⟨hT, _, hcases⟩ := hok
    rw [triValid_iff] at hT
    set s0 := lineEvalQ L T.v0
    set s1 := lineEvalQ L T.v1
    set s2 := lineEvalQ L T.v2
    cases hc0 : band (qEq s0 QInt.zero) (oppSigns s1 s2)
    · rw [hc0, bsel_false] at hcases
      cases hc1 : band (qEq s1 QInt.zero) (oppSigns s2 s0)
      · rw [hc1, bsel_false] at hcases
        cases hc2 : band (qEq s2 QInt.zero) (oppSigns s0 s1)
        · rw [hc2, bsel_false] at hcases; exact absurd hcases Bool.false_ne_true
        · rw [hc2, bsel_true, band_eq_true] at hcases
          rw [band_eq_true] at hc2
          obtain ⟨hα0, hα1, hma, hmb⟩ := interpLinePt_spec hT.1 hT.2.1 hc2.2
          rcases tri_splitEdge_cover hα0.le hα1.le hma hmb hmem with h1 | h2
          · exact ih1 _ hcases.1 a b (memTri2D_rot2 h1)
          · exact ih2 _ hcases.2 a b (memTri2D_rot2 h2)
      · rw [hc1, bsel_true, band_eq_true] at hcases
        rw [band_eq_true] at hc1
        obtain ⟨hα0, hα1, hma, hmb⟩ := interpLinePt_spec hT.2.2 hT.1 hc1.2
        rcases tri_splitEdge_cover hα0.le hα1.le hma hmb (memTri2D_rot2 hmem) with h1 | h2
        · exact ih1 _ hcases.1 a b (memTri2D_rot2 h1)
        · exact ih2 _ hcases.2 a b (memTri2D_rot2 h2)
    · rw [hc0, bsel_true, band_eq_true] at hcases
      rw [band_eq_true] at hc0
      obtain ⟨hα0, hα1, hma, hmb⟩ := interpLinePt_spec hT.2.1 hT.2.2 hc0.2
      rcases tri_splitEdge_cover hα0.le hα1.le hma hmb (memTri2D_rot1 hmem) with h1 | h2
      · exact ih1 _ hcases.1 a b (memTri2D_rot2 h1)
      · exact ih2 _ hcases.2 a b (memTri2D_rot2 h2)
  | splitLine3 L tAlone tQuad1 tQuad2 ihA ihQ1 ihQ2 =>
    intro T hok a b hmem
    simp only [checkTriTree, band_eq_true] at hok
    obtain ⟨hT, _, hcases⟩ := hok
    rw [triValid_iff] at hT
    set s0 := lineEvalQ L T.v0
    set s1 := lineEvalQ L T.v1
    set s2 := lineEvalQ L T.v2
    cases hc0 : band (oppSigns s0 s1) (oppSigns s0 s2)
    · rw [hc0, bsel_false] at hcases
      cases hc1 : band (oppSigns s1 s2) (oppSigns s1 s0)
      · rw [hc1, bsel_false] at hcases
        cases hc2 : band (oppSigns s2 s0) (oppSigns s2 s1)
        · rw [hc2, bsel_false] at hcases; exact absurd hcases Bool.false_ne_true
        · rw [hc2, bsel_true, band_eq_true, band_eq_true] at hcases
          rw [band_eq_true] at hc2
          obtain ⟨hα0, hα1, hm1a, hm1b⟩ := interpLinePt_spec hT.2.2 hT.1 hc2.1
          obtain ⟨hβ0, hβ1, hm2a, hm2b⟩ := interpLinePt_spec hT.2.2 hT.2.1 hc2.2
          rcases tri_splitLine3_cover hα0 hα1 hβ0 hβ1 hm1a hm1b hm2a hm2b (memTri2D_rot2 hmem) with cA | c1 | c2
          · exact ihA _ hcases.1 a b cA
          · exact ihQ1 _ hcases.2.1 a b c1
          · exact ihQ2 _ hcases.2.2 a b c2
      · rw [hc1, bsel_true, band_eq_true, band_eq_true] at hcases
        rw [band_eq_true] at hc1
        obtain ⟨hα0, hα1, hm1a, hm1b⟩ := interpLinePt_spec hT.2.1 hT.2.2 hc1.1
        obtain ⟨hβ0, hβ1, hm2a, hm2b⟩ := interpLinePt_spec hT.2.1 hT.1 hc1.2
        rcases tri_splitLine3_cover hα0 hα1 hβ0 hβ1 hm1a hm1b hm2a hm2b (memTri2D_rot1 hmem) with cA | c1 | c2
        · exact ihA _ hcases.1 a b cA
        · exact ihQ1 _ hcases.2.1 a b c1
        · exact ihQ2 _ hcases.2.2 a b c2
    · rw [hc0, bsel_true, band_eq_true, band_eq_true] at hcases
      rw [band_eq_true] at hc0
      obtain ⟨hα0, hα1, hm1a, hm1b⟩ := interpLinePt_spec hT.1 hT.2.1 hc0.1
      obtain ⟨hβ0, hβ1, hm2a, hm2b⟩ := interpLinePt_spec hT.1 hT.2.2 hc0.2
      rcases tri_splitLine3_cover hα0 hα1 hβ0 hβ1 hm1a hm1b hm2a hm2b hmem with cA | c1 | c2
      · exact ihA _ hcases.1 a b cA
      · exact ihQ1 _ hcases.2.1 a b c1
      · exact ihQ2 _ hcases.2.2 a b c2

/-- **Fundamental-Domain Polygon Cover Soundness (`polygonCover_sound`):**
any certified triangle-by-line subdivision tree rooted at `fundTri` proves `Goal a b` across ALL
of `{(a, b) : |a| + b ≤ 1, b ≥ 0}`. -/
theorem polygonCover_sound {α : Type} {leafOK : Tri2Q → α → Bool} {Goal : ℝ → ℝ → Prop}
    (hleaf : ∀ T p, triValid T = true → leafOK T p = true → ∀ a b, MemTri2D T a b → Goal a b)
    {tree : TriTree α} (hok : checkTriTree leafOK fundTri tree = true) :
    ∀ a b : ℝ, |a| + b ≤ 1 → 0 ≤ b → Goal a b := fun a b hab hb =>
  triangleSplitTree_sound hleaf tree fundTri hok a b ((memTri2D_fundTri_iff a b).mpr ⟨hab, hb⟩)

/-! ## Part (d): Putinar / Preordering SOS Positivity Soundness -/

private theorem getExprD_mem {gs : List PolyExpr} :
    ∀ {j : Nat}, j < gs.length → getExprD gs j ∈ gs := by
  induction gs with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons g gs ih =>
    intro j hj
    cases j with
    | zero => exact List.mem_cons_self ..
    | succ j' => exact List.mem_cons_of_mem g (ih (Nat.lt_of_succ_lt_succ hj))

private theorem prodConstraints_nonneg {k : Nat} {gs : List PolyExpr} {x : Fin k → ℝ}
    (hgs : ∀ g ∈ gs, 0 ≤ evalReal k g x) :
    ∀ {idxs : List Nat}, allLt gs.length idxs = true →
      0 ≤ evalReal k (prodConstraints gs idxs) x
  | [], _ => by simp [prodConstraints]
  | [j], h => by
    simp only [allLt, band_eq_true, Nat.blt_eq] at h
    simp only [prodConstraints]
    exact hgs _ (getExprD_mem h.1)
  | j :: j2 :: js, h => by
    simp only [allLt, band_eq_true, Nat.blt_eq] at h
    simp only [prodConstraints, evalReal_mul]
    have h1 : 0 ≤ evalReal k (getExprD gs j) x := hgs _ (getExprD_mem h.1)
    have h2 : 0 ≤ evalReal k (prodConstraints gs (j2 :: js)) x :=
      prodConstraints_nonneg hgs (by simpa [allLt, band_eq_true, Nat.blt_eq] using h.2)
    exact mul_nonneg h1 h2

private theorem linFormExpr_eq_sum {k : Nat} (x : Fin k → ℝ) :
    ∀ (qRow : List Int) (vs : List PolyExpr),
      qRow.length = vs.length →
      evalReal k (linFormExpr qRow vs) x =
        ∑ j : Fin vs.length, (qRow.getD j.val 0 : ℝ) * evalReal k vs[j] x
  | [], [], _ => by simp [linFormExpr]
  | [q], [v], _ => by simp [linFormExpr]
  | q :: q2 :: qs, v :: v2 :: vs, hlen => by
    have hlen' : (q2 :: qs).length = (v2 :: vs).length := by simpa using hlen
    simp only [linFormExpr, evalReal_add, evalReal_mul, evalReal_const]
    rw [linFormExpr_eq_sum x (q2 :: qs) (v2 :: vs) hlen']
    have hsum : ∑ j : Fin (v :: v2 :: vs).length, ((q :: q2 :: qs).getD j.val 0 : ℝ) *
          evalReal k (v :: v2 :: vs)[j] x =
        (q : ℝ) * evalReal k v x +
          ∑ j : Fin (v2 :: vs).length, ((q2 :: qs).getD j.val 0 : ℝ) * evalReal k (v2 :: vs)[j] x := by
      change ∑ j : Fin ((v2 :: vs).length + 1), ((q :: q2 :: qs).getD j.val 0 : ℝ) *
        evalReal k (v :: v2 :: vs)[j.val] x = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rfl
    exact hsum.symm
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

private theorem quadFormExprAux_eq_sum {k : Nat} (x : Fin k → ℝ) (vsAll : List PolyExpr) :
    ∀ (Q : List (List Int)) (vs : List PolyExpr),
      Q.length = vs.length →
      (∀ i < vs.length, (Q.getD i []).length = vsAll.length) →
      evalReal k (quadFormExprAux vsAll Q vs) x =
        ∑ i : Fin vs.length, ∑ j : Fin vsAll.length,
          (matGet Q i.val j.val : ℝ) * evalReal k vs[i] x * evalReal k vsAll[j] x
  | [], [], _, _ => by simp [quadFormExprAux]
  | [qRow], [v], _, hrow => by
    simp only [quadFormExprAux, evalReal_mul]
    rw [linFormExpr_eq_sum x qRow vsAll (by simpa using hrow 0 (by simp))]
    change evalReal k v x * ∑ j : Fin vsAll.length, (qRow.getD j.val 0 : ℝ) * evalReal k vsAll[j] x =
      ∑ i : Fin 1, ∑ j : Fin vsAll.length, (matGet [qRow] i.val j.val : ℝ) * evalReal k ([v][i.val]) x * evalReal k vsAll[j] x
    rw [Fin.sum_univ_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_zero, List.getElem_cons_zero, matGet, List.getD_cons_zero]
    ring
  | qRow :: q2 :: qRows, v :: v2 :: vs, hlen, hrow => by
    have hlen' : (q2 :: qRows).length = (v2 :: vs).length := by simpa using hlen
    have hrow0 : qRow.length = vsAll.length := by simpa using hrow 0 (by simp)
    have hrow' : ∀ i < (v2 :: vs).length, ((q2 :: qRows).getD i []).length = vsAll.length :=
      fun i hi => by simpa using hrow (i + 1) (by simpa using Nat.succ_lt_succ hi)
    simp only [quadFormExprAux, evalReal_add, evalReal_mul]
    rw [linFormExpr_eq_sum x qRow vsAll hrow0, quadFormExprAux_eq_sum x vsAll (q2 :: qRows) (v2 :: vs) hlen' hrow']
    have hsum : ∑ i : Fin (v :: v2 :: vs).length, ∑ j : Fin vsAll.length,
          (matGet (qRow :: q2 :: qRows) i.val j.val : ℝ) * evalReal k (v :: v2 :: vs)[i] x * evalReal k vsAll[j] x =
        evalReal k v x * (∑ j : Fin vsAll.length, (qRow.getD j.val 0 : ℝ) * evalReal k vsAll[j] x) +
        ∑ i : Fin (v2 :: vs).length, ∑ j : Fin vsAll.length,
          (matGet (q2 :: qRows) i.val j.val : ℝ) * evalReal k (v2 :: vs)[i] x * evalReal k vsAll[j] x := by
      change ∑ i : Fin ((v2 :: vs).length + 1), ∑ j : Fin vsAll.length,
        (matGet (qRow :: q2 :: qRows) i.val j.val : ℝ) * evalReal k (v :: v2 :: vs)[i.val] x * evalReal k vsAll[j] x = _
      rw [Fin.sum_univ_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_zero, List.getElem_cons_zero, matGet, List.getD_cons_zero]
      ring
    exact hsum.symm
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | [_], _ :: _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [_], h, _ => by simp at h

private theorem quadFormExpr_nonneg {k : Nat} (x : Fin k → ℝ) {gram : GramSOSCert}
    (hlen : gram.basis.length = gram.L.length)
    (hldlt : checkLDLt gram.sQ gram.Q gram.L gram.ds = true) :
    0 ≤ evalReal k (quadFormExpr gram.Q gram.basis) x := by
  obtain ⟨hQlen, hQrows⟩ := checkLDLt_dims hldlt
  rw [quadFormExpr, quadFormExprAux_eq_sum x gram.basis gram.Q gram.basis (by omega)
    (fun i hi => by rw [hlen]; exact hQrows i (by omega))]
  have hpsd := checkLDLt_sound_fin hldlt (fun i : Fin gram.L.length =>
    evalReal k (gram.basis[i.val]'(by omega)) x)
  have heq : ∑ i : Fin gram.basis.length, ∑ j : Fin gram.basis.length,
        (matGet gram.Q i.val j.val : ℝ) * evalReal k gram.basis[i] x * evalReal k gram.basis[j] x =
      ∑ i : Fin gram.L.length, ∑ j : Fin gram.L.length,
        (matGet gram.Q i.val j.val : ℝ) * evalReal k (gram.basis[i.val]'(by omega)) x *
          evalReal k (gram.basis[j.val]'(by omega)) x := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => rfl)
  rw [heq]
  exact hpsd

private theorem buildPutinarRHS_nonneg {k : Nat} {gs : List PolyExpr} {x : Fin k → ℝ}
    (hgs : ∀ g ∈ gs, 0 ≤ evalReal k g x) :
    ∀ {terms : List PutinarTerm}, checkPutinarTerms gs.length terms = true →
      0 ≤ evalReal k (buildPutinarRHS gs terms) x
  | [], _ => by simp [buildPutinarRHS]
  | [t], h => by
    simp only [checkPutinarTerms, band_eq_true, Nat.beq_eq] at h
    simp only [buildPutinarRHS, evalReal_mul]
    exact mul_nonneg (prodConstraints_nonneg hgs h.1) (quadFormExpr_nonneg x h.2.1 h.2.2.1)
  | t :: t2 :: ts, h => by
    simp only [checkPutinarTerms, band_eq_true, Nat.beq_eq] at h
    simp only [buildPutinarRHS, evalReal_add, evalReal_mul]
    have h1 := mul_nonneg (prodConstraints_nonneg hgs h.1) (quadFormExpr_nonneg x h.2.1 h.2.2.1)
    have h2 : 0 ≤ evalReal k (buildPutinarRHS gs (t2 :: ts)) x :=
      buildPutinarRHS_nonneg hgs (by simpa [checkPutinarTerms, band_eq_true, Nat.beq_eq] using h.2.2.2)
    exact add_nonneg h1 h2

/-- **Putinar / Preordering Gram-SOS Positivity Soundness (`checkPutinarSOS_sound`):**
combines `checkLDLt` + `checkPolyEqKron` to certify `0 ≤ evalReal k P x` on any semialgebraic
set `K = {x : ∀ g ∈ gs, 0 ≤ evalReal k g x}`. -/
theorem checkPutinarSOS_sound {k : Nat} {P : PolyExpr} {gs : List PolyExpr} {cert : PutinarCert}
    (hok : checkPutinarSOS k P gs cert = true) {x : Fin k → ℝ}
    (hK : ∀ g ∈ gs, 0 ≤ evalReal k g x) :
    0 ≤ evalReal k P x := by
  simp only [checkPutinarSOS, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hd0, hterms, hpoly⟩ := hok
  have heq : evalReal k (.mul (.const (Int.ofNat cert.d0)) P) x =
      evalReal k (buildPutinarRHS gs cert.terms) x := by
    cases hB : Nat.beq cert.B 0
    · rw [hB, bsel_false] at hpoly
      exact checkPolyEqKron_sound hpoly x
    · rw [hB, bsel_true] at hpoly
      exact checkPolyEqKronAuto_sound hpoly x
  have hrhs : 0 ≤ evalReal k (buildPutinarRHS gs cert.terms) x :=
    buildPutinarRHS_nonneg hK hterms
  simp only [evalReal_mul, evalReal_const, Int.ofNat_eq_natCast, Int.cast_natCast] at heq
  rw [← heq] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (by exact_mod_cast hd0)

private theorem buildSquaresExpr_nonneg {k : Nat} (x : Fin k → ℝ) :
    ∀ {ss : List (Int × PolyExpr)}, checkSquaresNonneg ss = true →
      0 ≤ evalReal k (buildSquaresExpr ss) x
  | [], _ => by simp [buildSquaresExpr]
  | [(d, q)], h => by
    simp only [checkSquaresNonneg, band_eq_true, intBle_iff] at h
    simp only [buildSquaresExpr, evalReal_mul, evalReal_const, evalReal_pow]
    exact mul_nonneg (by exact_mod_cast h.1) (sq_nonneg _)
  | (d, q) :: s2 :: ss, h => by
    simp only [checkSquaresNonneg, band_eq_true, intBle_iff] at h
    simp only [buildSquaresExpr, evalReal_add, evalReal_mul, evalReal_const, evalReal_pow]
    have h1 : 0 ≤ (d : ℝ) * (evalReal k q x) ^ 2 := mul_nonneg (by exact_mod_cast h.1) (sq_nonneg _)
    have h2 : 0 ≤ evalReal k (buildSquaresExpr (s2 :: ss)) x :=
      buildSquaresExpr_nonneg x (by simpa [checkSquaresNonneg, band_eq_true, intBle_iff] using h.2)
    exact add_nonneg h1 h2

private theorem buildFactoredRHS_nonneg {k : Nat} {gs : List PolyExpr} {x : Fin k → ℝ}
    (hgs : ∀ g ∈ gs, 0 ≤ evalReal k g x) :
    ∀ {terms : List WeightedSOSTerm}, checkFactoredTerms gs.length terms = true →
      0 ≤ evalReal k (buildFactoredRHS gs terms) x
  | [], _ => by simp [buildFactoredRHS]
  | [t], h => by
    simp only [checkFactoredTerms, band_eq_true] at h
    simp only [buildFactoredRHS, evalReal_mul]
    exact mul_nonneg (prodConstraints_nonneg hgs h.1) (buildSquaresExpr_nonneg x h.2.1)
  | t :: t2 :: ts, h => by
    simp only [checkFactoredTerms, band_eq_true] at h
    simp only [buildFactoredRHS, evalReal_add, evalReal_mul]
    have h1 := mul_nonneg (prodConstraints_nonneg hgs h.1) (buildSquaresExpr_nonneg x h.2.1)
    have h2 : 0 ≤ evalReal k (buildFactoredRHS gs (t2 :: ts)) x :=
      buildFactoredRHS_nonneg hgs (by simpa [checkFactoredTerms, band_eq_true] using h.2.2)
    exact add_nonneg h1 h2

/-- **Factored Putinar SOS Positivity Soundness (`checkPutinarFactoredSOS_sound`):**
verifies `0 ≤ evalReal k P x` on `K = {x : ∀ g ∈ gs, g(x) ≥ 0}` from a direct weighted-squares
decomposition checked by `checkPolyEqKron`. -/
theorem checkPutinarFactoredSOS_sound {k : Nat} {P : PolyExpr} {gs : List PolyExpr}
    {cert : FactoredPutinarCert}
    (hok : checkPutinarFactoredSOS k P gs cert = true) {x : Fin k → ℝ}
    (hK : ∀ g ∈ gs, 0 ≤ evalReal k g x) :
    0 ≤ evalReal k P x := by
  simp only [checkPutinarFactoredSOS, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hd0, hterms, hpoly⟩ := hok
  have heq : evalReal k (.mul (.const (Int.ofNat cert.d0)) P) x =
      evalReal k (buildFactoredRHS gs cert.terms) x := by
    cases hB : Nat.beq cert.B 0
    · rw [hB, bsel_false] at hpoly
      exact checkPolyEqKron_sound hpoly x
    · rw [hB, bsel_true] at hpoly
      exact checkPolyEqKronAuto_sound hpoly x
  have hrhs : 0 ≤ evalReal k (buildFactoredRHS gs cert.terms) x :=
    buildFactoredRHS_nonneg hK hterms
  simp only [evalReal_mul, evalReal_const, Int.ofNat_eq_natCast, Int.cast_natCast] at heq
  rw [← heq] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (by exact_mod_cast hd0)

/-! ## Fast `decide +kernel` Smoke Examples (< 1s Total) -/

section SmokeTests

/-! ### Smoke 1: Exact `LDL^T` Positive-Semidefiniteness (`checkLDLt` & `checkLDLtLower`) -/

private def smokeQ3 : List (List Int) :=
  [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]

private def smokeQ3Lower : List (List Int) :=
  [[2], [-1, 2], [0, -1, 2]]

private def smokeL3 : List (List Int) :=
  [[6], [-3, 6], [0, -4, 6]]

private def smokeD3 : List Int := [12, 9, 8]

private theorem smoke_ldlt_ok : checkLDLt 216 smokeQ3 smokeL3 smokeD3 = true := by
  decide +kernel

private theorem smoke_ldltLower_ok : checkLDLtLower 216 smokeQ3Lower smokeL3 smokeD3 = true := by
  decide +kernel

example (v : Fin 3 → ℝ) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (matGet smokeQ3 i.val j.val : ℝ) * v i * v j :=
  checkLDLt_sound_fin smoke_ldlt_ok v

example (v : Fin 3 → ℝ) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (matGetLowerSym smokeQ3Lower i.val j.val : ℝ) * v i * v j :=
  checkLDLtLower_sound smoke_ldltLower_ok v

/-! ### Smoke 2: 3-Variable Cubic Identity via Kronecker Packing (`checkPolyEqKronAuto`) -/

private def smokeCubicLHS : PolyExpr :=
  .sub (.pow (.add (.var 0) (.add (.var 1) (.var 2))) 3)
       (.add (.pow (.var 0) 3) (.add (.pow (.var 1) 3) (.pow (.var 2) 3)))

private def smokeCubicRHS : PolyExpr :=
  .mul (.const 3)
    (.mul (.add (.var 0) (.var 1))
      (.mul (.add (.var 1) (.var 2)) (.add (.var 2) (.var 0))))

private theorem smoke_polyEq_ok : checkPolyEqKronAuto 3 smokeCubicLHS smokeCubicRHS = true := by
  decide +kernel

example (x y z : ℝ) : (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) = 3 * (x + y) * (y + z) * (z + x) := by
  have h := checkPolyEqKronAuto_sound smoke_polyEq_ok ![x, y, z]
  simp [smokeCubicLHS, smokeCubicRHS, evalReal, toMvPoly] at h
  linarith

/-! ### Smoke 3: Single-Bitmask All-Coefficients-Nonneg (`checkNonnegKronAuto`) -/

private def smokeNonnegP : PolyExpr :=
  .add (.pow (.add (.var 0) (.add (.mul (.const 2) (.var 1)) (.var 2))) 2)
       (.sparse [(1, [1, 1, 1])])

private theorem smoke_nonneg_ok : checkNonnegKronAuto 3 smokeNonnegP = true := by
  decide +kernel

example {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (x + 2 * y + z) ^ 2 + x * y * z := by
  have h := checkNonnegKronAuto_eval_nonneg smoke_nonneg_ok (x := ![x, y, z])
    (fun i => by fin_cases i <;> assumption)
  simp [smokeNonnegP, evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_three, getNatD] at h
  linarith

/-! ### Smoke 4: Triangle-by-Line Splitting + Barycentric Triangle & Prism Bernstein -/

/-- `P(a, b) = 1 - a^2 - b^2 ≥ 0` on `fundTri = {|a| + b ≤ 1, b ≥ 0}` via `splitLine3` + `splitLine2` + `checkTriBernsteinAuto`! -/
private def smokeDiskPoly : PolyExpr :=
  .sparse [(1, [0, 0]), (-1, [2, 0]), (-1, [0, 2])]

/-- Tilted Lorenz-style hinge line `2 a + 3 b - 1 = 0` strictly cutting `fundTri` into 3 triangles! -/
private def smokeHingeLine : Line2Q :=
  ⟨⟨2, 1⟩, ⟨3, 1⟩, ⟨-1, 1⟩⟩

/-- Vertical symmetry line `a = 0` hitting vertex `(0, 1)` (exact 2-triangle cut). -/
private def smokeAxisLine : Line2Q :=
  ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩

private def smokeTriTree : TriTree Nat :=
  .splitLine3 smokeHingeLine
    (.leaf 0)
    (.leaf 0)
    (.splitLine2 smokeAxisLine (.leaf 0) (.leaf 0))

private theorem smoke_triTree_ok :
    checkTriTree (fun T elev => checkTriBernsteinAuto elev T smokeDiskPoly) fundTri smokeTriTree = true := by
  decide +kernel

example (a b : ℝ) (hab : |a| + b ≤ 1) (hb : 0 ≤ b) : 0 ≤ 1 - a ^ 2 - b ^ 2 := by
  have h := polygonCover_sound
    (Goal := fun a b => 0 ≤ evalReal 2 smokeDiskPoly ![a, b])
    (fun T elev _ hok _ _ hmem => checkTriBernsteinAuto_sound hok hmem)
    smoke_triTree_ok a b hab hb
  simp [smokeDiskPoly, evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_two, getNatD] at h
  linarith

/-- 3D compact prism test: `1 - a^2 - b^2 + y ≥ 0` on `fundTri × [0, 2]`. -/
private def smokePrismPoly : PolyExpr :=
  .sparse [(1, [0, 0, 0]), (-1, [2, 0, 0]), (-1, [0, 2, 0]), (1, [0, 0, 1])]

private theorem smoke_prism_ok :
    checkPrismBernsteinAuto 0 0 fundTri ⟨0, 1⟩ ⟨2, 1⟩ smokePrismPoly = true := by
  decide +kernel

private theorem smoke_prismUnb_ok :
    checkPrismNonnegAuto 0 fundTri smokePrismPoly = true := by
  decide +kernel

example (a b y : ℝ) (hab : |a| + b ≤ 1) (hb : 0 ≤ b) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    0 ≤ 1 - a ^ 2 - b ^ 2 + y := by
  have h := checkPrismBernsteinAuto_sound smoke_prism_ok ((memTri2D_fundTri_iff a b).mpr ⟨hab, hb⟩)
    (by simp [QInt.toReal]; exact hy0) (by simp [QInt.toReal]; exact hy2)
  simp [smokePrismPoly, evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_three, getNatD] at h
  linarith

/-! ### Smoke 5: Putinar Gram-SOS (`checkPutinarSOS`) & Factored SOS (`checkPutinarFactoredSOS`) -/

/-- Constraints defining `fundTri`: `g_0 = 1 - a - b`, `g_1 = 1 + a - b`, `g_2 = b`. -/
private def smokeFundGs : List PolyExpr :=
  [.sparse [(1, [0, 0]), (-1, [1, 0]), (-1, [0, 1])],
   .sparse [(1, [0, 0]), (1, [1, 0]), (-1, [0, 1])],
   .var 1]

/-- Polynomial `P(a, b) = (2 a^2 - 2 a b + 2 b^2) + (1 - a^2 - b^2)` certified via Gram-SOS `LDL^T` + Putinar! -/
private def smokePutinarP : PolyExpr :=
  .sparse [(1, [0, 0]), (1, [2, 0]), (-2, [1, 1]), (1, [0, 2])]

private def smokePutinarCert : PutinarCert :=
  { d0 := 1
    B := 0
    terms :=
      [ -- Pure SOS term with 2×2 PSD Gram matrix `Q = [[2, -1], [-1, 2]]` (`2*Q = L diag(1, 3) L^T`)
        { gIdxs := []
          gram := { basis := [.var 0, .var 1], Q := [[2, -1], [-1, 2]], sQ := 2,
                    L := [[2], [-1, 1]], ds := [1, 3] } },
        -- `g_0 * g_1 * 1^2`
        { gIdxs := [0, 1]
          gram := { basis := [.const 1], Q := [[1]], sQ := 1, L := [[1]], ds := [1] } },
        -- `g_0 * g_2 * 1^2`
        { gIdxs := [0, 2]
          gram := { basis := [.const 1], Q := [[1]], sQ := 1, L := [[1]], ds := [1] } },
        -- `g_1 * g_2 * 1^2`
        { gIdxs := [1, 2]
          gram := { basis := [.const 1], Q := [[1]], sQ := 1, L := [[1]], ds := [1] } } ] }

private theorem smoke_putinar_ok :
    checkPutinarSOS 2 smokePutinarP smokeFundGs smokePutinarCert = true := by
  decide +kernel

private def smokeFactoredCert : FactoredPutinarCert :=
  { d0 := 2
    B := 0
    terms :=
      [ { gIdxs := [], squares := [(1, .sub (.mul (.const 2) (.var 0)) (.var 1)), (3, .var 1)] },
        { gIdxs := [0, 1], squares := [(2, .const 1)] },
        { gIdxs := [0, 2], squares := [(2, .const 1)] },
        { gIdxs := [1, 2], squares := [(2, .const 1)] } ] }

private theorem smoke_factoredPutinar_ok :
    checkPutinarFactoredSOS 2 smokePutinarP smokeFundGs smokeFactoredCert = true := by
  decide +kernel

example (a b : ℝ) (hab : |a| + b ≤ 1) (hb : 0 ≤ b) :
    0 ≤ 1 + a ^ 2 - 2 * a * b + b ^ 2 := by
  have hK : ∀ g ∈ smokeFundGs, 0 ≤ evalReal 2 g ![a, b] := by
    intro g hg
    simp only [smokeFundGs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp [evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_two, getNatD]
      linarith [le_abs_self a]
    · simp [evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_two, getNatD]
      linarith [neg_le_abs a]
    · simp [evalReal, toMvPoly]
      exact hb
  have h := checkPutinarSOS_sound smoke_putinar_ok hK
  simp [smokePutinarP, evalReal, toMvPoly, sparseToMvPoly, Fin.prod_univ_two, getNatD] at h
  linarith

end SmokeTests

end YuQ9.Cert


