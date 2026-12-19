-- Prove2me | Definitions.hex_ad.hex_af.Def_YuQ9_Cert_KronSOSPolySound
-- name    : YuQ9_Cert_KronSOSPolySound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:37:29.822669+00:00
-- url     : https://prove2.me/theorems/adaf1bf9-9d9b-5eaa-b6c2-0374c45e70ea
-- title:
--   YuQ9.Cert.KronSOSPolySound: verbatim lift of upstream YuQ9/Cert/KronSOSPolySound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/KronSOSPolySound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 43 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_7f.hex_60.Def_YuQ9_Cert_KronSOS
import Definitions.hex_6c.hex_99.Def_YuQ9_Cert_Part3D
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
# `YuQ9.Cert.KronSOSPolySound`: Soundness of `LDL^T` PSD & Multivariate Kronecker Packing

Proves over `ℝ` (strictly using standard axioms `{propext, Classical.choice, Quot.sound}`):
1. **Part (a) (`LDL^T` PSD):**
   * `checkLDLt_sound_fin`: `checkLDLt sQ Q L ds = true → ∀ v : Fin L.length → ℝ, 0 ≤ ∑ i j, (Q[i][j] : ℝ) * v i * v j`.
   * `checkLDLt_sound`: list-form quadratic form `0 ≤ evalQuadFormReal Q vs` for `vs.length = L.length`.
   * `checkLDLtLower_sound`: symmetric lower-triangular `LDL^T` PSD soundness.
2. **Part (b) (Multivariate Kronecker Packing):**
   * `checkPolyEqKron_sound_poly`, `checkPolyEqKron_sound`, `checkPolyEqKronAuto_sound`:
     single-GMP-integer Kronecker equality implies formal polynomial equality in `MvPolynomial (Fin k) ℤ`
     and pointwise equality `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`.
   * `checkNonnegKron_sound`, `checkNonnegKron_eval_nonneg`, `checkNonnegKronAuto_eval_nonneg`:
     single-`Nat.land` Kronecker bitmask check implies every multivariate coefficient `c_α ≥ 0`,
     hence `∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ evalReal k e x`.
   * `checkPosKron_sound`, `checkPosKronAuto_sound`: strict positivity of all in-box coefficients (`c_α ≥ 1`).
-/

set_option autoImplicit false

namespace YuQ9.Cert

open scoped BigOperators
open MvPolynomial

/-! ## Raw Primitive Rewrite Helpers -/

private theorem nat_add_rfl (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_rfl (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_rfl (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_rfl (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_pow_rfl (a b : Nat) : Nat.pow a b = a ^ b := rfl
private theorem nat_land_rfl (a b : Nat) : Nat.land a b = (a &&& b) := rfl
private theorem nat_shiftLeft_rfl (a s : Nat) : Nat.shiftLeft a s = a * 2 ^ s := Nat.shiftLeft_eq a s
private theorem int_add_rfl (a b : Int) : Int.add a b = a + b := rfl
private theorem int_sub_rfl (a b : Int) : Int.sub a b = a - b := rfl
private theorem int_mul_rfl (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_neg_rfl (a : Int) : Int.neg a = -a := rfl

theorem intPowFast_eq (a : Int) (n : Nat) : intPowFast a n = a ^ n := by
  match n with
  | 0 => simp [intPowFast]
  | 1 => simp [intPowFast]
  | 2 => simp [intPowFast, sq]
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    simp only [intPowFast, intPowAux_eq, pow_succ']

theorem getNatD_eq_getD : ∀ (l : List Nat) (i : Nat), getNatD l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, Nat.succ i => by
    simp [getNatD, getNatD_eq_getD xs i]

/-! ## Part (a): Soundness of Exact Integer `LDL^T` Positive-Semidefiniteness -/

/-- Safe matrix entry `(i, j)` of `Q : List (List Int)` (defaults to `0`). -/
def matGet (Q : List (List Int)) (i j : Nat) : Int :=
  (Q.getD i []).getD j 0

/-- Symmetric matrix entry from a lower-triangular matrix `QLower` (uses `(i, j)` if `j ≤ i`, else `(j, i)`). -/
def matGetLowerSym (QLower : List (List Int)) (i j : Nat) : Int :=
  if j ≤ i then matGet QLower i j else matGet QLower j i

private theorem allNonneg_sound : ∀ {ds : List Int}, allNonneg ds = true → ∀ d ∈ ds, (0 : Int) ≤ d
  | [], _ => fun _ h => nomatch h
  | d :: ds, h => by
    simp only [allNonneg, band_eq_true, intBle_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact allNonneg_sound h.2 x hx'

private theorem weightedDotAux_eq : ∀ (ds a b : List Int) (acc : Int),
    weightedDotAux ds a b acc =
      acc + ∑ k : Fin ds.length, ds[k] * (a.getD k.val 0) * (b.getD k.val 0)
  | [], a, b, acc => by simp [weightedDotAux]
  | d :: ds, [], b, acc => by
    simp only [weightedDotAux, List.getD_nil, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  | d :: ds, a :: as, [], acc => by
    simp only [weightedDotAux, List.getD_nil, mul_zero, Finset.sum_const_zero, add_zero]
  | d :: ds, a :: as, b :: bs, acc => by
    simp only [weightedDotAux, int_add_rfl, int_mul_rfl]
    rw [weightedDotAux_eq ds as bs (acc + d * (a * b))]
    have hsum : ∑ k : Fin (d :: ds).length, (d :: ds)[k] * (a :: as).getD k.val 0 * (b :: bs).getD k.val 0 =
        d * a * b + ∑ k : Fin ds.length, ds[k] * as.getD k.val 0 * bs.getD k.val 0 := by
      change ∑ k : Fin (ds.length + 1), (d :: ds)[k.val] * (a :: as).getD k.val 0 * (b :: bs).getD k.val 0 = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getD_cons_zero, List.getD_cons_succ]
      rfl
    rw [hsum]
    ring

theorem weightedDot_eq (ds a b : List Int) :
    weightedDot ds a b = ∑ k : Fin ds.length, ds[k] * (a.getD k.val 0) * (b.getD k.val 0) := by
  simpa [weightedDot] using weightedDotAux_eq ds a b 0

theorem weightedDot_comm (ds a b : List Int) : weightedDot ds a b = weightedDot ds b a := by
  rw [weightedDot_eq, weightedDot_eq]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem checkLDLtRow_spec (sQ : Int) (ds lRow : List Int) :
    ∀ (qRow : List Int) (Lall : List (List Int)),
      checkLDLtRow sQ ds lRow qRow Lall = true →
      qRow.length = Lall.length ∧
      ∀ (j : Nat), j < Lall.length →
        sQ * qRow.getD j 0 = weightedDot ds lRow (Lall.getD j [])
  | [], [], _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | q :: qs, l2 :: ls, h => by
    simp only [checkLDLtRow, band_eq_true, intBeq_iff, int_mul_rfl] at h
    obtain ⟨hlen, hrest⟩ := checkLDLtRow_spec sQ ds lRow qs ls h.2
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact hrest j' (Nat.lt_of_succ_lt_succ hj)
  | [], _ :: _, h => by simp [checkLDLtRow] at h
  | _ :: _, [], h => by simp [checkLDLtRow] at h

private theorem checkLDLtRows_spec (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    ∀ (Q L : List (List Int)),
      checkLDLtRows sQ ds Lall Q L = true →
      Q.length = L.length ∧
      ∀ (i : Nat), i < L.length →
        (Q.getD i []).length = Lall.length ∧
        ∀ (j : Nat), j < Lall.length →
          sQ * matGet Q i j = weightedDot ds (L.getD i []) (Lall.getD j [])
  | [], [], _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | qRow :: qRows, lRow :: lRows, h => by
    simp only [checkLDLtRows, band_eq_true] at h
    obtain ⟨hrowLen, hrowEq⟩ := checkLDLtRow_spec sQ ds lRow qRow Lall h.1
    obtain ⟨hlen, hrest⟩ := checkLDLtRows_spec sQ ds Lall qRows lRows h.2
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨by simpa using hrowLen, fun j hj => ?_⟩
      simpa [matGet] using hrowEq j hj
    | succ i' =>
      obtain ⟨h1, h2⟩ := hrest i' (Nat.lt_of_succ_lt_succ hi)
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      simpa [matGet] using h2 j hj
  | [], _ :: _, h => by simp [checkLDLtRows] at h
  | _ :: _, [], h => by simp [checkLDLtRows] at h

/-- **Exact `LDL^T` Positive-Semidefiniteness Soundness (`checkLDLt_sound_fin`):**
if `checkLDLt sQ Q L ds = true`, then `Q` is `m × m` (`m = L.length`) and positive semidefinite:
`∀ v : Fin L.length → ℝ, 0 ≤ ∑ i, ∑ j, (matGet Q i j : ℝ) * v i * v j`. -/
theorem checkLDLt_sound_fin {sQ : Nat} {Q L : List (List Int)} {ds : List Int}
    (hok : checkLDLt sQ Q L ds = true) (v : Fin L.length → ℝ) :
    0 ≤ ∑ i : Fin L.length, ∑ j : Fin L.length, (matGet Q i.val j.val : ℝ) * v i * v j := by
  simp only [checkLDLt, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hsQpos, hds, hrows⟩ := hok
  have hds_nn : ∀ k : Fin ds.length, (0 : ℝ) ≤ (ds[k] : ℝ) := fun k => by
    exact_mod_cast allNonneg_sound hds ds[k] (List.getElem_mem k.isLt)
  obtain ⟨_, hentry⟩ := checkLDLtRows_spec (Int.ofNat sQ) ds L Q L hrows
  have hsQr : (0 : ℝ) < (sQ : ℝ) := by exact_mod_cast hsQpos
  have hscaled : (sQ : ℝ) * ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGet Q i.val j.val : ℝ) * v i * v j =
      ∑ k : Fin ds.length, (ds[k] : ℝ) *
        (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : Fin L.length,
        (sQ : ℝ) * ∑ j : Fin L.length, (matGet Q i.val j.val : ℝ) * v i * v j =
        ∑ j : Fin L.length, ∑ k : Fin ds.length,
          (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
            (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqZ := (hentry i.val i.isLt).2 j.val j.isLt
      rw [weightedDot_eq] at heqZ
      have heqR : (sQ : ℝ) * (matGet Q i.val j.val : ℝ) =
          ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
            ((L.getD j.val []).getD k.val 0 : ℝ) := by
        have hcast : ((Int.ofNat sQ * matGet Q i.val j.val : Int) : ℝ) =
            ((∑ k : Fin ds.length, ds[k] * (L.getD i.val []).getD k.val 0 *
              (L.getD j.val []).getD k.val 0 : Int) : ℝ) := congrArg (Int.cast : Int → ℝ) heqZ
        simpa [Int.ofNat_eq_natCast] using hcast
      calc (sQ : ℝ) * ((matGet Q i.val j.val : ℝ) * v i * v j)
          = ((sQ : ℝ) * (matGet Q i.val j.val : ℝ)) * (v i * v j) := by ring
        _ = (∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ)) * (v i * v j) := by rw [heqR]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ) * (v i * v j) := by rw [Finset.sum_mul]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
            refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin L.length, ∑ j : Fin L.length, ∑ k : Fin ds.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j)
        = ∑ i : Fin L.length, ∑ k : Fin ds.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin ds.length, ∑ i : Fin L.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := Finset.sum_comm
      _ = ∑ k : Fin ds.length, (ds[k] : ℝ) *
            (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_nn : 0 ≤ ∑ k : Fin ds.length, (ds[k] : ℝ) *
      (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hds_nn k) (sq_nonneg _)
  nlinarith

/-- Check that `Q` has exact square dimensions `L.length × L.length` whenever `checkLDLt` succeeds. -/
theorem checkLDLt_dims {sQ : Nat} {Q L : List (List Int)} {ds : List Int}
    (hok : checkLDLt sQ Q L ds = true) :
    Q.length = L.length ∧ ∀ i < L.length, (Q.getD i []).length = L.length := by
  simp only [checkLDLt, band_eq_true] at hok
  obtain ⟨hlen, hentry⟩ := checkLDLtRows_spec (Int.ofNat sQ) ds L Q L hok.2.2
  exact ⟨hlen, fun i hi => (hentry i hi).1⟩

private theorem checkLDLtLowerRow_spec (sQ : Int) (ds lRow : List Int) :
    ∀ (cnt : Nat) (qRow : List Int) (Lall : List (List Int)),
      checkLDLtLowerRow sQ ds lRow cnt qRow Lall = true →
      cnt ≤ Lall.length ∧
      ∀ (j : Nat), j < cnt → sQ * qRow.getD j 0 = weightedDot ds lRow (Lall.getD j [])
  | 0, [], _, _ => ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | Nat.succ k, q :: qs, l2 :: ls, h => by
    simp only [checkLDLtLowerRow, band_eq_true, intBeq_iff, int_mul_rfl] at h
    obtain ⟨hle, hrest⟩ := checkLDLtLowerRow_spec sQ ds lRow k qs ls h.2
    refine ⟨Nat.succ_le_succ hle, fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact hrest j' (Nat.lt_of_succ_lt_succ hj)
  | 0, _ :: _, _, h => by simp [checkLDLtLowerRow] at h
  | Nat.succ _, [], _, h => by simp [checkLDLtLowerRow] at h
  | Nat.succ _, _ :: _, [], h => by simp [checkLDLtLowerRow] at h

private theorem checkLDLtLowerRows_spec (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    ∀ (idx : Nat) (Q L : List (List Int)),
      checkLDLtLowerRows sQ ds Lall idx Q L = true →
      Q.length = L.length ∧
      ∀ (i : Nat), i < L.length →
        ∀ (j : Nat), j ≤ idx + i →
          sQ * matGet Q i j = weightedDot ds (L.getD i []) (Lall.getD j [])
  | _, [], [], _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | idx, qRow :: qRows, lRow :: lRows, h => by
    simp only [checkLDLtLowerRows, band_eq_true, nat_add_rfl] at h
    obtain ⟨_, hrow⟩ := checkLDLtLowerRow_spec sQ ds lRow (idx + 1) qRow Lall h.1
    obtain ⟨hlen, hrest⟩ := checkLDLtLowerRows_spec sQ ds Lall (idx + 1) qRows lRows h.2
    refine ⟨by simp [hlen], fun i hi j hj => ?_⟩
    cases i with
    | zero =>
      have hlt : j < idx + 1 := by omega
      simpa [matGet] using hrow j hlt
    | succ i' =>
      have hj' : j ≤ idx + 1 + i' := by omega
      simpa [matGet] using hrest i' (Nat.lt_of_succ_lt_succ hi) j hj'
  | _, [], _ :: _, h => by simp [checkLDLtLowerRows] at h
  | _, _ :: _, [], h => by simp [checkLDLtLowerRows] at h

/-- **Lower-Triangular `LDL^T` Positive-Semidefiniteness Soundness (`checkLDLtLower_sound`):**
if `checkLDLtLower sQ QLower L ds = true`, then the symmetrized matrix `matGetLowerSym QLower`
is positive semidefinite over `ℝ`. -/
theorem checkLDLtLower_sound {sQ : Nat} {QLower L : List (List Int)} {ds : List Int}
    (hok : checkLDLtLower sQ QLower L ds = true) (v : Fin L.length → ℝ) :
    0 ≤ ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j := by
  simp only [checkLDLtLower, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hsQpos, hds, hrows⟩ := hok
  have hds_nn : ∀ k : Fin ds.length, (0 : ℝ) ≤ (ds[k] : ℝ) := fun k => by
    exact_mod_cast allNonneg_sound hds ds[k] (List.getElem_mem k.isLt)
  obtain ⟨_, hentry⟩ := checkLDLtLowerRows_spec (Int.ofNat sQ) ds L 0 QLower L hrows
  have hsym : ∀ (i j : Fin L.length),
      Int.ofNat sQ * matGetLowerSym QLower i.val j.val =
        weightedDot ds (L.getD i.val []) (L.getD j.val []) := by
    intro i j
    unfold matGetLowerSym
    split_ifs with hji
    · exact hentry i.val i.isLt j.val (by omega)
    · rw [weightedDot_comm]
      exact hentry j.val j.isLt i.val (by omega)
  have hsQr : (0 : ℝ) < (sQ : ℝ) := by exact_mod_cast hsQpos
  have hscaled : (sQ : ℝ) * ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j =
      ∑ k : Fin ds.length, (ds[k] : ℝ) *
        (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : Fin L.length,
        (sQ : ℝ) * ∑ j : Fin L.length, (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j =
        ∑ j : Fin L.length, ∑ k : Fin ds.length,
          (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
            (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqZ := hsym i j
      rw [weightedDot_eq] at heqZ
      have heqR : (sQ : ℝ) * (matGetLowerSym QLower i.val j.val : ℝ) =
          ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
            ((L.getD j.val []).getD k.val 0 : ℝ) := by
        have hcast := congrArg (Int.cast : Int → ℝ) heqZ
        simpa [Int.ofNat_eq_natCast] using hcast
      calc (sQ : ℝ) * ((matGetLowerSym QLower i.val j.val : ℝ) * v i * v j)
          = ((sQ : ℝ) * (matGetLowerSym QLower i.val j.val : ℝ)) * (v i * v j) := by ring
        _ = (∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ)) * (v i * v j) := by rw [heqR]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ) * (v i * v j) := by rw [Finset.sum_mul]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
            refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin L.length, ∑ j : Fin L.length, ∑ k : Fin ds.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j)
        = ∑ i : Fin L.length, ∑ k : Fin ds.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin ds.length, ∑ i : Fin L.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := Finset.sum_comm
      _ = ∑ k : Fin ds.length, (ds[k] : ℝ) *
            (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_nn : 0 ≤ ∑ k : Fin ds.length, (ds[k] : ℝ) *
      (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hds_nn k) (sq_nonneg _)
  nlinarith

/-! ## Part (b): Univariate Base-`X` Digit & Kronecker Lemmas -/

/-- Integer base-`X` evaluation `∑_k l_k * X^k`. -/
def ieval (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + X * ieval X l

@[simp] theorem ieval_nil (X : ℤ) : ieval X [] = 0 := rfl
@[simp] theorem ieval_cons (X a : ℤ) (l : List ℤ) : ieval X (a :: l) = a + X * ieval X l := rfl

theorem ieval_eq_sum (X : ℤ) : ∀ (l : List ℤ),
    ieval X l = ∑ j : Fin l.length, l[j] * X ^ j.val
  | [] => by simp
  | a :: l => by
    rw [ieval_cons, ieval_eq_sum X l]
    have hsum : ∑ j : Fin (a :: l).length, (a :: l)[j] * X ^ j.val =
        a + X * ∑ j : Fin l.length, l[j] * X ^ j.val := by
      change ∑ j : Fin (l.length + 1), (a :: l)[j.val] * X ^ j.val = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        pow_zero, mul_one, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change l[j.val] * (X * X ^ j.val) = X * (l[j.val] * X ^ j.val)
      ring
    exact hsum.symm

/-- **Univariate Kronecker uniqueness:** if `ieval X l = 0` and every `|c| < X`, then every `c = 0`. -/
theorem eq_zero_of_ieval_zero {X : ℤ} (hX : 0 < X) :
    ∀ (l : List ℤ), ieval X l = 0 → (∀ c ∈ l, |c| < X) → ∀ c ∈ l, c = 0
  | [], _, _ => fun _ hc => nomatch hc
  | a :: l, h0, hbd => by
    rw [ieval_cons] at h0
    have ha := hbd a (List.mem_cons_self ..)
    rw [abs_lt] at ha
    have hr0 : ieval X l = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ieval X l ≤ -1 := by omega
        have : X * ieval X l ≤ -X := by nlinarith
        linarith
      · have hge : 1 ≤ ieval X l := by omega
        have : X ≤ X * ieval X l := by nlinarith
        linarith
    have ha0 : a = 0 := by rw [hr0, mul_zero, add_zero] at h0; exact h0
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ha0
    · exact eq_zero_of_ieval_zero hX l hr0 (fun y hy => hbd y (List.mem_cons_of_mem a hy)) c hc'

/-- **Digit nonnegativity lemma:** if `(W : ℤ) = ieval (2 * h) l` with `-h ≤ f < 2 * h` for all
`f ∈ l`, and bit `h` of every base-`(2 * h)` digit of `W` below `l.length` is `0`, then every `f ≥ 0`. -/
theorem digits_nonneg {h : ℕ} (hh : 0 < h) :
    ∀ (l : List ℤ) (W : ℕ), (W : ℤ) = ieval (2 * h) l →
      (∀ f ∈ l, -(h : ℤ) ≤ f ∧ f < 2 * h) →
      (∀ k < l.length, W / (2 * h) ^ k / h % 2 = 0) →
      ∀ f ∈ l, 0 ≤ f := by
  intro l
  induction l with
  | nil => intro W _ _ _ f hf; simp at hf
  | cons a l ih =>
    intro W hW hbd hbits
    obtain ⟨ha1, ha2⟩ := hbd a (List.mem_cons_self ..)
    have h0 := hbits 0 (by simp)
    simp only [pow_zero, Nat.div_one] at h0
    rw [ieval_cons] at hW
    have hh' : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    have ha : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      have hW'1 : 1 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ 0 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ 0 := by nlinarith
        linarith
      obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = ieval (2 * h) l - 1 :=
        ⟨(ieval (2 * h) l - 1).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = a + 2 * h :=
        ⟨(a + 2 * h).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hWn : W = r + h * (2 * q) := by
        have : (W : ℤ) = r + h * (2 * q) := by rw [hW, hr, hq]; ring
        exact_mod_cast this
      have hr1 : h ≤ r := by
        have : (h : ℤ) ≤ r := by rw [hr]; linarith
        exact_mod_cast this
      have hr2 : r < 2 * h := by
        have : (r : ℤ) < 2 * h := by rw [hr]; linarith
        exact_mod_cast this
      have hdiv : W / h = r / h + 2 * q := by rw [hWn, Nat.add_mul_div_left _ _ hh]
      have hrh : r / h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, hrh] at h0
      omega
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ha
    · have hW'0 : 0 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ -1 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ -(2 * h) := by nlinarith
        linarith
      obtain ⟨w', hw'⟩ : ∃ w' : ℕ, (w' : ℤ) = ieval (2 * h) l :=
        ⟨(ieval (2 * h) l).toNat, Int.toNat_of_nonneg hW'0⟩
      obtain ⟨an, han⟩ : ∃ an : ℕ, (an : ℤ) = a := ⟨a.toNat, Int.toNat_of_nonneg ha⟩
      have hWn : W = an + 2 * h * w' := by
        have : (W : ℤ) = an + 2 * h * w' := by rw [hW, han, hw']
        exact_mod_cast this
      have han2 : an < 2 * h := by
        have : (an : ℤ) < 2 * h := by rw [han]; exact ha2
        exact_mod_cast this
      have hdivX : W / (2 * h) = w' := by
        rw [hWn, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt han2, zero_add]
      refine ih w' hw' (fun g hg => hbd g (List.mem_cons_of_mem a hg)) (fun k hk => ?_) f hf'
      have hb := hbits (k + 1) (by simp; omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdivX] at hb
      exact hb

/-- All-ones number `∑_{j < K} X^j`. -/
def onesN (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 1 + X * onesN X K

private theorem onesN_mul_sub_one (X : ℕ) (hX : 1 ≤ X) : ∀ K : ℕ, onesN X K * (X - 1) + 1 = X ^ K
  | 0 => by simp [onesN]
  | K + 1 => by
    have ih := onesN_mul_sub_one X hX K
    simp only [onesN, pow_succ]
    zify [hX] at ih ⊢
    have h1 : ((X : ℤ) ^ K) = (onesN X K : ℤ) * ((X : ℤ) - 1) + 1 := by rw [← ih]
    rw [h1]
    ring

theorem onesMask_eq_onesN {B : ℕ} (hB : 1 ≤ B) (K : ℕ) :
    onesMask B K = onesN (2 ^ B) K := by
  unfold onesMask
  simp only [nat_div_rfl, nat_sub_rfl, nat_mul_rfl, nat_shiftLeft_rfl, one_mul]
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h := onesN_mul_sub_one (2 ^ B) (by omega) K
  rw [← pow_mul] at h
  apply Nat.div_eq_of_eq_mul_left (by omega)
  omega

private theorem onesN_div_pow {X : ℕ} (hX : 2 ≤ X) :
    ∀ (k K : ℕ), k ≤ K → onesN X K / X ^ k = onesN X (K - k)
  | 0, K, _ => by simp
  | k + 1, K, hK => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 : onesN X (K' + 1) / X = onesN X K' := by
      show (1 + X * onesN X K') / X = onesN X K'
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1, onesN_div_pow hX k K' (by omega), Nat.add_sub_add_right]

private theorem onesN_odd {X : ℕ} (hX : 2 ∣ X) : ∀ K, 1 ≤ K → onesN X K % 2 = 1 := by
  intro K hK
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨c, rfl⟩ := hX
  show (1 + 2 * c * onesN (2 * c) K') % 2 = 1
  rw [mul_assoc, Nat.add_mul_mod_self_left]

private theorem two_mul_two_pow_pred {B : ℕ} (hB : 1 ≤ B) : 2 * 2 ^ (B - 1) = 2 ^ B := by
  rw [← pow_succ']
  congr 1
  omega

theorem bits_of_land_topMask {B K : ℕ} (hB : 1 ≤ B) {z : ℕ}
    (hz : Nat.land z (topMask B K) = 0) :
    ∀ k < K, z / (2 ^ B) ^ k / 2 ^ (B - 1) % 2 = 0 := by
  rw [nat_land_rfl, topMask, nat_shiftLeft_rfl, nat_sub_rfl, onesMask_eq_onesN hB] at hz
  intro k hk
  have hX : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hpow : 2 ^ (B * k + (B - 1)) = 2 ^ (B - 1) * (2 ^ B) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  have htop : (onesN (2 ^ B) K * 2 ^ (B - 1)).testBit (B * k + (B - 1)) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, hpow, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by positivity), onesN_div_pow hX k K hk.le]
    exact onesN_odd ⟨2 ^ (B - 1), (two_mul_two_pow_pred hB).symm⟩ (K - k) (by omega)
  have hzb : z.testBit (B * k + (B - 1)) = false := by
    have := congrArg (fun n => n.testBit (B * k + (B - 1))) hz
    simp only [Nat.testBit_and, Nat.zero_testBit, htop, Bool.and_true] at this
    exact this
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, hpow, mul_comm,
    ← Nat.div_div_eq_div_mul] at hzb
  rcases Nat.mod_two_eq_zero_or_one (z / (2 ^ B) ^ k / 2 ^ (B - 1)) with h | h
  · exact h
  · exact absurd h hzb

private theorem onesN_cast (X : ℕ) : ∀ K, ((onesN X K : ℕ) : ℤ) = ieval X (List.replicate K 1)
  | 0 => rfl
  | K + 1 => by simp [onesN, List.replicate_succ, ieval_cons, onesN_cast X K]

private theorem ieval_map_sub_one (X : ℤ) : ∀ l : List ℤ,
    ieval X (l.map (· - 1)) = ieval X l - ieval X (List.replicate l.length 1)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, ieval_cons, List.length_cons, List.replicate_succ, ieval_map_sub_one X l]
    ring

theorem nonneg_of_digit_test {B : ℕ} (hB : 1 ≤ B) (l : List ℤ) {M : ℕ} (hM : 4 * M < 2 ^ B)
    (hl : ∀ e ∈ l, |e| ≤ M) {z : ℕ}
    (hz : (z : ℤ) = ieval (2 ^ B) l)
    (hand : Nat.land z (topMask B l.length) = 0) :
    ∀ e ∈ l, 0 ≤ e := by
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have h2 := two_mul_two_pow_pred hB
  have h2z : (2 : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast h2
  refine digits_nonneg hh l z ?_ ?_ ?_
  · rw [h2z]; exact hz
  · intro f hf
    have hb := hl f hf
    rw [abs_le] at hb
    have hMz : (4 : ℤ) * (M : ℤ) < 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by rw [h2z]; exact_mod_cast hM
    constructor <;> linarith
  · intro k hk
    rw [h2]
    exact bits_of_land_topMask hB hand k hk

theorem pos_of_digit_test {B : ℕ} (hB : 1 ≤ B) (l : List ℤ) {M : ℕ} (hM : 4 * M < 2 ^ B)
    (hl : ∀ e ∈ l, |e| ≤ M) {z : ℕ}
    (hz : ieval (2 ^ B) l - (onesMask B l.length : ℕ) = z)
    (hand : Nat.land z (topMask B l.length) = 0) :
    ∀ e ∈ l, 1 ≤ e := by
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have h2 := two_mul_two_pow_pred hB
  have h2z : (2 : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast h2
  have hdig := digits_nonneg hh (l.map (· - 1)) z ?_ ?_ ?_
  · intro e he
    have := hdig (e - 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    linarith
  · rw [← hz, h2z, ieval_map_sub_one, onesMask_eq_onesN hB, onesN_cast]
    push_cast
    rfl
  · intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have hb := hl e he
    rw [abs_le] at hb
    have hMz : (4 : ℤ) * (M : ℤ) < 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by rw [h2z]; exact_mod_cast hM
    constructor <;> linarith
  · intro k hk
    rw [List.length_map] at hk
    rw [h2]
    exact bits_of_land_topMask hB hand k hk

/-! ## Multivariate Polynomial Semantics `toMvPoly` & `evalReal` -/

/-- Convert a sparse term list to `MvPolynomial (Fin k) ℤ`. -/
noncomputable def sparseToMvPoly (k : Nat) : List (Int × List Nat) → MvPolynomial (Fin k) ℤ
  | [] => 0
  | (c, exps) :: ts =>
    MvPolynomial.C c * (∏ i : Fin k, (MvPolynomial.X i) ^ (getNatD exps i.val)) +
      sparseToMvPoly k ts

/-- Formal integer multivariate polynomial represented by `e : PolyExpr` in `k` variables. -/
noncomputable def toMvPoly (k : Nat) : PolyExpr → MvPolynomial (Fin k) ℤ
  | .const c => MvPolynomial.C c
  | .var idx => if h : idx < k then MvPolynomial.X ⟨idx, h⟩ else 0
  | .neg e => -toMvPoly k e
  | .add e1 e2 => toMvPoly k e1 + toMvPoly k e2
  | .sub e1 e2 => toMvPoly k e1 - toMvPoly k e2
  | .mul e1 e2 => toMvPoly k e1 * toMvPoly k e2
  | .pow e n => (toMvPoly k e) ^ n
  | .sparse ts => sparseToMvPoly k ts

/-- Real-valued evaluation of `e : PolyExpr` at `x : Fin k → ℝ`. -/
noncomputable def evalReal (k : Nat) (e : PolyExpr) (x : Fin k → ℝ) : ℝ :=
  MvPolynomial.aeval x (toMvPoly k e)

@[simp] theorem evalReal_const (k : Nat) (c : Int) (x : Fin k → ℝ) :
    evalReal k (.const c) x = (c : ℝ) := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_var {k idx : Nat} (h : idx < k) (x : Fin k → ℝ) :
    evalReal k (.var idx) x = x ⟨idx, h⟩ := by
  simp [evalReal, toMvPoly, h]

@[simp] theorem evalReal_neg (k : Nat) (e : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.neg e) x = -evalReal k e x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_add (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.add e1 e2) x = evalReal k e1 x + evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_sub (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.sub e1 e2) x = evalReal k e1 x - evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_mul (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.mul e1 e2) x = evalReal k e1 x * evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_pow (k : Nat) (e : PolyExpr) (n : Nat) (x : Fin k → ℝ) :
    evalReal k (.pow e n) x = (evalReal k e x) ^ n := by
  simp [evalReal, toMvPoly]

theorem evalReal_sparse_nil (k : Nat) (x : Fin k → ℝ) :
    evalReal k (.sparse []) x = 0 := by
  simp [evalReal, toMvPoly, sparseToMvPoly]

theorem evalReal_sparse_cons (k : Nat) (c : Int) (exps : List Nat) (ts : List (Int × List Nat))
    (x : Fin k → ℝ) :
    evalReal k (.sparse ((c, exps) :: ts)) x =
      (c : ℝ) * (∏ i : Fin k, (x i) ^ (getNatD exps i.val)) + evalReal k (.sparse ts) x := by
  simp [evalReal, toMvPoly, sparseToMvPoly, map_prod]

/-! ## `L_1`-Norm Majorant Bounds -/

/-- `L_1`-norm `∑_m |coeff m f|` of a multivariate integer polynomial. -/
noncomputable def l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

theorem coeff_natAbs_le_l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) (m : Fin k →₀ ℕ) :
    (f.coeff m).natAbs ≤ l1Norm f := by
  by_cases hm : m ∈ f.support
  · exact Finset.single_le_sum (f := fun s => (f.coeff s).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact Nat.zero_le _

theorem coeff_abs_le_l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) (m : Fin k →₀ ℕ) :
    |f.coeff m| ≤ (l1Norm f : ℤ) := by
  have h : (f.coeff m).natAbs ≤ l1Norm f := coeff_natAbs_le_l1Norm f m
  have habs : |f.coeff m| = ((f.coeff m).natAbs : ℤ) := Int.abs_eq_natAbs (f.coeff m)
  rw [habs]
  exact_mod_cast h

private theorem l1Norm_zero (k : Nat) : l1Norm (0 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [l1Norm]

private theorem l1Norm_C {k : Nat} (c : ℤ) : l1Norm (MvPolynomial.C c : MvPolynomial (Fin k) ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    rw [MvPolynomial.support_C, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_C, if_pos rfl]

private theorem l1Norm_X {k : Nat} (i : Fin k) : l1Norm (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) = 1 := by
  unfold l1Norm
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem l1Norm_neg {k : Nat} (f : MvPolynomial (Fin k) ℤ) : l1Norm (-f) = l1Norm f := by
  unfold l1Norm
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem l1Norm_eq_sum_of_subset {k : Nat} (f : MvPolynomial (Fin k) ℤ)
    {S : Finset (Fin k →₀ ℕ)} (hS : f.support ⊆ S) :
    l1Norm f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold l1Norm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  rfl

private theorem l1Norm_add_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  have hsub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [l1Norm_eq_sum_of_subset (f + g) hsub,
      l1Norm_eq_sum_of_subset f Finset.subset_union_left,
      l1Norm_eq_sum_of_subset g Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

private theorem l1Norm_sub_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f - g) ≤ l1Norm f + l1Norm g := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add_le f (-g)).trans (by rw [l1Norm_neg])

private theorem l1Norm_monomial {k : Nat} (m : Fin k →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private theorem l1Norm_sum_le {k : Nat} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (F : ι → MvPolynomial (Fin k) ℤ) :
    l1Norm (∑ x ∈ S, F x) ≤ ∑ x ∈ S, l1Norm (F x) := by
  induction S using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem l1Norm_monomial_mul_le {k : Nat} (a : Fin k →₀ ℕ) (c : ℤ)
    (g : MvPolynomial (Fin k) ℤ) :
    l1Norm (MvPolynomial.monomial a c * g) ≤ c.natAbs * l1Norm g := by
  classical
  have h1 : MvPolynomial.monomial a c * g =
      ∑ b ∈ g.support, MvPolynomial.monomial (a + b) (c * g.coeff b) := by
    conv_lhs => rw [g.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul]
  rw [h1]
  refine (l1Norm_sum_le g.support _).trans (le_of_eq ?_)
  change ∑ b ∈ g.support, l1Norm (MvPolynomial.monomial (a + b) (c * g.coeff b)) =
    c.natAbs * ∑ b ∈ g.support, (g.coeff b).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [l1Norm_monomial, Int.natAbs_mul]

private theorem l1Norm_mul_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f * g) ≤ l1Norm f * l1Norm g := by
  classical
  have h1 : f * g = ∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) * g := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.sum_mul]
  rw [h1]
  calc l1Norm (∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) * g)
      ≤ ∑ a ∈ f.support, l1Norm (MvPolynomial.monomial a (f.coeff a) * g) := l1Norm_sum_le _ _
    _ ≤ ∑ a ∈ f.support, (f.coeff a).natAbs * l1Norm g :=
        Finset.sum_le_sum fun a _ => l1Norm_monomial_mul_le a (f.coeff a) g
    _ = l1Norm f * l1Norm g := by rw [← Finset.sum_mul]; rfl

private theorem l1Norm_pow_le {k : Nat} (f : MvPolynomial (Fin k) ℤ) :
    ∀ n : Nat, l1Norm (f ^ n) ≤ (l1Norm f) ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    have : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
    rw [this, l1Norm_C]
    rfl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le (f ^ n) f).trans (Nat.mul_le_mul_right _ (l1Norm_pow_le f n))

private theorem l1Norm_prod_X_pow {k : Nat} (exps : List Nat) :
    l1Norm (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 := by
  have hprod : ∀ (S : Finset (Fin k)),
      l1Norm (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      have : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
      rw [this, l1Norm_C]
      rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hX : l1Norm ((MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ^ (getNatD exps a.val)) ≤ 1 := by
        have := l1Norm_pow_le (MvPolynomial.X a : MvPolynomial (Fin k) ℤ) (getNatD exps a.val)
        rw [l1Norm_X, one_pow] at this
        exact this
      have hmul : l1Norm ((MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ^ (getNatD exps a.val)) *
          l1Norm (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 :=
        (Nat.mul_le_mul hX ih).trans (by decide)
      exact (l1Norm_mul_le _ _).trans hmul
  exact hprod Finset.univ

private theorem sparseMajAux_eq : ∀ (ts : List (Int × List Nat)) (acc : Nat),
    sparseMajAux ts acc = acc + sparseMajAux ts 0
  | [], acc => by simp [sparseMajAux]
  | (c, _) :: ts, acc => by
    simp only [sparseMajAux, nat_add_rfl, zero_add]
    rw [sparseMajAux_eq ts (acc + c.natAbs), sparseMajAux_eq ts c.natAbs]
    omega

private theorem l1Norm_sparseToMvPoly (k : Nat) :
    ∀ (ts : List (Int × List Nat)), l1Norm (sparseToMvPoly k ts) ≤ sparseMajAux ts 0
  | [] => by simp [sparseToMvPoly, sparseMajAux, l1Norm_zero]
  | (c, exps) :: ts => by
    simp only [sparseToMvPoly, sparseMajAux, nat_add_rfl, zero_add]
    rw [sparseMajAux_eq ts c.natAbs]
    have hterm : l1Norm (MvPolynomial.C c * ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^
        (getNatD exps i.val)) ≤ c.natAbs := by
      have h1 := l1Norm_mul_le (MvPolynomial.C c)
        (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val))
      rw [l1Norm_C] at h1
      exact h1.trans ((Nat.mul_le_mul_left _ (l1Norm_prod_X_pow exps)).trans (by rw [Nat.mul_one]))
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add hterm (l1Norm_sparseToMvPoly k ts))

/-- **Exact `L_1`-norm majorant soundness (`l1Norm_le_evalMaj`):**
for any `PolyExpr` `e` and any variable count `k`, `l1Norm (toMvPoly k e) ≤ evalMaj e`. -/
theorem l1Norm_le_evalMaj (k : Nat) : ∀ (e : PolyExpr), l1Norm (toMvPoly k e) ≤ evalMaj e
  | .const c => by rw [toMvPoly, evalMaj, l1Norm_C]
  | .var idx => by
    simp only [toMvPoly, evalMaj]
    split_ifs
    · rw [l1Norm_X]
    · rw [l1Norm_zero]; omega
  | .neg e => by
    simp only [toMvPoly, evalMaj, l1Norm_neg]
    exact l1Norm_le_evalMaj k e
  | .add e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_add_rfl]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .sub e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_add_rfl]
    exact (l1Norm_sub_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .mul e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_mul_rfl]
    exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .pow e n => by
    simp only [toMvPoly, evalMaj, nat_pow_rfl]
    exact (l1Norm_pow_le _ n).trans (Nat.pow_le_pow_left (l1Norm_le_evalMaj k e) n)
  | .sparse ts => l1Norm_sparseToMvPoly k ts

/-! ## Partial Degree Bounds `HasDegBounds` -/

/-- Partial degree bound predicate: `dims` has length `k` and every monomial in `f` has `m i ≤ dims[i]`. -/
def HasDegBounds (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) : Prop :=
  dims.length = k ∧ ∀ m ∈ f.support, ∀ i : Fin k, m i ≤ getNatD dims i.val

private theorem zerosN_length : ∀ k : Nat, (zerosN k).length = k
  | 0 => rfl
  | Nat.succ k => by simp [zerosN, zerosN_length k]

private theorem getNatD_zerosN : ∀ (k i : Nat), getNatD (zerosN k) i = 0
  | 0, _ => rfl
  | Nat.succ _, 0 => rfl
  | Nat.succ k, Nat.succ i => getNatD_zerosN k i

private theorem unitDeg_length : ∀ (k idx : Nat), (unitDeg k idx).length = k
  | 0, _ => rfl
  | Nat.succ k, 0 => by simp [unitDeg, zerosN_length]
  | Nat.succ k, Nat.succ i => by simp [unitDeg, unitDeg_length k i]

private theorem getNatD_unitDeg_self : ∀ (k idx : Nat), idx < k → getNatD (unitDeg k idx) idx = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | Nat.succ _, 0, _ => rfl
  | Nat.succ k, Nat.succ i, h => getNatD_unitDeg_self k i (Nat.lt_of_succ_lt_succ h)

private theorem vecMax_length : ∀ (xs ys : List Nat), xs.length = ys.length →
    (vecMax xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [vecMax, vecMax_length xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem getNatD_vecMax : ∀ (xs ys : List Nat) (i : Nat),
    xs.length = ys.length → getNatD (vecMax xs ys) i = max (getNatD xs i) (getNatD ys i)
  | [], [], _, _ => by simp [vecMax, getNatD]
  | x :: _, y :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, Nat.succ i, h => getNatD_vecMax xs ys i (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem vecAdd_length : ∀ (xs ys : List Nat), xs.length = ys.length →
    (vecAdd xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [vecAdd, vecAdd_length xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem getNatD_vecAdd : ∀ (xs ys : List Nat) (i : Nat),
    xs.length = ys.length → getNatD (vecAdd xs ys) i = getNatD xs i + getNatD ys i
  | [], [], _, _ => by simp [vecAdd, getNatD]
  | x :: _, y :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, Nat.succ i, h => getNatD_vecAdd xs ys i (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem vecScale_length (n : Nat) : ∀ (xs : List Nat), (vecScale n xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [vecScale, vecScale_length n xs]

private theorem getNatD_vecScale (n : Nat) : ∀ (xs : List Nat) (i : Nat),
    getNatD (vecScale n xs) i = n * getNatD xs i
  | [], _ => by simp [vecScale, getNatD]
  | _ :: _, 0 => rfl
  | _ :: xs, Nat.succ i => getNatD_vecScale n xs i

private theorem padExps_length : ∀ (k : Nat) (exps : List Nat), (padExps k exps).length = k
  | 0, _ => rfl
  | Nat.succ k, [] => by simp [padExps, padExps_length k []]
  | Nat.succ k, _ :: es => by simp [padExps, padExps_length k es]

private theorem getNatD_padExps : ∀ (k : Nat) (exps : List Nat) (i : Nat),
    i < k → getNatD (padExps k exps) i = getNatD exps i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | Nat.succ _, [], 0, _ => rfl
  | Nat.succ _, _ :: _, 0, _ => rfl
  | Nat.succ k, [], Nat.succ i, h => by
    simp only [padExps, getNatD]
    rw [getNatD_padExps k [] i (Nat.lt_of_succ_lt_succ h)]
    rfl
  | Nat.succ k, _ :: es, Nat.succ i, h => by
    simp only [padExps, getNatD]
    exact getNatD_padExps k es i (Nat.lt_of_succ_lt_succ h)

private theorem sparseDegBounds_length (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat),
      acc.length = k → (sparseDegBounds k ts acc).length = k
  | [], acc, h => h
  | (_, exps) :: ts, acc, h =>
    sparseDegBounds_length k ts (vecMax acc (padExps k exps))
      (by rw [vecMax_length acc (padExps k exps) (by rw [h, padExps_length]), h])

theorem degBounds_length (k : Nat) : ∀ (e : PolyExpr), (degBounds k e).length = k
  | .const _ => zerosN_length k
  | .var idx => unitDeg_length k idx
  | .neg e => degBounds_length k e
  | .add e1 e2 => by
    simp only [degBounds]
    rw [vecMax_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .sub e1 e2 => by
    simp only [degBounds]
    rw [vecMax_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .mul e1 e2 => by
    simp only [degBounds]
    rw [vecAdd_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .pow e n => by
    simp only [degBounds, vecScale_length, degBounds_length]
  | .sparse ts => sparseDegBounds_length k ts (zerosN k) (zerosN_length k)

private theorem hasDegBounds_mono {k : Nat} {d1 d2 : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d1 f) (hlen : d2.length = k)
    (hle : ∀ i : Fin k, getNatD d1 i.val ≤ getNatD d2 i.val) :
    HasDegBounds k d2 f :=
  ⟨hlen, fun m hm i => (hf.2 m hm i).trans (hle i)⟩

private theorem hasDegBounds_add {k : Nat} {d : List Nat} {f g : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d f) (hg : HasDegBounds k d g) : HasDegBounds k d (f + g) := by
  refine ⟨hf.1, fun m hm i => ?_⟩
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf.2 m h i
  · exact hg.2 m h i

private theorem hasDegBounds_mul {k : Nat} {d1 d2 : List Nat} {f g : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d1 f) (hg : HasDegBounds k d2 g) :
    HasDegBounds k (vecAdd d1 d2) (f * g) := by
  have hlen : d1.length = d2.length := by rw [hf.1, hg.1]
  refine ⟨by rw [vecAdd_length d1 d2 hlen, hf.1], fun m hm i => ?_⟩
  have hmem := MvPolynomial.support_mul f g hm
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  rw [Finsupp.add_apply, getNatD_vecAdd d1 d2 i.val hlen]
  exact Nat.add_le_add (hf.2 a ha i) (hg.2 b hb i)

private theorem eq_zero_of_mem_support_C {k : Nat} {c : ℤ} {m : Fin k →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C c : MvPolynomial (Fin k) ℤ).support) : m = 0 := by
  by_cases hc : c = 0
  · subst hc; simp at hm
  · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm
    exact hm

private theorem hasDegBounds_pow {k : Nat} {d : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d f) : ∀ n : Nat, HasDegBounds k (vecScale n d) (f ^ n)
  | 0 => by
    refine ⟨by rw [vecScale_length, hf.1], fun m hm i => ?_⟩
    have h1 : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
    rw [pow_zero, h1] at hm
    have hm0 : m = 0 := eq_zero_of_mem_support_C hm
    subst hm0
    simp
  | n + 1 => by
    rw [pow_succ]
    have hmul := hasDegBounds_mul (hasDegBounds_pow hf n) hf
    refine hasDegBounds_mono hmul (by rw [vecScale_length, hf.1]) fun i => ?_
    rw [getNatD_vecAdd _ _ _ (by rw [vecScale_length]), getNatD_vecScale, getNatD_vecScale]
    ring_nf
    exact le_rfl

private theorem getNatD_sparseDegBounds_ge_acc (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat), acc.length = k →
      ∀ i : Fin k, getNatD acc i.val ≤ getNatD (sparseDegBounds k ts acc) i.val
  | [], acc, _, _ => le_rfl
  | (_, exps) :: ts, acc, hlen, i => by
    have hlen' : (vecMax acc (padExps k exps)).length = k := by
      rw [vecMax_length acc (padExps k exps) (by rw [hlen, padExps_length]), hlen]
    have h1 : getNatD acc i.val ≤ getNatD (vecMax acc (padExps k exps)) i.val := by
      rw [getNatD_vecMax acc (padExps k exps) i.val (by rw [hlen, padExps_length])]
      exact le_max_left _ _
    exact h1.trans (getNatD_sparseDegBounds_ge_acc k ts _ hlen' i)

private theorem prod_monomial_one {k : Nat} (S : Finset (Fin k)) (e : Fin k → ℕ) :
    (∏ i ∈ S, (MvPolynomial.monomial (Finsupp.single i (e i)) (1 : ℤ))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i (e i)) (1 : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, one_mul]

private theorem prod_X_pow_eq_monomial {k : Nat} (exps : List Nat) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k => getNatD exps i.val) 1 := by
  have h1 : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) =
      ∏ i : Fin k, MvPolynomial.monomial (Finsupp.single i (getNatD exps i.val)) (1 : ℤ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [h1, prod_monomial_one]
  have hm : (∑ i : Fin k, Finsupp.single i (getNatD exps i.val)) =
      Finsupp.equivFunOnFinite.symm fun i : Fin k => getNatD exps i.val := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hm]

private theorem hasDegBounds_sparse_acc (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat), acc.length = k →
      HasDegBounds k (sparseDegBounds k ts acc) (sparseToMvPoly k ts)
  | [], acc, hlen => ⟨hlen, fun m hm => by simp [sparseToMvPoly] at hm⟩
  | (c, exps) :: ts, acc, hlen => by
    simp only [sparseDegBounds, sparseToMvPoly]
    set acc' := vecMax acc (padExps k exps)
    have hlen' : acc'.length = k := by
      rw [vecMax_length acc (padExps k exps) (by rw [hlen, padExps_length]), hlen]
    have hrest := hasDegBounds_sparse_acc k ts acc' hlen'
    have hterm : HasDegBounds k (sparseDegBounds k ts acc')
        (MvPolynomial.C c * ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^
          (getNatD exps i.val)) := by
      rw [prod_X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      refine ⟨sparseDegBounds_length k ts acc' hlen', fun m hm i => ?_⟩
      have hmEq : m = Finsupp.equivFunOnFinite.symm fun j : Fin k => getNatD exps j.val :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hmEq
      change getNatD exps i.val ≤ getNatD (sparseDegBounds k ts acc') i.val
      have hpad : getNatD exps i.val ≤ getNatD acc' i.val := by
        rw [getNatD_vecMax acc (padExps k exps) i.val (by rw [hlen, padExps_length]),
            getNatD_padExps k exps i.val i.isLt]
        exact le_max_right _ _
      exact hpad.trans (getNatD_sparseDegBounds_ge_acc k ts acc' hlen' i)
    exact hasDegBounds_add hterm hrest

/-- **Syntactic partial degree bound soundness (`hasDegBounds_degBounds`):**
every monomial in `toMvPoly k e` is coordinatewise bounded by `degBounds k e`. -/
theorem hasDegBounds_degBounds (k : Nat) :
    ∀ (e : PolyExpr), HasDegBounds k (degBounds k e) (toMvPoly k e)
  | .const c => by
    refine ⟨zerosN_length k, fun m hm i => ?_⟩
    have hm0 : m = 0 := eq_zero_of_mem_support_C hm
    subst hm0
    simp
  | .var idx => by
    refine ⟨unitDeg_length k idx, fun m hm i => ?_⟩
    simp only [toMvPoly] at hm
    split_ifs at hm with hlt
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst hm
      by_cases hi : i.val = idx
      · have hieq : i = ⟨idx, hlt⟩ := Fin.ext hi
        subst hieq
        simp only [Finsupp.single_eq_same, degBounds]
        rw [getNatD_unitDeg_self k idx hlt]
      · have hine : i ≠ (⟨idx, hlt⟩ : Fin k) := fun h => hi (congrArg Fin.val h)
        rw [Finsupp.single_eq_of_ne hine]
        exact Nat.zero_le _
    · simp at hm
  | .neg e => by
    obtain ⟨hlen, hbd⟩ := hasDegBounds_degBounds k e
    refine ⟨hlen, fun m hm i => ?_⟩
    rw [toMvPoly, MvPolynomial.support_neg] at hm
    exact hbd m hm i
  | .add e1 e2 => by
    have h1 := hasDegBounds_degBounds k e1
    have h2 := hasDegBounds_degBounds k e2
    have heq : (degBounds k e1).length = (degBounds k e2).length := by rw [h1.1, h2.1]
    have hlen : (vecMax (degBounds k e1) (degBounds k e2)).length = k := by
      rw [vecMax_length _ _ heq, h1.1]
    simp only [degBounds, toMvPoly]
    exact hasDegBounds_add
      (hasDegBounds_mono h1 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_left _ _)
      (hasDegBounds_mono h2 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_right _ _)
  | .sub e1 e2 => by
    have h1 := hasDegBounds_degBounds k e1
    have h2 := hasDegBounds_degBounds k e2
    have heq : (degBounds k e1).length = (degBounds k e2).length := by rw [h1.1, h2.1]
    have hlen : (vecMax (degBounds k e1) (degBounds k e2)).length = k := by
      rw [vecMax_length _ _ heq, h1.1]
    have hneg2 : HasDegBounds k (degBounds k e2) (-toMvPoly k e2) :=
      ⟨h2.1, fun m hm i => by rw [MvPolynomial.support_neg] at hm; exact h2.2 m hm i⟩
    simp only [degBounds, toMvPoly]
    rw [sub_eq_add_neg]
    exact hasDegBounds_add
      (hasDegBounds_mono h1 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_left _ _)
      (hasDegBounds_mono hneg2 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_right _ _)
  | .mul e1 e2 => hasDegBounds_mul (hasDegBounds_degBounds k e1) (hasDegBounds_degBounds k e2)
  | .pow e n => hasDegBounds_pow (hasDegBounds_degBounds k e) n
  | .sparse ts => hasDegBounds_sparse_acc k ts (zerosN k) (zerosN_length k)

/-! ## Mixed-Radix Kronecker Slot Injection & Packing Evaluation -/

/-- Slot index `∑_{i < k} m i * stride_i` of multi-index `m : Fin k →₀ ℕ`. -/
def slotOf {k : Nat} (dims : List Nat) (m : Fin k →₀ ℕ) : Nat :=
  ∑ i : Fin k, m i * getNatD (mkStrides dims) i.val

private theorem mkStridesAux_scale (s : Nat) :
    ∀ (ds : List Nat) (i : Nat), getNatD (mkStridesAux s ds) i = s * getNatD (mkStrides ds) i
  | [], _ => by simp [mkStrides, mkStridesAux, getNatD]
  | _ :: _, 0 => by simp [mkStrides, mkStridesAux, getNatD]
  | d :: ds, Nat.succ i => by
    simp only [mkStrides, mkStridesAux, getNatD, nat_mul_rfl, nat_add_rfl]
    rw [mkStridesAux_scale (s * (d + 1)) ds i, mkStridesAux_scale (1 * (d + 1)) ds i]
    ring

private theorem prodDims_pos : ∀ dims : List Nat, 0 < prodDims dims
  | [] => by simp [prodDims]
  | d :: ds => by
    simp only [prodDims, nat_mul_rfl, nat_add_rfl]
    exact Nat.mul_pos (Nat.succ_pos d) (prodDims_pos ds)

private theorem slotOf_cons {k : Nat} (d : Nat) (ds : List Nat) (m : Fin (k + 1) →₀ ℕ) :
    slotOf (d :: ds) m = m 0 + (d + 1) * slotOf ds (Finsupp.equivFunOnFinite.symm (fun i : Fin k => m i.succ)) := by
  unfold slotOf
  rw [Fin.sum_univ_succ]
  simp only [mkStrides, mkStridesAux, Fin.val_zero, Fin.val_succ, getNatD, mul_one,
    nat_mul_rfl, nat_add_rfl, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change m i.succ * getNatD (mkStridesAux (d + 1) ds) i.val =
    (d + 1) * (m i.succ * getNatD (mkStrides ds) i.val)
  rw [mkStridesAux_scale (d + 1) ds i.val]
  ring

private theorem slotOf_lt_and_inj : ∀ (k : Nat) (dims : List Nat), dims.length = k →
    (∀ m : Fin k →₀ ℕ, (∀ i : Fin k, m i ≤ getNatD dims i.val) → slotOf dims m < prodDims dims) ∧
    (∀ m1 m2 : Fin k →₀ ℕ, (∀ i : Fin k, m1 i ≤ getNatD dims i.val) →
      (∀ i : Fin k, m2 i ≤ getNatD dims i.val) → slotOf dims m1 = slotOf dims m2 → m1 = m2)
  | 0, [], _ =>
    ⟨fun _ _ => by simp [slotOf, prodDims], fun m1 m2 _ _ _ => by ext i; exact i.elim0⟩
  | Nat.succ k, d :: ds, hlen => by
    have hlen' : ds.length = k := by simpa using hlen
    obtain ⟨ihlt, ihinj⟩ := slotOf_lt_and_inj k ds hlen'
    constructor
    · intro m hm
      rw [slotOf_cons, prodDims, nat_mul_rfl, nat_add_rfl]
      set m' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.succ
      have hm0 : m 0 < d + 1 := Nat.lt_succ_of_le (hm 0)
      have hm' : slotOf ds m' < prodDims ds :=
        ihlt m' fun i => by simpa [m', getNatD] using hm i.succ
      have hle : (d + 1) * (slotOf ds m' + 1) ≤ (d + 1) * prodDims ds :=
        Nat.mul_le_mul_left (d + 1) hm'
      rw [mul_add, mul_one] at hle
      omega
    · intro m1 m2 hm1 hm2 heq
      rw [slotOf_cons, slotOf_cons] at heq
      set m1' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m1 i.succ
      set m2' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m2 i.succ
      have h10 : m1 0 < d + 1 := Nat.lt_succ_of_le (hm1 0)
      have h20 : m2 0 < d + 1 := Nat.lt_succ_of_le (hm2 0)
      have hmod := congrArg (· % (d + 1)) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h20] at hmod
      have hdiv := congrArg (· / (d + 1)) heq
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.add_mul_div_left _ _ (Nat.succ_pos d),
          Nat.div_eq_of_lt h10, Nat.div_eq_of_lt h20, zero_add, zero_add] at hdiv
      have hm'eq : m1' = m2' := ihinj m1' m2'
        (fun i => by simpa [m1', getNatD] using hm1 i.succ)
        (fun i => by simpa [m2', getNatD] using hm2 i.succ) hdiv
      ext i
      refine Fin.cases hmod (fun j => ?_) i
      have := congrArg (fun f : Fin k →₀ ℕ => f j) hm'eq
      simpa [m1', m2'] using this
  | 0, _ :: _, hlen => by simp at hlen
  | Nat.succ _, [], hlen => by simp at hlen

/-- The Kronecker coefficient vector of length `prodDims dims` for `f : MvPolynomial (Fin k) ℤ`. -/
noncomputable def kronList (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) : List ℤ :=
  List.ofFn fun n : Fin (prodDims dims) =>
    ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m

private theorem kronList_length (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) :
    (kronList k dims f).length = prodDims dims :=
  List.length_ofFn

private theorem kronList_get_of_mem {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {m : Fin k →₀ ℕ} (hm : m ∈ f.support) :
    ∃ (n : Fin (prodDims dims)), n.val = slotOf dims m ∧ (kronList k dims f)[n.val]'(by rw [kronList_length]; exact n.isLt) = f.coeff m := by
  obtain ⟨hlt, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
  have hnlt : slotOf dims m < prodDims dims := hlt m (hbd.2 m hm)
  refine ⟨⟨slotOf dims m, hnlt⟩, rfl, ?_⟩
  simp only [kronList, List.getElem_ofFn]
  rw [Finset.sum_eq_single m]
  · intro m' hm' hne
    rw [Finset.mem_filter] at hm'
    exact absurd (hinj m' m (hbd.2 m' hm'.1) (hbd.2 m hm) hm'.2) hne
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm, rfl⟩) (by simpa using hnot)

private theorem kronList_mem_cases {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {c : ℤ} (hc : c ∈ kronList k dims f) :
    c = 0 ∨ ∃ m ∈ f.support, c = f.coeff m := by
  obtain ⟨_, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
  rw [kronList, List.mem_ofFn] at hc
  obtain ⟨n, rfl⟩ := hc
  by_cases hne : (f.support.filter (fun m => slotOf dims m = n.val)).Nonempty
  · obtain ⟨m, hm⟩ := hne
    rw [Finset.mem_filter] at hm
    right
    refine ⟨m, hm.1, ?_⟩
    rw [Finset.sum_eq_single m]
    · intro m' hm' hneq
      rw [Finset.mem_filter] at hm'
      exact absurd (hinj m' m (hbd.2 m' hm'.1) (hbd.2 m hm.1) (hm'.2.trans hm.2.symm)) hneq
    · intro hnot; exact absurd (Finset.mem_filter.mpr hm) hnot
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private theorem kronList_abs_le {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {c : ℤ} (hc : c ∈ kronList k dims f) :
    |c| ≤ (l1Norm f : ℤ) := by
  rcases kronList_mem_cases hbd hc with rfl | ⟨m, _, rfl⟩
  · simp
  · exact coeff_abs_le_l1Norm f m

/-- Evaluate `f : MvPolynomial (Fin k) ℤ` at the Kronecker point `x_i = 2^{B * strides[i]}`. -/
private theorem ieval_kronList {k B : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) :
    ieval ((2 : ℤ) ^ B) (kronList k dims f) =
      MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD (mkStrides dims) i.val)) f := by
  obtain ⟨hlt, _⟩ := slotOf_lt_and_inj k dims hbd.1
  rw [ieval_eq_sum]
  have h1 : ∑ j : Fin (kronList k dims f).length, (kronList k dims f)[j] * ((2 : ℤ) ^ B) ^ j.val =
      ∑ n : Fin (prodDims dims),
        (∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val := by
    refine Finset.sum_bij (fun j _ => ⟨j.val, by rw [← kronList_length k dims f]; exact j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun n _ => ⟨⟨n.val, by rw [kronList_length]; exact n.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)
    have hget : (kronList k dims f)[j] =
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = j.val), f.coeff m := by
      change (List.ofFn fun n : Fin (prodDims dims) =>
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m)[j.val]'(by
          rw [List.length_ofFn, ← kronList_length k dims f]; exact j.isLt) = _
      rw [List.getElem_ofFn]
    rw [hget]
  rw [h1]
  have h2 : ∑ n : Fin (prodDims dims),
        (∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val =
      ∑ n : Fin (prodDims dims),
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  rw [h2]
  let slotFin : (Fin k →₀ ℕ) → Fin (prodDims dims) :=
    fun m => if h : slotOf dims m < prodDims dims then ⟨slotOf dims m, h⟩ else ⟨0, prodDims_pos dims⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := f.support) (t := (Finset.univ : Finset (Fin (prodDims dims))))
    (g := slotFin)
    (fun _ _ => Finset.mem_univ _)
    (fun m => f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m))
  have hfib' : ∑ n : Fin (prodDims dims),
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) =
      ∑ m ∈ f.support, f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hslot⟩
      refine ⟨hm, Fin.ext ?_⟩
      simp [slotFin, hslot]
    · rintro ⟨hm, heq⟩
      refine ⟨hm, ?_⟩
      have hv := congrArg Fin.val heq
      simpa [slotFin, hlt m (hbd.2 m hm)] using hv
  rw [hfib', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eq_intCast, Int.cast_id]
  congr 1
  unfold slotOf
  rw [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul]
  congr 1
  ring

/-- Bridge: `dotSlot exps strides = ∑ i : Fin k, getNatD exps i * getNatD strides i` when `exps.length ≤ k`. -/
private theorem dotSlot_eq_sum : ∀ (k : Nat) (exps strides : List Nat),
    exps.length ≤ k →
    dotSlot exps strides = ∑ i : Fin k, getNatD exps i.val * getNatD strides i.val
  | 0, [], _, _ => by simp [dotSlot]
  | 0, _ :: _, _, h => by simp at h
  | Nat.succ k, [], strides, _ => by
    simp only [dotSlot, getNatD, zero_mul, Finset.sum_const_zero]
  | Nat.succ k, e :: es, [], _ => by
    simp only [dotSlot, getNatD, mul_zero, Finset.sum_const_zero]
  | Nat.succ k, e :: es, s :: ss, h => by
    simp only [dotSlot, nat_add_rfl, nat_mul_rfl]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, getNatD]
    rw [dotSlot_eq_sum k es ss (by simpa using h)]

private theorem evalSparseKronAux_eq (k B : Nat) (strides : List Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : Int),
      sparseInRange k ts = true →
      evalSparseKronAux B strides ts acc =
        acc + MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD strides i.val))
          (sparseToMvPoly k ts)
  | [], acc, _ => by simp [evalSparseKronAux, sparseToMvPoly]
  | (c, exps) :: ts, acc, hrange => by
    simp only [sparseInRange, band_eq_true, Nat.ble_eq] at hrange
    simp only [evalSparseKronAux, sparseToMvPoly, int_add_rfl, nat_mul_rfl, map_add, map_mul,
      eq_intCast, map_prod, map_pow, MvPolynomial.aeval_X]
    rw [evalSparseKronAux_eq k B strides ts _ hrange.2, intShiftLeft_eq,
        dotSlot_eq_sum k exps strides hrange.1]
    have hpow : (2 : ℤ) ^ (B * ∑ i : Fin k, getNatD exps i.val * getNatD strides i.val) =
        ∏ i : Fin k, ((2 : ℤ) ^ (B * getNatD strides i.val)) ^ getNatD exps i.val := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow, map_intCast, Int.cast_id]
    ring

/-- **Exact bridge between GMP kernel evaluator `evalKronInt` and `MvPolynomial.aeval`:**
whenever `varsInRange k e = true`, `evalKronInt B strides e` equals
`MvPolynomial.aeval (fun i => 2^(B * strides[i])) (toMvPoly k e)`. -/
theorem evalKronInt_eq_aeval (k B : Nat) (strides : List Nat) :
    ∀ (e : PolyExpr), varsInRange k e = true →
      evalKronInt B strides e =
        MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD strides i.val)) (toMvPoly k e)
  | .const c, _ => by simp [evalKronInt, toMvPoly]
  | .var idx, h => by
    simp only [varsInRange, Nat.blt_eq] at h
    simp only [evalKronInt, toMvPoly, h, dite_true, MvPolynomial.aeval_X,
      nat_shiftLeft_rfl, nat_mul_rfl, one_mul, Int.ofNat_eq_natCast]
    push_cast
    rfl
  | .neg e, h => by
    simp only [evalKronInt, toMvPoly, int_neg_rfl, map_neg]
    rw [evalKronInt_eq_aeval k B strides e h]
  | .add e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_add_rfl, map_add]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .sub e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_sub_rfl, map_sub]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .mul e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_mul_rfl, map_mul]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .pow e n, h => by
    simp only [evalKronInt, toMvPoly, intPowFast_eq, map_pow]
    rw [evalKronInt_eq_aeval k B strides e h]
  | .sparse ts, h => by
    simpa [evalKronInt, toMvPoly] using evalSparseKronAux_eq k B strides ts 0 h

/-! ## Headline Soundness Theorems for Part (b) -/

/-- **Formal Multivariate Polynomial Identity Soundness (`checkPolyEqKron_sound_poly`):**
if `checkPolyEqKron k B p q = true`, then `toMvPoly k p = toMvPoly k q` in `MvPolynomial (Fin k) ℤ`. -/
theorem checkPolyEqKron_sound_poly {k B : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKron k B p q = true) :
    toMvPoly k p = toMvPoly k q := by
  simp only [checkPolyEqKron, band_eq_true, Nat.blt_eq, intBeq_iff,
    nat_mul_rfl, nat_add_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hp, hq, hmaj, heval⟩ := hok
  set dims := vecMax (degBounds k p) (degBounds k q)
  have hdp := hasDegBounds_degBounds k p
  have hdq := hasDegBounds_degBounds k q
  have hlenEq : (degBounds k p).length = (degBounds k q).length := by rw [hdp.1, hdq.1]
  have hdimsLen : dims.length = k := by rw [vecMax_length _ _ hlenEq, hdp.1]
  have hbdp : HasDegBounds k dims (toMvPoly k p) :=
    hasDegBounds_mono hdp hdimsLen fun i => by rw [getNatD_vecMax _ _ _ hlenEq]; exact le_max_left _ _
  have hbdq : HasDegBounds k dims (-toMvPoly k q) :=
    hasDegBounds_mono ⟨hdq.1, fun m hm i => by rw [MvPolynomial.support_neg] at hm; exact hdq.2 m hm i⟩
      hdimsLen fun i => by rw [getNatD_vecMax _ _ _ hlenEq]; exact le_max_right _ _
  have hbddiff : HasDegBounds k dims (toMvPoly k p - toMvPoly k q) := by
    rw [sub_eq_add_neg]; exact hasDegBounds_add hbdp hbdq
  have hieval0 : ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k p - toMvPoly k q)) = 0 := by
    rw [ieval_kronList hbddiff, map_sub, ← evalKronInt_eq_aeval k B (mkStrides dims) p hp,
        ← evalKronInt_eq_aeval k B (mkStrides dims) q hq, heval, sub_self]
  have hl1 : l1Norm (toMvPoly k p - toMvPoly k q) ≤ evalMaj p + evalMaj q :=
    (l1Norm_sub_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k p) (l1Norm_le_evalMaj k q))
  have hall0 : ∀ c ∈ kronList k dims (toMvPoly k p - toMvPoly k q), c = 0 := by
    refine eq_zero_of_ieval_zero (by positivity) _ hieval0 fun c hc => ?_
    have hc1 := kronList_abs_le hbddiff hc
    have hlt : (l1Norm (toMvPoly k p - toMvPoly k q) : ℤ) < (2 : ℤ) ^ B := by
      have : l1Norm (toMvPoly k p - toMvPoly k q) < 2 ^ B := by omega
      exact_mod_cast this
    linarith
  apply sub_eq_zero.mp
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ (toMvPoly k p - toMvPoly k q).support
  · obtain ⟨n, _, hnEq⟩ := kronList_get_of_mem hbddiff hm
    rw [← hnEq]
    exact hall0 _ (List.getElem_mem _)
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- **Pointwise Real Polynomial Identity Soundness (`checkPolyEqKron_sound`):**
if `checkPolyEqKron k B p q = true`, then `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`. -/
theorem checkPolyEqKron_sound {k B : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKron k B p q = true) (x : Fin k → ℝ) :
    evalReal k p x = evalReal k q x := by
  unfold evalReal
  rw [checkPolyEqKron_sound_poly hok]

/-- Automatic-`B` polynomial identity soundness (formal). -/
theorem checkPolyEqKronAuto_sound_poly {k : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKronAuto k p q = true) :
    toMvPoly k p = toMvPoly k q :=
  checkPolyEqKron_sound_poly hok

/-- Automatic-`B` polynomial identity soundness (over `ℝ`). -/
theorem checkPolyEqKronAuto_sound {k : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKronAuto k p q = true) (x : Fin k → ℝ) :
    evalReal k p x = evalReal k q x :=
  checkPolyEqKron_sound hok x

/-- **All-Coefficients-Nonneg Soundness (`checkNonnegKron_sound`):**
if `checkNonnegKron k B e = true`, then EVERY coefficient of `toMvPoly k e` is `≥ 0`. -/
theorem checkNonnegKron_sound {k B : Nat} {e : PolyExpr}
    (hok : checkNonnegKron k B e = true) (m : Fin k →₀ ℕ) :
    0 ≤ (toMvPoly k e).coeff m := by
  simp only [checkNonnegKron, band_eq_true, Nat.ble_eq, Nat.blt_eq,
    nat_mul_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hvars, hB, hmaj, htest⟩ := hok
  set dims := degBounds k e
  have hbd := hasDegBounds_degBounds k e
  cases hz : evalKronInt B (mkStrides dims) e with
  | negSucc _ => rw [hz] at htest; exact absurd htest Bool.false_ne_true
  | ofNat z =>
    rw [hz] at htest
    have hand : Nat.land z (topMask B (kronList k dims (toMvPoly k e)).length) = 0 := by
      rw [kronList_length]
      exact Nat.eq_of_beq_eq_true htest
    have hieval : (z : ℤ) = ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k e)) := by
      rw [ieval_kronList hbd, ← evalKronInt_eq_aeval k B (mkStrides dims) e hvars, hz]
      rfl
    have hallnn : ∀ c ∈ kronList k dims (toMvPoly k e), 0 ≤ c :=
      nonneg_of_digit_test hB (kronList k dims (toMvPoly k e)) hmaj
        (fun c hc => (kronList_abs_le hbd hc).trans (by exact_mod_cast l1Norm_le_evalMaj k e))
        hieval hand
    by_cases hm : m ∈ (toMvPoly k e).support
    · obtain ⟨n, _, hnEq⟩ := kronList_get_of_mem hbd hm
      rw [← hnEq]
      exact hallnn _ (List.getElem_mem _)
    · rw [MvPolynomial.notMem_support_iff.mp hm]

/-- **Evaluation Nonnegativity on `[0, ∞)^k` (`checkNonnegKron_eval_nonneg`):**
if `checkNonnegKron k B e = true` and `∀ i, 0 ≤ x i`, then `0 ≤ evalReal k e x`. -/
theorem checkNonnegKron_eval_nonneg {k B : Nat} {e : PolyExpr}
    (hok : checkNonnegKron k B e = true) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evalReal k e x := by
  rw [evalReal, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_nonneg fun m _ => ?_
  have hc : (0 : ℝ) ≤ (algebraMap ℤ ℝ ((toMvPoly k e).coeff m)) := by
    rw [eq_intCast]
    exact_mod_cast checkNonnegKron_sound hok m
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem checkNonnegKronAuto_sound {k : Nat} {e : PolyExpr}
    (hok : checkNonnegKronAuto k e = true) (m : Fin k →₀ ℕ) :
    0 ≤ (toMvPoly k e).coeff m :=
  checkNonnegKron_sound hok m

theorem checkNonnegKronAuto_eval_nonneg {k : Nat} {e : PolyExpr}
    (hok : checkNonnegKronAuto k e = true) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evalReal k e x :=
  checkNonnegKron_eval_nonneg hok hx

/-- **All-In-Box-Coefficients-Positive Soundness (`checkPosKron_sound`):**
if `checkPosKron k B e = true`, then every coefficient `(toMvPoly k e).coeff m` with
`∀ i, m i ≤ getNatD (degBounds k e) i` satisfies `1 ≤ (toMvPoly k e).coeff m`. -/
theorem checkPosKron_sound {k B : Nat} {e : PolyExpr}
    (hok : checkPosKron k B e = true) {m : Fin k →₀ ℕ}
    (hm : ∀ i : Fin k, m i ≤ getNatD (degBounds k e) i.val) :
    1 ≤ (toMvPoly k e).coeff m := by
  simp only [checkPosKron, band_eq_true, Nat.ble_eq, Nat.blt_eq,
    nat_mul_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hvars, hB, hmaj, htest⟩ := hok
  set dims := degBounds k e
  have hbd := hasDegBounds_degBounds k e
  cases hz : Int.sub (evalKronInt B (mkStrides dims) e) (Int.ofNat (onesMask B (prodDims dims))) with
  | negSucc _ => rw [hz] at htest; exact absurd htest Bool.false_ne_true
  | ofNat z =>
    rw [hz] at htest
    have hand : Nat.land z (topMask B (kronList k dims (toMvPoly k e)).length) = 0 := by
      rw [kronList_length]
      exact Nat.eq_of_beq_eq_true htest
    have hieval : ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k e)) -
        (onesMask B (kronList k dims (toMvPoly k e)).length : ℕ) = z := by
      rw [kronList_length, ieval_kronList hbd, ← evalKronInt_eq_aeval k B (mkStrides dims) e hvars]
      simpa [int_sub_rfl, Int.ofNat_eq_natCast] using hz
    have hallpos : ∀ c ∈ kronList k dims (toMvPoly k e), 1 ≤ c :=
      pos_of_digit_test hB (kronList k dims (toMvPoly k e)) hmaj
        (fun c hc => (kronList_abs_le hbd hc).trans (by exact_mod_cast l1Norm_le_evalMaj k e))
        hieval hand
    obtain ⟨hlt, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
    have hnlt : slotOf dims m < prodDims dims := hlt m hm
    have hentry : (kronList k dims (toMvPoly k e))[slotOf dims m]'(by rw [kronList_length]; exact hnlt) =
        (toMvPoly k e).coeff m := by
      simp only [kronList, List.getElem_ofFn]
      by_cases hms : m ∈ (toMvPoly k e).support
      · rw [Finset.sum_eq_single m]
        · intro m' hm' hne
          rw [Finset.mem_filter] at hm'
          exact absurd (hinj m' m (hbd.2 m' hm'.1) hm hm'.2) hne
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hms, rfl⟩) (by simpa using hnot)
      · rw [MvPolynomial.notMem_support_iff.mp hms]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [Finset.mem_filter] at hm'
        have heq := hinj m' m (hbd.2 m' hm'.1) hm hm'.2
        subst heq
        exact absurd hm'.1 hms
    rw [← hentry]
    exact hallpos _ (List.getElem_mem _)

theorem checkPosKronAuto_sound {k : Nat} {e : PolyExpr}
    (hok : checkPosKronAuto k e = true) {m : Fin k →₀ ℕ}
    (hm : ∀ i : Fin k, m i ≤ getNatD (degBounds k e) i.val) :
    1 ≤ (toMvPoly k e).coeff m :=
  checkPosKron_sound hok hm

end YuQ9.Cert


