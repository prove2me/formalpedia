-- Prove2me | Definitions.hex_b3.hex_b3.Def_YuQ9_Interior_SmoothBridgeEvalB
-- name    : YuQ9_Interior_SmoothBridgeEvalB
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T17:42:02.821669+00:00
-- url     : https://prove2.me/theorems/b3b30b00-50cc-587b-b911-d017b2b7b539
-- title:
--   Upstream lift: YuQ9.Interior.SmoothBridgeEval
-- statement:
--   Verbatim lift of the upstream file YuQ9.Interior.SmoothBridgeEval from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: One `exp_y` cut: `(wPos - wNeg) * exp(-g * y²)` with `g > 0`, `wPos ≥ 0`, `wNeg ≥ 0`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_26.hex_ff.Def_QStab_Stage2_Cont_Cert_Checker
import Definitions.hex_37.hex_4e.Def_QStab_Stage2_Cont_Defs
import Definitions.hex_26.hex_bf.Def_QStab_Stage2_PairExpr
import Definitions.hex_19.hex_a1.Def_YuHalf_Cert_Jet
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_5e.hex_f2.Def_YuQ9_Base97_SteinCertSound
import Definitions.hex_01.hex_a8.Def_YuQ9_Cert_LeafPolyBridgeEval
import Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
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
import Mathlib.Analysis.Calculus.MeanValue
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
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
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
# `YuQ9.Interior.SmoothBridgeEval`: Pure-`Init` Smooth (`low_beta`) Panel/Tail Bridge Evaluator

Pure Lean 4 computational kernel (`Init` + `Ball96` + `Ball96Ext` + `Part3DEval` + `Base97Eval` +
`Poly3DDefs` + `LeafPolyBridgeEval` ONLY — **ZERO Mathlib imports**) bridging smooth `low_beta`
dual certificates (`exp_y` + `erf_lin` + `ep3` + `lorenz` + `fourier` + `weven` + `Base97`) against
already-compiled `Slab{K:02d}LowBeta` Taylor-(5,9) `PanelCert3D` and `tail_spec` certificates!

Key features:
1. Reuses `LeafPolyBridgeEval` base dual polynomial accumulators (`eqExactPoly`, `rowExactPoly`,
   `fourierRowExactPoly`, `wevenExactPoly`, `checkBiMatch`, `checkUniMatch`, `checkRhcMatch`,
   `checkHingeList`, `specConstB`) verbatim.
2. Evaluates `exp_y` and `erf_lin` expectation RHS bounds via `YuQ9.Cert.Base97Eval.{expYUpperBall,
   expYLowerBall, erfLinErrBall}` and matched `erf` scale via `YuQ9.Cert.Base97Eval.betaStarBall`.
3. Verifies EVERY smooth `y`-panel `[ya, yb]` directly against the exact Hermite derivative
   recurrence (`order ≤ 10` for `exp(-g y²)` and `order ≤ 6, 10` for `erf(β y)`) + Lagrange
   remainder in `Ball96Ext` — zero extra per-panel witness data needed!
4. Verifies EVERY smooth tail `y ≥ K` directly against `tspec` (`exp(-g K²)`, `erfc(β₀ K)`,
   `erfc(β_* K)`) and contiguous panel coverage `0 = ya_0 ≤ yb_0 = ya_1 ≤ ... ≤ yb_{m-1} = K`.
5. Exports `IntLeaf` and `checkIntLeaf` unifying standard (`Poly3D`) and smooth (`LowBeta`)
   interior leaves inside `Part3DEval.RootGrid3D`.

Real-number soundness proofs live in `YuQ9/Interior/SmoothBridgeSound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.SmoothBridge

open YuHalf.Cert (B)
open YuQ9.Cert (QInt Box3D PartTree3D RootGrid3D qNorm qAdd qSub qMul qDiv qNeg
  qAddN qSubN qMulN qDivN intBle intBlt intBeq)
open YuQ9.Cert.Base97Eval (RatPair BoxParams SrcState)
open YuQ9.Cert.Poly3D (Poly3DSpec PanelCert3D RatQ)
open YuQ9.Cert.LeafPolyBridge

/-! ## 1. Data Structures for Smooth (`low_beta`) Leaves & Unified Interior Grid -/

/-- One `exp_y` cut: `(wPos - wNeg) * exp(-g * y²)` with `g > 0`, `wPos ≥ 0`, `wNeg ≥ 0`. -/
structure ExpYUse where
  g    : RatPair
  wPos : RatPair
  wNeg : RatPair
  deriving Repr

/-- One `erf_lin` cut: `(wPos - wNeg) * (a * erf(beta0 * y) - c * erf(betaStar * y))`
with `beta0 > 0`, `wPos ≥ 0`, `wNeg ≥ 0`. -/
structure ErfLinUse where
  beta0 : RatPair
  wPos  : RatPair
  wNeg  : RatPair
  deriving Repr

/-- Complete dual certificate payload for one smooth (`low_beta`) 3D leaf. -/
structure SmoothLeafData where
  base   : CertLeafData
  expY   : List ExpYUse := []
  erfLin : List ErfLinUse := []

/-- Unified leaf payload for interior `PartTree3D` / `RootGrid3D` covers supporting BOTH
standard (`Poly3D`) and smooth (`LowBeta`) leaves. -/
inductive IntLeaf where
  | exclNonFourier
  | exclFourier (exclIdx : Nat)
  | cert (shardIdx localIdx : Nat)
  | smooth (shardIdx localIdx : Nat)
  deriving Repr

/-! ## 2. Exact `RatQ` Predicates & Fixed-Size `Ball96` Vectors (`Vec6`, `Vec10`) -/

/-- Exact rational `q1 ≤ q2` on `Poly3D.RatQ` (checks positive denominators). -/
def ratQLe (q1 q2 : RatQ) : Bool :=
  YuQ9.Cert.qLe (ratQToQ q1) (ratQToQ q2)

/-- Exact rational `q1 = q2` on `Poly3D.RatQ` (checks positive denominators). -/
def ratQEq (q1 q2 : RatQ) : Bool :=
  YuQ9.Cert.qEq (ratQToQ q1) (ratQToQ q2)

/-- Convert `Poly3D.RatQ` to `Ball96` (requires `0 < q.den`). -/
def ratQToB (q : RatQ) : B :=
  bsel (Nat.blt 0 q.den) (B.ofRat q.num q.den) ⟨0, 0, false⟩

/-- 6-entry `Ball96` coefficient vector for degree `≤ 5` polynomials. -/
structure Vec6 where
  v0 : B
  v1 : B
  v2 : B
  v3 : B
  v4 : B
  v5 : B

/-- 10-entry `Ball96` coefficient vector for degree `≤ 9` polynomials. -/
structure Vec10 where
  v0 : B
  v1 : B
  v2 : B
  v3 : B
  v4 : B
  v5 : B
  v6 : B
  v7 : B
  v8 : B
  v9 : B

def Vec6.zero : Vec6 := ⟨B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩

def Vec10.zero : Vec10 :=
  ⟨B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero, B.zero⟩

def Vec6.addScaled (acc : Vec6) (w : B) (d : Vec6) : Vec6 :=
  ⟨B.add acc.v0 (B.mul w d.v0),
   B.add acc.v1 (B.mul w d.v1),
   B.add acc.v2 (B.mul w (B.mul (B.ofRat 1 2) d.v2)),
   B.add acc.v3 (B.mul w (B.mul (B.ofRat 1 6) d.v3)),
   B.add acc.v4 (B.mul w (B.mul (B.ofRat 1 24) d.v4)),
   B.add acc.v5 (B.mul w (B.mul (B.ofRat 1 120) d.v5))⟩

def Vec10.addScaled (acc : Vec10) (w : B) (d : Vec10) : Vec10 :=
  ⟨B.add acc.v0 (B.mul w d.v0),
   B.add acc.v1 (B.mul w d.v1),
   B.add acc.v2 (B.mul w (B.mul (B.ofRat 1 2) d.v2)),
   B.add acc.v3 (B.mul w (B.mul (B.ofRat 1 6) d.v3)),
   B.add acc.v4 (B.mul w (B.mul (B.ofRat 1 24) d.v4)),
   B.add acc.v5 (B.mul w (B.mul (B.ofRat 1 120) d.v5)),
   B.add acc.v6 (B.mul w (B.mul (B.ofRat 1 720) d.v6)),
   B.add acc.v7 (B.mul w (B.mul (B.ofRat 1 5040) d.v7)),
   B.add acc.v8 (B.mul w (B.mul (B.ofRat 1 40320) d.v8)),
   B.add acc.v9 (B.mul w (B.mul (B.ofRat 1 362880) d.v9))⟩

/-! ## 3. Exact Hermite Derivative Recurrence (`exp(-g z²)` and `erf(β z)`) in `Ball96` -/

/-- Straight-line Hermite derivatives `d^k/dz^k [exp(-g z²)]` for `k = 0..10`, returning `(d0..d9, d10)`. -/
def expDerivs10 (gB zB : B) : Vec10 × B :=
  let m2g := B.neg (B.scalePow2 gB 1)
  let d0 := B.exp (B.neg (B.mul gB (B.sq zB)))
  let d1 := B.mul (B.mul m2g zB) d0
  let d2 := B.mul m2g (B.add (B.mul zB d1) d0)
  let d3 := B.mul m2g (B.add (B.mul zB d2) (B.mul (B.ofInt 2) d1))
  let d4 := B.mul m2g (B.add (B.mul zB d3) (B.mul (B.ofInt 3) d2))
  let d5 := B.mul m2g (B.add (B.mul zB d4) (B.mul (B.ofInt 4) d3))
  let d6 := B.mul m2g (B.add (B.mul zB d5) (B.mul (B.ofInt 5) d4))
  let d7 := B.mul m2g (B.add (B.mul zB d6) (B.mul (B.ofInt 6) d5))
  let d8 := B.mul m2g (B.add (B.mul zB d7) (B.mul (B.ofInt 7) d6))
  let d9 := B.mul m2g (B.add (B.mul zB d8) (B.mul (B.ofInt 8) d7))
  let d10 := B.mul m2g (B.add (B.mul zB d9) (B.mul (B.ofInt 9) d8))
  (⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩, d10)

/-- Straight-line Hermite derivatives `d^k/dz^k [exp(-g z²)]` for `k = 0..5`, returning `(d0..d4, d5)`. -/
def expDerivs5 (gB zB : B) : B × B × B × B × B × B :=
  let m2g := B.neg (B.scalePow2 gB 1)
  let d0 := B.exp (B.neg (B.mul gB (B.sq zB)))
  let d1 := B.mul (B.mul m2g zB) d0
  let d2 := B.mul m2g (B.add (B.mul zB d1) d0)
  let d3 := B.mul m2g (B.add (B.mul zB d2) (B.mul (B.ofInt 2) d1))
  let d4 := B.mul m2g (B.add (B.mul zB d3) (B.mul (B.ofInt 3) d2))
  let d5 := B.mul m2g (B.add (B.mul zB d4) (B.mul (B.ofInt 4) d3))
  (d0, d1, d2, d3, d4, d5)

/-- Straight-line derivatives `d^k/dz^k [erf(β z)]` for `k = 0..6`, returning `(e0..e5, e6)`. -/
def erfDerivs6 (bB zB : B) : Vec6 × B :=
  let e0 := B.erf (B.mul bB zB)
  let sc := B.scalePow2 (B.mul bB B.invSqrtPiBall) 1
  let (d0, d1, d2, d3, d4, d5) := expDerivs5 (B.sq bB) zB
  (⟨e0, B.mul sc d0, B.mul sc d1, B.mul sc d2, B.mul sc d3, B.mul sc d4⟩, B.mul sc d5)

/-- Straight-line derivatives `d^k/dz^k [erf(β z)]` for `k = 0..10`, returning `(e0..e9, e10)`. -/
def erfDerivs10 (bB zB : B) : Vec10 × B :=
  let e0 := B.erf (B.mul bB zB)
  let sc := B.scalePow2 (B.mul bB B.invSqrtPiBall) 1
  let (ds, _) := expDerivs10 (B.sq bB) zB
  (⟨e0, B.mul sc ds.v0, B.mul sc ds.v1, B.mul sc ds.v2, B.mul sc ds.v3,
        B.mul sc ds.v4, B.mul sc ds.v5, B.mul sc ds.v6, B.mul sc ds.v7, B.mul sc ds.v8⟩,
   B.mul sc ds.v9)

/-! ## 4. Exact Polynomial Shift Around Midpoint `ym` (`P(ym + u)` from `P(y)`) -/

/-- Exact binomial shift of degree `≤ 5` polynomial `p(y) = ∑_{k=0}^5 p_k y^k` around `ym`:
returns `(α_0, ..., α_5)` such that `p(ym + u) = ∑_{j=0}^5 α_j u^j`. -/
def shiftPoly6 (p : Vec6) (ym : B) : Vec6 :=
  let y2 := B.sq ym
  let y3 := B.mul y2 ym
  let y4 := B.sq y2
  let y5 := B.mul y4 ym
  let a0 := B.add p.v0 (B.add (B.mul p.v1 ym) (B.add (B.mul p.v2 y2)
              (B.add (B.mul p.v3 y3) (B.add (B.mul p.v4 y4) (B.mul p.v5 y5)))))
  let a1 := B.add p.v1 (B.add (B.mul (B.ofInt 2) (B.mul p.v2 ym))
              (B.add (B.mul (B.ofInt 3) (B.mul p.v3 y2))
              (B.add (B.mul (B.ofInt 4) (B.mul p.v4 y3))
                     (B.mul (B.ofInt 5) (B.mul p.v5 y4)))))
  let a2 := B.add p.v2 (B.add (B.mul (B.ofInt 3) (B.mul p.v3 ym))
              (B.add (B.mul (B.ofInt 6) (B.mul p.v4 y2))
                     (B.mul (B.ofInt 10) (B.mul p.v5 y3))))
  let a3 := B.add p.v3 (B.add (B.mul (B.ofInt 4) (B.mul p.v4 ym))
                     (B.mul (B.ofInt 10) (B.mul p.v5 y2)))
  let a4 := B.add p.v4 (B.mul (B.ofInt 5) (B.mul p.v5 ym))
  let a5 := p.v5
  ⟨a0, a1, a2, a3, a4, a5⟩

/-- Exact binomial shift of degree `≤ 9` polynomial `p(y) = ∑_{k=1}^9 p_k y^k` (`p_0 = 0`) around `ym`:
returns `(γ_0, ..., γ_9)` such that `p(ym + u) = ∑_{j=0}^9 γ_j u^j`. -/
def shiftPoly10 (p : Vec10) (ym : B) : Vec10 :=
  let y2 := B.sq ym
  let y3 := B.mul y2 ym
  let y4 := B.sq y2
  let y5 := B.mul y4 ym
  let y6 := B.mul y4 y2
  let y7 := B.mul y6 ym
  let y8 := B.sq y4
  let y9 := B.mul y8 ym
  let g0 := B.add p.v0 (B.add (B.mul p.v1 ym) (B.add (B.mul p.v2 y2) (B.add (B.mul p.v3 y3)
            (B.add (B.mul p.v4 y4) (B.add (B.mul p.v5 y5) (B.add (B.mul p.v6 y6)
            (B.add (B.mul p.v7 y7) (B.add (B.mul p.v8 y8) (B.mul p.v9 y9)))))))))
  let g1 := B.add p.v1 (B.add (B.mul (B.ofInt 2) (B.mul p.v2 ym))
            (B.add (B.mul (B.ofInt 3) (B.mul p.v3 y2))
            (B.add (B.mul (B.ofInt 4) (B.mul p.v4 y3))
            (B.add (B.mul (B.ofInt 5) (B.mul p.v5 y4))
            (B.add (B.mul (B.ofInt 6) (B.mul p.v6 y5))
            (B.add (B.mul (B.ofInt 7) (B.mul p.v7 y6))
            (B.add (B.mul (B.ofInt 8) (B.mul p.v8 y7))
                   (B.mul (B.ofInt 9) (B.mul p.v9 y8)))))))))
  let g2 := B.add p.v2 (B.add (B.mul (B.ofInt 3) (B.mul p.v3 ym))
            (B.add (B.mul (B.ofInt 6) (B.mul p.v4 y2))
            (B.add (B.mul (B.ofInt 10) (B.mul p.v5 y3))
            (B.add (B.mul (B.ofInt 15) (B.mul p.v6 y4))
            (B.add (B.mul (B.ofInt 21) (B.mul p.v7 y5))
            (B.add (B.mul (B.ofInt 28) (B.mul p.v8 y6))
                   (B.mul (B.ofInt 36) (B.mul p.v9 y7))))))))
  let g3 := B.add p.v3 (B.add (B.mul (B.ofInt 4) (B.mul p.v4 ym))
            (B.add (B.mul (B.ofInt 10) (B.mul p.v5 y2))
            (B.add (B.mul (B.ofInt 20) (B.mul p.v6 y3))
            (B.add (B.mul (B.ofInt 35) (B.mul p.v7 y4))
            (B.add (B.mul (B.ofInt 56) (B.mul p.v8 y5))
                   (B.mul (B.ofInt 84) (B.mul p.v9 y6)))))))
  let g4 := B.add p.v4 (B.add (B.mul (B.ofInt 5) (B.mul p.v5 ym))
            (B.add (B.mul (B.ofInt 15) (B.mul p.v6 y2))
            (B.add (B.mul (B.ofInt 35) (B.mul p.v7 y3))
            (B.add (B.mul (B.ofInt 70) (B.mul p.v8 y4))
                   (B.mul (B.ofInt 126) (B.mul p.v9 y5))))))
  let g5 := B.add p.v5 (B.add (B.mul (B.ofInt 6) (B.mul p.v6 ym))
            (B.add (B.mul (B.ofInt 21) (B.mul p.v7 y2))
            (B.add (B.mul (B.ofInt 56) (B.mul p.v8 y3))
                   (B.mul (B.ofInt 126) (B.mul p.v9 y4)))))
  let g6 := B.add p.v6 (B.add (B.mul (B.ofInt 7) (B.mul p.v7 ym))
            (B.add (B.mul (B.ofInt 28) (B.mul p.v8 y2))
                   (B.mul (B.ofInt 84) (B.mul p.v9 y3))))
  let g7 := B.add p.v7 (B.add (B.mul (B.ofInt 8) (B.mul p.v8 ym))
                   (B.mul (B.ofInt 36) (B.mul p.v9 y2)))
  let g8 := B.add p.v8 (B.mul (B.ofInt 9) (B.mul p.v9 ym))
  let g9 := p.v9
  ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩

/-! ## 5. Expectation RHS Accumulators (`exp_y`, `erf_lin`) -/

/-- Accumulate certified `Ball96` expectation RHS upper bound for `exp_y` terms:
`∑ (wPos * ub - wNeg * lb)`. -/
def foldExpYRhs (bp : BoxParams) : List ExpYUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    let ok := band (YuQ9.Cert.Base97Eval.qLt (0, 1) u.g)
              (band (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wPos) (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wNeg))
    if bnot ok then (false, acc)
    else
      let gB := YuQ9.Cert.Base97Eval.qToB u.g
      let tPos := bsel (intBeq u.wPos.1 0) B.zero
        (B.mul (YuQ9.Cert.Base97Eval.qToB u.wPos)
          (YuQ9.Cert.Base97Eval.expYUpperBall gB bp.bHiB bp.vLoB).upperBall)
      let tNeg := bsel (intBeq u.wNeg.1 0) B.zero
        (B.mul (YuQ9.Cert.Base97Eval.qToB u.wNeg)
          (YuQ9.Cert.Base97Eval.expYLowerBall gB bp.bHiB bp.vLoB bp.vHiB).lowerBall)
      if bnot (band tPos.ok tNeg.ok) then (false, acc)
      else foldExpYRhs bp rest (B.add acc (B.sub tPos tNeg))

/-- Accumulate certified `Ball96` expectation RHS upper bound for `erf_lin` terms:
`∑ (wPos + wNeg) * erfLinErrBall`. -/
def foldErfLinRhs (bp : BoxParams) (nPanels : Nat := 32) : List ErfLinUse → B → Bool × B
  | [], acc => (true, acc)
  | u :: rest, acc =>
    let ok := band (YuQ9.Cert.Base97Eval.qLt (0, 1) u.beta0)
              (band (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wPos) (YuQ9.Cert.Base97Eval.qLe (0, 1) u.wNeg))
    if bnot ok then (false, acc)
    else
      let errB := (YuQ9.Cert.Base97Eval.erfLinErrBall (YuQ9.Cert.Base97Eval.qToB u.beta0)
        bp.rLoB bp.rHiB bp.bLoB bp.bHiB bp.vLoB bp.vHiB (B.ofRat 11 10) nPanels).upperBall
      if bnot errB.ok then (false, acc)
      else
        let wSum := B.add (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
        foldErfLinRhs bp nPanels rest (B.add acc (B.mul wSum errB))

/-! ## 6. Base Dual Polynomial Builder & Active `ep3` Expansion -/

/-- Build the base dual polynomial accumulator `acc4` (`-sectionObjF9 + eqs + Base97 + fourier`)
once per discrete source state `st ∈ {-1, 0, +1}` (requires `lf.weven = none`). -/
def buildBaseDualAcc (bp : BoxParams) (fTable : List FourierCutEntry) (lf : CertLeafData)
    (st : SrcState) : Bool × DualPolyAcc :=
  match lf.weven with
  | some _ => (false, DualPolyAcc.invalid)
  | none =>
    let initAcc := negSectionObjF9Poly (rpToQ bp.r0)
    match foldEqsExact bp st lf.eqs initAcc with
    | (false, _) => (false, DualPolyAcc.invalid)
    | (true, acc1) =>
      match foldRowsExact bp st lf.lam acc1 with
      | (false, _) => (false, DualPolyAcc.invalid)
      | (true, acc2) =>
        match foldFourierExact bp fTable st lf.fourier acc2 with
        | (false, _) => (false, DualPolyAcc.invalid)
        | (true, acc3) => (true, acc3)

/-- Add exact polynomial expansion of `w * (y - t)^3 = -w t^3 + 3 w t^2 y - 3 w t y^2 + w y^3`
for every `(t, w) ∈ ep3` with `t ≤ yBound` (`0 < t.2`). Terms with `t > yBound` are dropped
soundly since `w * (max 0 (y - t))^3 ≥ 0`. -/
def addActiveEp3 (yBound : RatQ) :
    List (RatPair × RatPair) → List (Nat × QInt) → B → List (Nat × QInt) × B
  | [], cTerms, c00B => (cTerms, c00B)
  | (t, w) :: rest, cTerms, c00B =>
    if ratQLe ⟨t.1, t.2⟩ yBound then
      let tQ := rpToQ t
      let wQ := rpToQ w
      let t2 := qPow tQ 2
      let cTerms' :=
        (1, qMulN (QInt.ofInt 3) (qMulN wQ t2)) ::
        (2, qMulN (QInt.ofInt (-3)) (qMulN wQ tQ)) ::
        (3, wQ) :: cTerms
      let c00B' := B.sub c00B (B.mul (YuQ9.Cert.Base97Eval.qToB w) (B.powNat (YuQ9.Cert.Base97Eval.qToB t) 3))
      addActiveEp3 yBound rest cTerms' c00B'
    else
      addActiveEp3 yBound rest cTerms c00B

/-- Sum of signed weights `∑ (wPos - wNeg)` over `erfLin` in exact `QInt`. -/
def sumErfNetQ : List ErfLinUse → QInt → QInt
  | [], acc => acc
  | u :: rest, acc =>
    sumErfNetQ rest (DualPolyAcc.addQSkipZero acc (qSubN (rpToQ u.wPos) (rpToQ u.wNeg)))

/-! ## 7. Smooth Panel Taylor-(9, 5) Bridge & Smooth Tail (`y ≥ K`) Bridge -/

/-- Accumulate Taylor-(9, 5) midpoint coefficients `c1d` (`deg ≤ 9`) and Lagrange remainder `rem1d`
over `expY` on `[ya, yb]` (`ymB`, `ivB`, `h10Fac := h^{10} / 10!`). -/
def foldExpYTaylor (ymB ivB h10Fac : B) :
    List ExpYUse → Vec10 × B → Vec10 × B
  | [], acc => acc
  | u :: rest, (c1d, rem1d) =>
    let gB := YuQ9.Cert.Base97Eval.qToB u.g
    let wNetB := B.sub (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
    let (dsM, _) := expDerivs10 gB ymB
    let (_, d10Iv) := expDerivs10 gB ivB
    let c1d' := Vec10.addScaled c1d wNetB dsM
    let rem1d' := B.add rem1d (B.mul (B.mul wNetB.absMax d10Iv.absMax) h10Fac)
    foldExpYTaylor ymB ivB h10Fac rest (c1d', rem1d')

/-- Accumulate Taylor-(9, 5) midpoint coefficients `(c1d, ca)` and Lagrange remainders `(rem1d, rema)`
over `erfLin` on `[ya, yb]` (`ymB`, `ivB`, `h6Fac := h^6 / 6!`, `h10Fac := h^{10} / 10!`). -/
def foldErfLinTaylor (bp : BoxParams) (st : SrcState) (ymB ivB h6Fac h10Fac : B) :
    List ErfLinUse → Vec10 × Vec6 × B × B → Vec10 × Vec6 × B × B
  | [], acc => acc
  | u :: rest, (c1d, ca, rem1d, rema) =>
    let b0B := YuQ9.Cert.Base97Eval.qToB u.beta0
    let wNetB := B.sub (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
    let (dsAM, e6Iv) := erfDerivs6 b0B ymB
    let (_, e6Bound) := erfDerivs6 b0B ivB
    let _ := e6Iv
    let ca' := Vec6.addScaled ca wNetB dsAM
    let rema' := B.add rema (B.mul (B.mul wNetB.absMax e6Bound.absMax) h6Fac)
    match st with
    | .zero =>
      foldErfLinTaylor bp st ymB ivB h6Fac h10Fac rest (c1d, ca', rem1d, rema')
    | .neg1 =>
      let bSt := YuQ9.Cert.Base97Eval.betaStarBall b0B bp.rLoB bp.rHiB bp.vLoB bp.vHiB
      let (dsCM, _) := erfDerivs10 bSt ymB
      let (_, e10Iv) := erfDerivs10 bSt ivB
      let c1d' := Vec10.addScaled c1d wNetB dsCM
      let rem1d' := B.add rem1d (B.mul (B.mul wNetB.absMax e10Iv.absMax) h10Fac)
      foldErfLinTaylor bp st ymB ivB h6Fac h10Fac rest (c1d', ca', rem1d', rema')
    | .pos1 =>
      let bSt := YuQ9.Cert.Base97Eval.betaStarBall b0B bp.rLoB bp.rHiB bp.vLoB bp.vHiB
      let wcB := B.neg wNetB
      let (dsCM, _) := erfDerivs10 bSt ymB
      let (_, e10Iv) := erfDerivs10 bSt ivB
      let c1d' := Vec10.addScaled c1d wcB dsCM
      let rem1d' := B.add rem1d (B.mul (B.mul wcB.absMax e10Iv.absMax) h10Fac)
      foldErfLinTaylor bp st ymB ivB h6Fac h10Fac rest (c1d', ca', rem1d', rema')

/-- Verify one smooth Taylor-(9, 5) panel `[ya, yb]` against `pspec : Poly3DSpec`,
returning `(ok, diffPanelB)` where `evalFull pspec a b y ≤ D_smooth(c, a, b, y) + diffPanel`
uniformly on `|a| + b ≤ 1, 0 ≤ b, y ∈ [ya, yb]`. -/
def checkSmoothPanel (bp : BoxParams) (acc4 : DualPolyAcc) (ep3 : List (RatPair × RatPair))
    (expY : List ExpYUse) (erfLin : List ErfLinUse)
    (lorenzHinges : List (QInt × QInt × QInt × QInt))
    (st : SrcState) (ya yb : RatQ) (pspec : Poly3DSpec) : Bool × B :=
  let (cTermsEp3, c00Ep3) := addActiveEp3 ya ep3 acc4.cTerms acc4.c00B
  let polyOk :=
    band (Nat.blt 0 pspec.denP)
    (band (Nat.blt 0 ya.den)
    (band (Nat.blt 0 yb.den)
    (band (intBle 0 ya.num)
    (band (ratQLe ya yb)
    (band (checkBiMatch acc4.fTerms pspec.fTerms pspec.denP)
    (band (checkUniMatch 1 4 acc4.bTerms pspec.bTerms pspec.denP)
    (band (checkRhcMatch acc4 pspec.rhcs)
    (band (checkHingeList lorenzHinges pspec.hinges)
    (band pspec.ep3s.isEmpty
    (band (acc4.aTerms.all (uniKeyOk 5))
    (band (pspec.aTerms.all (specUniKeyOk 0 5))
    (band (cTermsEp3.all (uniKeyOk 12))
    (band (pspec.cTerms.all (specUniKeyOk 0 12))
    (band (qEqIntDiv (sumUniQ 10 cTermsEp3 QInt.zero) (sumUniSpec 10 pspec.cTerms 0) pspec.denP)
    (band (qEqIntDiv (sumUniQ 11 cTermsEp3 QInt.zero) (sumUniSpec 11 pspec.cTerms 0) pspec.denP)
          (qEqIntDiv (sumUniQ 12 cTermsEp3 QInt.zero) (sumUniSpec 12 pspec.cTerms 0) pspec.denP))))))))))))))))
  if bnot polyOk then (false, ⟨0, 0, false⟩)
  else
    let specA := fun k => B.ofRat (sumUniSpec k pspec.aTerms 0) pspec.denP
    let accA  := fun k => qIntToB (sumUniQ k acc4.aTerms QInt.zero)
    let pa : Vec6 :=
      ⟨specA 0,
       B.sub (specA 1) (accA 1),
       B.sub (specA 2) (accA 2),
       B.sub (specA 3) (accA 3),
       B.sub (specA 4) (accA 4),
       B.sub (specA 5) (accA 5)⟩
    let specC := fun k => B.ofRat (sumUniSpec k pspec.cTerms 0) pspec.denP
    let accC  := fun k => qIntToB (sumUniQ k cTermsEp3 QInt.zero)
    let pc : Vec10 :=
      ⟨B.zero,
       B.sub (specC 1) (accC 1),
       B.sub (specC 2) (accC 2),
       B.sub (specC 3) (accC 3),
       B.sub (specC 4) (accC 4),
       B.sub (specC 5) (accC 5),
       B.sub (specC 6) (accC 6),
       B.sub (specC 7) (accC 7),
       B.sub (specC 8) (accC 8),
       B.sub (specC 9) (accC 9)⟩
    let yaB := B.ofRat ya.num ya.den
    let ybB := B.ofRat yb.num yb.den
    let ymB := B.scalePow2 (B.add yaB ybB) (-1)
    let hB  := B.scalePow2 (B.sub ybB yaB) (-1)
    let ivB := B.hull yaB ybB
    let alpha := shiftPoly6 pa ymB
    let gamma := shiftPoly10 pc ymB
    let h2 := B.sq hB
    let h3 := B.mul h2 hB
    let h4 := B.sq h2
    let h5 := B.mul h4 hB
    let h6 := B.mul h4 h2
    let h7 := B.mul h6 hB
    let h8 := B.sq h4
    let h9 := B.mul h8 hB
    let h10 := B.mul h8 h2
    let h6Fac  := B.mul h6  (B.ofRat 1 720)
    let h10Fac := B.mul h10 (B.ofRat 1 3628800)
    let (c1d1, rem1d1) := foldExpYTaylor ymB ivB h10Fac expY (Vec10.zero, B.zero)
    let (c1d, ca, rem1d, rema) :=
      foldErfLinTaylor bp st ymB ivB h6Fac h10Fac erfLin (c1d1, Vec6.zero, rem1d1, B.zero)
    let errC :=
      B.add (B.mul (B.sub c1d.v1 gamma.v1).absMax hB)
      (B.add (B.mul (B.sub c1d.v2 gamma.v2).absMax h2)
      (B.add (B.mul (B.sub c1d.v3 gamma.v3).absMax h3)
      (B.add (B.mul (B.sub c1d.v4 gamma.v4).absMax h4)
      (B.add (B.mul (B.sub c1d.v5 gamma.v5).absMax h5)
      (B.add (B.mul (B.sub c1d.v6 gamma.v6).absMax h6)
      (B.add (B.mul (B.sub c1d.v7 gamma.v7).absMax h7)
      (B.add (B.mul (B.sub c1d.v8 gamma.v8).absMax h8)
             (B.mul (B.sub c1d.v9 gamma.v9).absMax h9))))))))
    let errA :=
      B.add (B.sub ca.v0 alpha.v0).absMax
      (B.add (B.mul (B.sub ca.v1 alpha.v1).absMax hB)
      (B.add (B.mul (B.sub ca.v2 alpha.v2).absMax h2)
      (B.add (B.mul (B.sub ca.v3 alpha.v3).absMax h3)
      (B.add (B.mul (B.sub ca.v4 alpha.v4).absMax h4)
             (B.mul (B.sub ca.v5 alpha.v5).absMax h5)))))
    let c0Diff := B.sub (specConstB pspec) c00Ep3
    let errTot := B.add (B.add errC rem1d) (B.add errA rema)
    let diffPanel := B.sub (B.add c0Diff errTot) (B.sub c1d.v0 gamma.v0)
    (diffPanel.ok, diffPanel)

/-- Accumulate `Ball96` tail truncation error `∑ wNeg * exp(-g K²) + ∑ (wPos + wNeg) * erfc(...)`
for `y ≥ K`. -/
def foldExpYTailErr (kSqB : B) : List ExpYUse → B → B
  | [], acc => acc
  | u :: rest, acc =>
    let term := bsel (intBeq u.wNeg.1 0) B.zero
      (B.mul (YuQ9.Cert.Base97Eval.qToB u.wNeg) (B.exp (B.neg (B.mul (YuQ9.Cert.Base97Eval.qToB u.g) kSqB))))
    foldExpYTailErr kSqB rest (B.add acc term)

def foldErfLinTailErr (bp : BoxParams) (st : SrcState) (kB : B) : List ErfLinUse → B → B
  | [], acc => acc
  | u :: rest, acc =>
    let wAbs := B.add (YuQ9.Cert.Base97Eval.qToB u.wPos) (YuQ9.Cert.Base97Eval.qToB u.wNeg)
    let e1 := B.erfc (B.mul (YuQ9.Cert.Base97Eval.qToB u.beta0) kB)
    let ec := match st with
      | .zero => e1
      | _ =>
        let bSt := YuQ9.Cert.Base97Eval.betaStarBall (YuQ9.Cert.Base97Eval.qToB u.beta0) bp.rLoB bp.rHiB bp.vLoB bp.vHiB
        B.add e1 (B.erfc (B.mul bSt kB))
    foldErfLinTailErr bp st kB rest (B.add acc (B.mul wAbs ec))

/-- Verify one smooth tail spec `tspec` (`y ≥ K`), returning `(ok, diffTailB)` where
`evalFull tspec a b y ≤ D_smooth(c, a, b, y) + diffTail` on `|a| + b ≤ 1, 0 ≤ b, y ≥ K`. -/
def checkSmoothTail (bp : BoxParams) (acc4 : DualPolyAcc) (ep3 : List (RatPair × RatPair))
    (expY : List ExpYUse) (erfLin : List ErfLinUse)
    (lorenzHinges : List (QInt × QInt × QInt × QInt))
    (st : SrcState) (K : RatQ) (tspec : Poly3DSpec) : Bool × B :=
  let sumNetQ := sumErfNetQ erfLin QInt.zero
  let fTermsTail := (1, 0, sumNetQ) :: acc4.fTerms
  let (cTermsTail, c00Tail) := addActiveEp3 K ep3 acc4.cTerms acc4.c00B
  let polyOk :=
    band (Nat.blt 0 K.den)
    (band (intBle 0 K.num)
    (band (checkBiMatch fTermsTail tspec.fTerms tspec.denP)
    (band (checkUniMatch 1 5 acc4.aTerms tspec.aTerms tspec.denP)
    (band (checkUniMatch 1 4 acc4.bTerms tspec.bTerms tspec.denP)
    (band (checkUniMatch 0 12 cTermsTail tspec.cTerms tspec.denP)
    (band (checkRhcMatch acc4 tspec.rhcs)
    (band (checkHingeList lorenzHinges tspec.hinges)
          tspec.ep3s.isEmpty)))))))
  if bnot polyOk then (false, ⟨0, 0, false⟩)
  else
    let kB := B.ofRat K.num K.den
    let err1 := foldExpYTailErr (B.sq kB) expY B.zero
    let tailErrB := foldErfLinTailErr bp st kB erfLin err1
    let cSumB := match st with
      | .neg1 => B.neg (qIntToB sumNetQ)
      | .zero => B.zero
      | .pos1 => qIntToB sumNetQ
    let diffTail := B.sub (specConstB tspec) (B.sub (B.sub c00Tail cSumB) tailErrB)
    (diffTail.ok, diffTail)

/-! ## 8. Lockstep State-Panel Consumer & Smooth Leaf / Shard Checker -/

/-- Consume contiguous panels for `(lid, cInt)` covering `[curY, K]` from `panels`,
verifying each panel via `checkSmoothPanel` and accumulating `maxDiff`. -/
def checkStatePanels (bp : BoxParams) (acc4 : DualPolyAcc) (ep3 : List (RatPair × RatPair))
    (expY : List ExpYUse) (erfLin : List ErfLinUse)
    (lorenzHinges : List (QInt × QInt × QInt × QInt))
    (st : SrcState) (lid : Nat) (cInt : Int) (K : RatQ) :
    RatQ → B → List (Nat × Int × Poly3DSpec × PanelCert3D) →
    Bool × B × List (Nat × Int × Poly3DSpec × PanelCert3D)
  | curY, maxDiff, [] =>
    (band (ratQEq curY K) maxDiff.ok, maxDiff, [])
  | curY, maxDiff, (pid, pc, pspec, pcert) :: rest =>
    if band (Nat.beq pid lid) (intBeq pc cInt) then
      if bnot (band (ratQEq curY pcert.ya) (ratQLe pcert.ya pcert.yb)) then
        (false, ⟨0, 0, false⟩, [])
      else
        let (okP, diffP) := checkSmoothPanel bp acc4 ep3 expY erfLin lorenzHinges st pcert.ya pcert.yb pspec
        if bnot okP then (false, ⟨0, 0, false⟩, [])
        else
          checkStatePanels bp acc4 ep3 expY erfLin lorenzHinges st lid cInt K
            pcert.yb (B.max maxDiff diffP) rest
    else
      (band (ratQEq curY K) maxDiff.ok, maxDiff, (pid, pc, pspec, pcert) :: rest)

/-- Check one discrete source state `(st, cInt)` of a smooth leaf against its tail entry `(tspec, tcert)`
and contiguous panels in `panels`. -/
def checkSmoothState (bp : BoxParams) (fTable : List FourierCutEntry) (lf : SmoothLeafData)
    (lorenzHinges : List (QInt × QInt × QInt × QInt))
    (st : SrcState) (cInt : Int)
    (tspec : Poly3DSpec) (tcert : PanelCert3D)
    (panels : List (Nat × Int × Poly3DSpec × PanelCert3D)) :
    Bool × B × List (Nat × Int × Poly3DSpec × PanelCert3D) :=
  if bnot (band (ratQEq tcert.ya tspec.K) (ratQEq tcert.yb tspec.K)) then
    (false, ⟨0, 0, false⟩, [])
  else
    match buildBaseDualAcc bp fTable lf.base st with
    | (false, _) => (false, ⟨0, 0, false⟩, [])
    | (true, acc4) =>
      let (okT, diffT) := checkSmoothTail bp acc4 lf.base.ep3 lf.expY lf.erfLin lorenzHinges st tspec.K tspec
      if bnot okT then (false, ⟨0, 0, false⟩, [])
      else
        checkStatePanels bp acc4 lf.base.ep3 lf.expY lf.erfLin lorenzHinges st
          lf.base.lid cInt tspec.K ⟨0, 1⟩ diffT panels

/-- **Master Pure-`Init` Smooth Leaf Checker (`checkSmoothLeaf`)**:
Verifies all expectation RHS bounds (`fourier`, `weven`, `ep3`, `lorenz`, `expY`, `erfLin`),
all 3 discrete source states' tails (`y ≥ K`) and contiguous Taylor-(9, 5) panels (`[0, K]`),
and `YuQ9.Cert.Base97Eval.evalDualExpectGap` with the exact constant-term bridge cut `δ_const + δ_d · d`! -/
def checkSmoothLeaf (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (lf : SmoothLeafData)
    (tM1 t0 tP1 : Poly3DSpec × PanelCert3D)
    (panels : List (Nat × Int × Poly3DSpec × PanelCert3D))
    (nPanels : Nat := 32) :
    Bool × List (Nat × Int × Poly3DSpec × PanelCert3D) :=
  let bp := boxToParams lf.base.box allow1 allow2
  if bnot bp.valid then (false, [])
  else
  match lf.base.weven with
  | some _ => (false, [])
  | none =>
  match foldFourierRhs bp fTable lf.base.fourier B.zero with
  | (false, _) => (false, [])
  | (true, rhs1) =>
    match foldEp3Rhs bp lf.base.ep3 rhs1 with
    | (false, _) => (false, [])
    | (true, rhs2) =>
      match foldLorenzRhs lf.base.lorenz rhs2 with
      | (false, _) => (false, [])
      | (true, rhs3) =>
        match foldExpYRhs bp lf.expY rhs3 with
        | (false, _) => (false, [])
        | (true, rhs4) =>
          match foldErfLinRhs bp nPanels lf.erfLin rhs4 with
          | (false, _) => (false, [])
          | (true, auxRhsB) =>
            let lorenzHinges := expandLorenzHinges (rpToQ bp.r0) lf.base.lorenz
            let (okM1, diffM1, p1) := checkSmoothState bp fTable lf lorenzHinges .neg1 (-1) tM1.1 tM1.2 panels
            if bnot okM1 then (false, [])
            else
            let (ok0, diff0, p2) := checkSmoothState bp fTable lf lorenzHinges .zero 0 t0.1 t0.2 p1
            if bnot ok0 then (false, [])
            else
            let (okP1, diffP1, p3) := checkSmoothState bp fTable lf lorenzHinges .pos1 1 tP1.1 tP1.2 p2
            if bnot okP1 then (false, [])
            else
              let deltaConstB := B.max B.zero (B.max diffM1 diffP1)
              let deltaDB := B.sub diff0 deltaConstB
              let bridgeRhsB := B.add deltaConstB
                (B.max (B.mul deltaDB bp.bLoB) (B.mul deltaDB bp.bHiB))
              (YuQ9.Cert.Base97Eval.evalDualExpectGap bp lf.base.eqs lf.base.lam (B.add auxRhsB bridgeRhsB), p3)

/-- Lockstep smooth shard checker matching `List SmoothLeafData` against `LowBeta.{tailEntries, panelEntries}`. -/
def checkSmoothShardAgainstLowBeta (fTable : List FourierCutEntry) (allow1 allow2 : Bool)
    (nPanels : Nat := 32) :
    List SmoothLeafData →
    List (Nat × Int × Poly3DSpec × PanelCert3D) →
    List (Nat × Int × Poly3DSpec × PanelCert3D) → Bool
  | [], [], [] => true
  | lf :: lfs, (id1, c1, s1, tc1) :: (id2, c2, s2, tc2) :: (id3, c3, s3, tc3) :: ts, panels =>
    if bnot (band (Nat.beq lf.base.lid id1)
            (band (Nat.beq lf.base.lid id2)
            (band (Nat.beq lf.base.lid id3)
            (band (intBeq c1 (-1))
            (band (intBeq c2 0)
                  (intBeq c3 1)))))) then false
    else
      let (okL, restPanels) := checkSmoothLeaf fTable allow1 allow2 lf (s1, tc1) (s2, tc2) (s3, tc3) panels nPanels
      if bnot okL then false
      else checkSmoothShardAgainstLowBeta fTable allow1 allow2 nPanels lfs ts restPanels
  | _, _, _ => false

/-- Pure-`Bool` check that every smooth leaf in a shard has no active Lorenz cuts. -/
def smoothShardNoLorenz (lfs : List SmoothLeafData) : Bool :=
  lfs.all fun lf => lf.base.lorenz.isEmpty

def smoothShardsNoLorenz (shs : List (List SmoothLeafData)) : Bool :=
  shs.all smoothShardNoLorenz

/-! ## 9. Unified Interior Grid Leaf Checker (`checkIntLeaf`) -/

/-- Pure-`Init` leaf checker for `Part3DEval.checkRootGrid3D` on interior slabs with smooth leaves. -/
def checkIntLeaf (allow1 allow2 : Bool)
    (exclTable : List FourierExclEntry)
    (stdShards : List (List CertLeafData))
    (smoothShards : List (List SmoothLeafData))
    (box : Box3D) (lf : IntLeaf) : Bool :=
  match lf with
  | .exclNonFourier =>
    YuQ9.Cert.Base97Eval.exclAnyOK (boxToParams box allow1 allow2)
  | .exclFourier idx =>
    match listGet? exclTable idx with
    | none => false
    | some e =>
      let bp := boxToParams box allow1 allow2
      band bp.valid
      (band (YuQ9.Cert.Base97Eval.qEq e.bLo bp.bLo)
      (band (YuQ9.Cert.Base97Eval.qEq e.bHi bp.bHi)
      (band (YuQ9.Cert.Base97Eval.qEq e.vLo bp.vLo)
            (YuQ9.Cert.Base97Eval.qEq e.vHi bp.vHi))))
  | .cert shardIdx localIdx =>
    match listGet? stdShards shardIdx with
    | none => false
    | some sh =>
      match listGet? sh localIdx with
      | none => false
      | some cLeaf => boxEq box cLeaf.box
  | .smooth shardIdx localIdx =>
    match listGet? smoothShards shardIdx with
    | none => false
    | some sh =>
      match listGet? sh localIdx with
      | none => false
      | some sLeaf => boxEq box sLeaf.base.box

end YuQ9.Interior.SmoothBridge


