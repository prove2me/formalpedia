-- Prove2me | Definitions.hex_a6.hex_46.Def_YuQ9_Cert_Poly3DSound
-- name    : YuQ9_Cert_Poly3DSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T16:01:25.295843+00:00
-- url     : https://prove2.me/theorems/a64600e0-bc5c-50ae-a639-8e0647a7ad78
-- title:
--   YuQ9.Cert.Poly3DSound: verbatim lift of upstream YuQ9/Cert/Poly3DSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DSound.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 8 public constants. The header carries only the provider cards the body actually needs, and the whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_6d.hex_bd.Def_YuQ9_Cert_Poly3DExpandSound
import Definitions.hex_a1.hex_c7.Def_YuQ9_Cert_Poly3DSOSSound
import Definitions.hex_31.hex_f2.Def_YuQ9_Cert_Poly3DTruncSound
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
import Mathlib.Data.Nat.Choose.Sum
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
# `YuQ9.Cert.Poly3DSound`: End-to-End Real Soundness of `Poly3DKernel`

Proves:
- `checkLeafBern_sound`: 0-split 3D homogeneous Bernstein leaf soundness
- `checkLeafSOS_sound`: 5-block 3D Putinar/SOS leaf soundness
- `checkTriTree_sound`: `TriTree` (`triCutY`, `triBisect`, Bern/SOS leaves) soundness
- `checkSplitTree_sound`: `SplitTree` (`cutLine`, `cutY`, `triNode`) soundness
- `checkStateLowerBoundOn_sound`: state-level pre-truncation lower bound soundness
- `checkTail3D_sound`: 0-BnB 3-vertex affine tail soundness for `y ≥ K`
- `checkPanel3D_sound`: panel soundness on `T₀ × [ya, yb]`
- `poly3D_cert_sound`: master theorem on all of `T₀ × [0, ∞)`
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial Finset

/-! ## Section 1: Interval Parameterization & Leaf Soundness (`Bern`, `SOS`) -/

private lemma exists_s_of_mem_Icc {ya yb y : ℝ} (hya : ya ≤ y) (hyb : y ≤ yb) :
    ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ y = (ya + yb) / 2 + ((yb - ya) / 2) * s := by
  by_cases h : ya = yb
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    linarith
  · have hlt : 0 < yb - ya := by
      have : ya < yb := lt_of_le_of_ne (hya.trans hyb) h
      linarith
    refine ⟨(2 * y - (ya + yb)) / (yb - ya), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hlt]; linarith
    · rw [div_le_iff₀ hlt]; linarith
    · field_simp [hlt.ne']; ring

/-- Soundness of `checkLeafBern`: `0 ≤ F_eff/denF + (a·A + b·B)/denP + C_eff/denC` on `T × [ya, yb]`. -/
theorem checkLeafBern_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC)
    {T : TriI} {ya yb : RatQ} (hya : 0 < ya.den) (hyb : 0 < yb.den) {cert : BernCert}
    (hok : checkLeafBern ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb cert = true) :
    ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
      0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
          (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
          evalPoly1D C_eff y / (denC : ℝ) := by
  unfold checkLeafBern at hok
  by_cases hB0 : Nat.beq cert.ctxBits 0 = true
  · rw [if_pos hB0] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hB0] at hok
    have hBpos : 1 ≤ cert.ctxBits := by
      have := nat_ne_of_beq_ne_true hB0; omega
    rw [getCtx_eq] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, mkCtx2D_Xnat_eq, nat_mul_eq] at hok
    obtain ⟨hM, hSlices⟩ := hok
    intro a b y hT hy1 hy2
    obtain ⟨hTd, u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hT
    obtain ⟨s, hs1, hs2, hy_eq⟩ := exists_s_of_mem_Icc hy1 hy2
    obtain ⟨hFvw_deg, hFvw_ev⟩ := expandF2DHom_spec hF hTd
    have hD1 : 0 < Nat.mul denF (natPow T.den 8) := by
      simp only [natPow_eq, nat_mul_eq]; positivity
    obtain ⟨hQF_deg, hQF_le⟩ := truncF2D_spec hFvw_deg hD1 cert.truncBits
    have hY_le := buildTruncYPart_sound hA hB hC hdP hdC hTd hya hyb cert.truncBits
      u v w s hu hv hw hsum hs1 hs2
    set QF := truncF2D (expandF2DHom F_eff T) (Nat.mul denF (natPow T.den 8)) cert.truncBits
    set qTriple := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    obtain ⟨vp, hvph, hvp_k, hvp_l1, hvp_ev⟩ := evalTruncPacked_sound cert.ctxBits hQF_deg
      qTriple.1 qTriple.2.1 qTriple.2.2
    have hSlices' : checkBernSlices (mkCtx2D cert.ctxBits).TOP (vp.toVec13 cert.ctxBits) = true := by
      rw [hvp_k]; exact hSlices
    have hvp_nn : 0 ≤ vp.evalR u v w s :=
      checkBernSlices_sound hBpos vp hvph hvp_l1 hM hSlices' u v w s hu hv hw hs1 hs2
    rw [hvp_ev u v w s hsum] at hvp_nn
    have h2T : (0 : ℝ) < (2 : ℝ) ^ cert.truncBits := by positivity
    have hdiv_nn : 0 ≤ (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits :=
      div_nonneg hvp_nn h2T.le
    have ha_vw : a = ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ) := by
      rw [ha, show u = 1 - v - w by linarith]; ring
    have hb_vw : b = ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ) := by
      rw [hb, show u = 1 - v - w by linarith]; ring
    have hF_bound : evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits ≤ evalPoly2D F_eff a b / (denF : ℝ) := by
      have h1 := hQF_le v w hv hw
      have h2 := hFvw_ev v w
      rw [← ha_vw, ← hb_vw] at h2
      have hTdR : (T.den : ℝ) ≠ 0 := by positivity
      have hdFR : (denF : ℝ) ≠ 0 := by positivity
      have hD1R : ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) = (denF : ℝ) * (T.den : ℝ) ^ 8 := by
        simp only [nat_mul_eq, natPow_eq]; push_cast; ring
      have heq : evalPoly2D (expandF2DHom F_eff T) v w / ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) =
          evalPoly2D F_eff a b / (denF : ℝ) := by
        rw [h2, hD1R]; field_simp [hTdR, hdFR]
      linarith
    have hY_bound : (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
        w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits ≤
        (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) + evalPoly1D C_eff y / (denC : ℝ) := by
      dsimp only [qTriple] at hY_le ⊢
      rw [← ha, ← hb, ← hy_eq] at hY_le
      exact hY_le
    linarith [show (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits =
        evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits +
        (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
          w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits by ring]

private lemma polyL1_mul_X2 (P : P3) (i j : Fin 3) :
    polyL1 (P * (MvPolynomial.X i * MvPolynomial.X j)) ≤ polyL1 P := by
  have h1 : polyL1 (MvPolynomial.X i * MvPolynomial.X j) ≤ 1 :=
    (polyL1_mul _ _).trans (by simp [polyL1_X])
  calc polyL1 (P * (MvPolynomial.X i * MvPolynomial.X j))
      ≤ polyL1 P * polyL1 (MvPolynomial.X i * MvPolynomial.X j) := polyL1_mul _ _
    _ ≤ polyL1 P * 1 := Nat.mul_le_mul_left _ h1
    _ = polyL1 P := mul_one _

/-- Soundness of `checkLeafSOS`: 5-block 3D Putinar/SOS certificate on `T × [ya, yb]`. -/
theorem checkLeafSOS_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC)
    {T : TriI} {ya yb : RatQ} (hya : 0 < ya.den) (hyb : 0 < yb.den) {cert : SOSCert}
    (hok : checkLeafSOS ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb cert = true) :
    ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
      0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
          (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
          evalPoly1D C_eff y / (denC : ℝ) := by
  unfold checkLeafSOS at hok
  by_cases hbad : (Nat.beq cert.ctxBits 0 || Nat.beq cert.pBits 0) = true
  · rw [if_pos hbad] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hbad] at hok
    have hBpos : 1 ≤ cert.ctxBits := by
      simp only [Bool.or_eq_true, not_or] at hbad
      have := nat_ne_of_beq_ne_true hbad.1; omega
    rw [getCtx_eq] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, mkCtx2D_Xnat_eq, nat_mul_eq, nat_add_eq] at hok
    obtain ⟨hM, hSlices⟩ := hok
    intro a b y hT hy1 hy2
    obtain ⟨hTd, u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hT
    obtain ⟨s, hs1, hs2, hy_eq⟩ := exists_s_of_mem_Icc hy1 hy2
    obtain ⟨hFvw_deg, hFvw_ev⟩ := expandF2DHom_spec hF hTd
    have hD1 : 0 < Nat.mul denF (natPow T.den 8) := by
      simp only [natPow_eq, nat_mul_eq]; positivity
    obtain ⟨hQF_deg, hQF_le⟩ := truncF2D_spec hFvw_deg hD1 cert.truncBits
    have hY_le := buildTruncYPart_sound hA hB hC hdP hdC hTd hya hyb cert.truncBits
      u v w s hu hv hw hsum hs1 hs2
    set QF := truncF2D (expandF2DHom F_eff T) (Nat.mul denF (natPow T.den 8)) cert.truncBits
    set qTriple := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    obtain ⟨vp, hvph, hvp_k, hvp_l1, hvp_ev⟩ := evalTruncPacked_sound cert.ctxBits hQF_deg
      qTriple.1 qTriple.2.1 qTriple.2.2
    set W := cert.pBits
    set half := Nat.shiftLeft 1 (Nat.sub W 1)
    set mask := Nat.sub (Nat.shiftLeft 1 W) 1
    obtain ⟨vQ0P, hvQ0h, hvQ0k, hvQ0l1, hvQ0nn⟩ := evalQ0List_sound cert.ctxBits W mask half cert.q0
    obtain ⟨vQsP, hvQsh, hvQsk, hvQsl1, hvQsnn⟩ := evalQsList_sound cert.ctxBits W mask half cert.qs
    obtain ⟨pUV, hpUVh, hpUVk, hpUVl1, hpUVnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.quv
    obtain ⟨pVW, hpVWh, hpVWk, hpVWl1, hpVWnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.qvw
    obtain ⟨pWU, hpWUh, hpWUk, hpWUl1, hpWUnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.qwu
    set sos2DP : P3 := pUV * (U3 * V3) + pVW * (V3 * W3) + pWU * (W3 * U3)
    set sos3DP : Vec13P := vQ0P.add vQsP
    set sosAllP : Vec13P :=
      ⟨sos3DP.p0 + sos2DP, sos3DP.p1, sos3DP.p2, sos3DP.p3, sos3DP.p4, sos3DP.p5, sos3DP.p6,
       sos3DP.p7, sos3DP.p8, sos3DP.p9, sos3DP.p10, sos3DP.p11, sos3DP.p12⟩
    set remP : Vec13P := (vp.scalePow2 cert.dShift).sub sosAllP
    have hsos2Dh : sos2DP.IsHomogeneous 8 :=
      ((hpUVh.mul (isHomog_U3.mul isHomog_V3)).add
        (hpVWh.mul (isHomog_V3.mul isHomog_W3))).add
        (hpWUh.mul (isHomog_W3.mul isHomog_U3))
    have hsosAllh : sosAllP.homog8 := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := Vec13P.add_homog8 hvQ0h hvQsh
      exact ⟨h0.add hsos2Dh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    have hremh : remP.homog8 := Vec13P.sub_homog8 (Vec13P.scalePow2_homog8 hvph cert.dShift) hsosAllh
    have hsos2Dk : keval cert.ctxBits sos2DP =
        Int.add (Int.add (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).1 (mkCtx2D cert.ctxBits).B)
          (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).1 (Nat.add (mkCtx2D cert.ctxBits).B (mkCtx2D cert.ctxBits).B9)))
          (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).1 (mkCtx2D cert.ctxBits).B9) := by
      simp only [sos2DP, keval_add, keval_mul, keval_U3, keval_V3, keval_W3, hpUVk, hpVWk, hpWUk,
        intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq, int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hrem_k : remP.toVec13 cert.ctxBits =
        subVec13 (shiftVec13 (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).1 cert.dShift)
          ⟨Int.add (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
              (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v0
            (Int.add (Int.add (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).1 (mkCtx2D cert.ctxBits).B)
              (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).1 (Nat.add (mkCtx2D cert.ctxBits).B (mkCtx2D cert.ctxBits).B9)))
              (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).1 (mkCtx2D cert.ctxBits).B9)),
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v1,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v2,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v3,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v4,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v5,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v6,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v7,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v8,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v9,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v10,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v11,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v12⟩ := by
      rw [Vec13P.sub_toVec13, Vec13P.scalePow2_toVec13, hvp_k]
      congr 1
      have h3k : sos3DP.toVec13 cert.ctxBits =
          addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
            (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1 := by
        rw [Vec13P.add_toVec13, hvQ0k, hvQsk]
      have h0k : keval cert.ctxBits sos3DP.p0 = (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
          (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v0 := congrArg Vec13.v0 h3k
      have h1k := congrArg Vec13.v1 h3k; have h2k := congrArg Vec13.v2 h3k
      have h3k' := congrArg Vec13.v3 h3k; have h4k := congrArg Vec13.v4 h3k
      have h5k := congrArg Vec13.v5 h3k; have h6k := congrArg Vec13.v6 h3k
      have h7k := congrArg Vec13.v7 h3k; have h8k := congrArg Vec13.v8 h3k
      have h9k := congrArg Vec13.v9 h3k; have h10k := congrArg Vec13.v10 h3k
      have h11k := congrArg Vec13.v11 h3k; have h12k := congrArg Vec13.v12 h3k
      simp only [sosAllP, Vec13P.toVec13, keval_add, int_add_eq] at h0k h1k h2k h3k' h4k h5k h6k h7k h8k h9k h10k h11k h12k ⊢
      rw [h0k, hsos2Dk, h1k, h2k, h3k', h4k, h5k, h6k, h7k, h8k, h9k, h10k, h11k, h12k]
      rfl
    have hrem_l1 : remP.l1 ≤
        Nat.shiftLeft (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).2 cert.dShift +
        (((evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).2 +
          (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).2) +
         (((evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).2 +
           (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).2) +
          (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).2)) := by
      have hsub := Vec13P.sub_l1 (vp.scalePow2 cert.dShift) sosAllP
      have hsc : (vp.scalePow2 cert.dShift).l1 ≤
          Nat.shiftLeft (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).2 cert.dShift := by
        rw [Vec13P.scalePow2_l1, natShiftLeft_eq, natShiftLeft_eq]
        exact Nat.mul_le_mul_right _ hvp_l1
      have hsos2D_l1 : polyL1 sos2DP ≤ polyL1 pUV + polyL1 pVW + polyL1 pWU := by
        dsimp only [sos2DP]
        have h1 := polyL1_add (pUV * (U3 * V3) + pVW * (V3 * W3)) (pWU * (W3 * U3))
        have h2 := polyL1_add (pUV * (U3 * V3)) (pVW * (V3 * W3))
        have e1 : polyL1 (pUV * (U3 * V3)) ≤ polyL1 pUV := polyL1_mul_X2 pUV 0 1
        have e2 : polyL1 (pVW * (V3 * W3)) ≤ polyL1 pVW := polyL1_mul_X2 pVW 1 2
        have e3 : polyL1 (pWU * (W3 * U3)) ≤ polyL1 pWU := polyL1_mul_X2 pWU 2 0
        omega
      have hsosAll_l1 : sosAllP.l1 ≤ sos3DP.l1 + polyL1 sos2DP := by
        unfold Vec13P.l1
        dsimp only [sosAllP]
        have := polyL1_add sos3DP.p0 sos2DP
        omega
      have hsos3D_l1 := Vec13P.add_l1 vQ0P vQsP
      dsimp only [remP]
      dsimp only [sos3DP] at hsosAll_l1
      omega
    have hrem_nn : 0 ≤ remP.evalR u v w s :=
      checkBernSlices_sound hBpos remP hremh hrem_l1 hM (by rw [hrem_k]; exact hSlices) u v w s hu hv hw hs1 hs2
    have hsosAll_nn : 0 ≤ sosAllP.evalR u v w s := by
      have heq : sosAllP.evalR u v w s = vQ0P.evalR u v w s + vQsP.evalR u v w s +
          (reval u v w pUV * (u * v) + reval u v w pVW * (v * w) + reval u v w pWU * (w * u)) := by
        have h3 := Vec13P.add_evalR vQ0P vQsP u v w s
        unfold Vec13P.evalR at h3 ⊢
        simp only [sosAllP, sos2DP, reval_add, reval_mul, reval_U3, reval_V3, reval_W3]
        linarith
      rw [heq]
      have h0 := hvQ0nn u v w s
      have hs := hvQsnn u v w s hs1 hs2
      have h1 := mul_nonneg (hpUVnn u v w) (mul_nonneg hu hv)
      have h2 := mul_nonneg (hpVWnn u v w) (mul_nonneg hv hw)
      have h3 := mul_nonneg (hpWUnn u v w) (mul_nonneg hw hu)
      linarith
    have hvp_nn : 0 ≤ vp.evalR u v w s := by
      have hsub_ev : remP.evalR u v w s = (2 : ℝ) ^ cert.dShift * vp.evalR u v w s - sosAllP.evalR u v w s := by
        rw [Vec13P.sub_evalR, Vec13P.scalePow2_evalR]
      have h2d : (0 : ℝ) < (2 : ℝ) ^ cert.dShift := by positivity
      nlinarith
    rw [hvp_ev u v w s hsum] at hvp_nn
    have h2T : (0 : ℝ) < (2 : ℝ) ^ cert.truncBits := by positivity
    have hdiv_nn : 0 ≤ (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits :=
      div_nonneg hvp_nn h2T.le
    have ha_vw : a = ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ) := by
      rw [ha, show u = 1 - v - w by linarith]; ring
    have hb_vw : b = ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ) := by
      rw [hb, show u = 1 - v - w by linarith]; ring
    have hF_bound : evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits ≤ evalPoly2D F_eff a b / (denF : ℝ) := by
      have h1 := hQF_le v w hv hw
      have h2 := hFvw_ev v w
      rw [← ha_vw, ← hb_vw] at h2
      have hTdR : (T.den : ℝ) ≠ 0 := by positivity
      have hdFR : (denF : ℝ) ≠ 0 := by positivity
      have hD1R : ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) = (denF : ℝ) * (T.den : ℝ) ^ 8 := by
        simp only [nat_mul_eq, natPow_eq]; push_cast; ring
      have heq : evalPoly2D (expandF2DHom F_eff T) v w / ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) =
          evalPoly2D F_eff a b / (denF : ℝ) := by
        rw [h2, hD1R]; field_simp [hTdR, hdFR]
      linarith
    have hY_bound : (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
        w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits ≤
        (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) + evalPoly1D C_eff y / (denC : ℝ) := by
      dsimp only [qTriple] at hY_le ⊢
      rw [← ha, ← hb, ← hy_eq] at hY_le
      exact hY_le
    linarith [show (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits =
        evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits +
        (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
          w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits by ring]

/-! ## Section 2: `TriTree` & `SplitTree` Soundness -/

theorem checkTriTree_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC) :
    ∀ (tree : TriTree) (T : TriI) (ya yb : RatQ),
      0 < ya.den → 0 < yb.den →
      checkTriTree ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb tree = true →
      ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
        0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
            (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
            evalPoly1D C_eff y / (denC : ℝ)
  | .triCutY ym lo hi, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 => by
    simp only [checkTriTree, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨hym, _⟩, _⟩, hlo⟩, hhi⟩ := hok
    rcases le_total y (evalRatQ ym) with hle | hge
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC lo T ya ym hya hym hlo a b y hT hy1 hle
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC hi T ym yb hym hyb hhi a b y hT hge hy2
  | .triBisect edge l r, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 => by
    simp only [checkTriTree, Bool.and_eq_true] at hok
    rcases inTri_bisect edge hT with hL | hR
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC l _ ya yb hya hyb hok.1 a b y hL hy1 hy2
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC r _ ya yb hya hyb hok.2 a b y hR hy1 hy2
  | .triLeafBern cert, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 =>
    checkLeafBern_sound hdF hF hA hB hC hdP hdC hya hyb hok a b y hT hy1 hy2
  | .triLeafSOS cert, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 =>
    checkLeafSOS_sound hdF hF hA hB hC hdP hdC hya hyb hok a b y hT hy1 hy2

theorem checkSplitTree_sound {spec : Poly3DSpec} (hwf : checkSpecWF spec = true) :
    ∀ (tree : SplitTree) (H : List LineI) (ya yb : RatQ),
      0 < ya.den → 0 < yb.den →
      checkSplitTree ctx160 spec (fTermsToDense spec.fTerms) (yTermsToDense spec.aTerms)
        (yTermsToDense spec.bTerms) (yTermsToDense spec.cTerms) H ya yb tree = true →
      ∀ a b y : ℝ, (∀ L ∈ H, 0 ≤ evalLineI L a b) → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
        0 ≤ evalFull spec a b y
  | .cutLine L pos neg, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSplitTree, Bool.and_eq_true] at hok
    rcases le_total 0 (evalLineI L a b) with hL | hL
    · refine checkSplitTree_sound hwf pos (L :: H) ya yb hya hyb hok.1 a b y ?_ hy1 hy2
      intro L' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hL
      · exact hH L' hmem'
    · refine checkSplitTree_sound hwf neg (negLine L :: H) ya yb hya hyb hok.2 a b y ?_ hy1 hy2
      intro L' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [evalLineI_neg]; linarith
      · exact hH L' hmem'
  | .cutY t lo hi, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSplitTree, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨htd, _⟩, _⟩, hlo⟩, hhi⟩ := hok
    rcases le_total y (evalRatQ t) with hle | hge
    · exact checkSplitTree_sound hwf lo H ya t hya htd hlo a b y hH hy1 hle
    · exact checkSplitTree_sound hwf hi H t yb htd hyb hhi a b y hH hge hy2
  | .triNode T i0 i1 i2 minor sub, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    obtain ⟨⟨⟨⟨⟨⟨hdP, _⟩, _⟩, hFdeg⟩, hAdeg⟩, hBdeg⟩, hCdeg⟩ := hwf
    have hF0 := degLe2D_fTermsToDense hFdeg
    have hA0 := degLe1D_yTermsToDense hAdeg
    have hB0 := degLe1D_yTermsToDense hBdeg
    have hC0 := degLe1D_yTermsToDense hCdeg
    simp only [checkSplitTree, Bool.and_eq_true, Nat.blt_eq, intLt_iff] at hok
    obtain ⟨⟨⟨⟨⟨hTd, hdet⟩, hw0⟩, hw1⟩, hw2⟩, hfold⟩ := hok
    have hT : InTri T a b :=
      inTri_of_edges hTd hdet (checkEdgeWitness_sound hw0 hH)
        (checkEdgeWitness_sound hw1 hH) (checkEdgeWitness_sound hw2 hH)
    cases hfh : foldHinges (fTermsToDense spec.fTerms) spec.denP spec.hinges minor.thetaDen minor.thetaH with
    | none => rw [hfh] at hfold; exact absurd hfold Bool.false_ne_true
    | some p1 =>
      rw [hfh] at hfold
      obtain ⟨F1, d1⟩ := p1
      dsimp only at hfold
      obtain ⟨hd1, hF1deg, hF1le⟩ := foldHinges_sound hdP hF0 hfh
      cases hfr : foldRhcs F1 d1 T spec.rhcs minor.rhcS with
      | none => rw [hfr] at hfold; exact absurd hfold Bool.false_ne_true
      | some p2 =>
        rw [hfr] at hfold
        obtain ⟨F_eff, denF⟩ := p2
        dsimp only at hfold
        obtain ⟨hdF, hF_effdeg, hF_effle⟩ := foldRhcs_sound hd1 hF1deg hfr
        cases hfe : foldEp3s (yTermsToDense spec.cTerms) spec.denP spec.ep3s minor.thetaDen minor.thetaE with
        | none => rw [hfe] at hfold; exact absurd hfold Bool.false_ne_true
        | some p3 =>
          rw [hfe] at hfold
          obtain ⟨C_eff, denC⟩ := p3
          dsimp only at hfold
          obtain ⟨hdC, hC_effdeg, hC_effle⟩ := foldEp3s_sound hdP hC0 hfe
          have htri := checkTriTree_sound hdF hF_effdeg hA0 hB0 hC_effdeg hdP hdC sub T ya yb hya hyb
            hfold a b y hT hy1 hy2
          have h1 := hF_effle a b hT
          have h2 := hF1le a b
          have h3 := hC_effle y
          rw [evalPoly2D_fTermsToDense] at h2
          simp only [evalPoly1D_yTermsToDense] at h3 htri
          unfold evalFull
          linarith [show (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
              b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) =
              evalFTerms spec.fTerms a b / (spec.denP : ℝ) +
              (a * evalYTerms spec.aTerms y + b * evalYTerms spec.bTerms y) / (spec.denP : ℝ) +
              evalYTerms spec.cTerms y / (spec.denP : ℝ) by ring]

/-! ## Section 3: State-Level Pre-Truncation Lower Bound (`checkStateLowerBoundOn`) -/

private lemma checkHingesLower_sound : ∀ (hs hTs : List HingeSpec),
    checkHingesLower hs hTs = true → ∀ a b : ℝ, evalHinges hTs a b ≤ evalHinges hs a b
  | [], [], _, _, _ => le_refl 0
  | h :: hs, hT :: hTs, hok, a, b => by
    simp only [checkHingesLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨hl, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrest' := checkHingesLower_sound hs hTs hrest a b
    unfold evalHinges at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← hl]
    have hw : (hT.wNum : ℝ) / (hT.wDen : ℝ) ≤ (h.wNum : ℝ) / (h.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd2) (by exact_mod_cast hd1)]
      exact_mod_cast hle
    have hmax : 0 ≤ max 0 (evalLineI h.line a b) := le_max_left 0 _
    linarith [mul_le_mul_of_nonneg_right hw hmax]
  | [], _ :: _, hok, _, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _, _ => absurd hok Bool.false_ne_true

private lemma checkEp3sLower_sound : ∀ (es eTs : List Ep3Spec),
    checkEp3sLower es eTs = true → ∀ y : ℝ, evalEp3s eTs y ≤ evalEp3s es y
  | [], [], _, _ => le_refl 0
  | e :: es, eT :: eTs, hok, y => by
    simp only [checkEp3sLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨⟨ht, _⟩, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrest' := checkEp3sLower_sound es eTs hrest y
    unfold evalEp3s at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← ht]
    have hw : (eT.wNum : ℝ) / (eT.wDen : ℝ) ≤ (e.wNum : ℝ) / (e.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd2) (by exact_mod_cast hd1)]
      exact_mod_cast hle
    have hmax : 0 ≤ (max 0 (y - evalRatQ e.t)) ^ 3 := pow_nonneg (le_max_left 0 _) 3
    linarith [mul_le_mul_of_nonneg_right hw hmax]
  | [], _ :: _, hok, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _ => absurd hok Bool.false_ne_true

private lemma checkRhcsLower_sound : ∀ (rs rTs : List RhcSpec),
    checkRhcsLower rs rTs = true → ∀ a b : ℝ, evalRhcs rs a b ≤ evalRhcs rTs a b
  | [], [], _, _, _ => le_refl 0
  | r :: rs, rT :: rTs, hok, a, b => by
    simp only [checkRhcsLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hl, hrden⟩, _⟩, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrd : r.rDen = rT.rDen := Nat.eq_of_beq_eq_true hrden
    have hrest' := checkRhcsLower_sound rs rTs hrest a b
    unfold evalRhcs at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← hl, ← hrd]
    have hw : (r.wNum : ℝ) / (r.wDen : ℝ) ≤ (rT.wNum : ℝ) / (rT.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd1) (by exact_mod_cast hd2)]
      exact_mod_cast hle
    have hsq : 0 ≤ Real.sqrt (evalLineI r.line a b / (r.rDen : ℝ)) := Real.sqrt_nonneg _
    linarith [mul_le_mul_of_nonneg_right hw hsq]
  | [], _ :: _, hok, _, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _, _ => absurd hok Bool.false_ne_true

/-- Soundness of state-level pre-truncation `checkStateLowerBoundOn`. -/
theorem checkStateLowerBoundOn_sound {spec specT : Poly3DSpec} {yMax : RatQ}
    (hok : checkStateLowerBoundOn spec specT yMax = true) :
    checkSpecWF spec = true ∧ checkSpecWF specT = true ∧
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y → y ≤ evalRatQ yMax →
      evalFull specT a b y ≤ evalFull spec a b y := by
  unfold checkStateLowerBoundOn at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hwf1, hwf2⟩, hymd⟩, hym0⟩, hH⟩, hE⟩, hR⟩, herr⟩ := hok
  refine ⟨hwf1, hwf2, ?_⟩
  intro a b y hab hb hy0 hyMax
  have hH' := checkHingesLower_sound spec.hinges specT.hinges hH a b
  have hE' := checkEp3sLower_sound spec.ep3s specT.ep3s hE y
  have hR' := checkRhcsLower_sound spec.rhcs specT.rhcs hR a b
  -- Extract degree & positive denominator facts from hwf1, hwf2
  simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf1 hwf2
  obtain ⟨⟨⟨⟨⟨⟨hd1, _⟩, _⟩, hF1d⟩, hA1d⟩, hB1d⟩, hC1d⟩ := hwf1
  obtain ⟨⟨⟨⟨⟨⟨hd2, _⟩, _⟩, hF2d⟩, hA2d⟩, hB2d⟩, hC2d⟩ := hwf2
  have hF1deg := degLe2D_fTermsToDense hF1d
  have hF2deg := degLe2D_fTermsToDense hF2d
  have hA1deg := degLe1D_yTermsToDense hA1d
  have hA2deg := degLe1D_yTermsToDense hA2d
  have hB1deg := degLe1D_yTermsToDense hB1d
  have hB2deg := degLe1D_yTermsToDense hB2d
  have hC1deg := degLe1D_yTermsToDense hC1d
  have hC2deg := degLe1D_yTermsToDense hC2d
  -- Common denominator cross-multiplication
  set g := Nat.gcd spec.denP specT.denP
  have hg : 0 < g := Nat.gcd_pos_of_pos_left specT.denP hd1
  set s1N := Nat.div specT.denP g
  set s2N := Nat.div spec.denP g
  have hs1N : 0 < s1N := Nat.div_pos (Nat.le_of_dvd hd2 (Nat.gcd_dvd_right _ _)) hg
  have hs2N : 0 < s2N := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg
  have hcross : spec.denP * s1N = specT.denP * s2N := by
    have h1 : g * s1N = specT.denP := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : g * s2N = spec.denP := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : g * (spec.denP * s1N) = g * (specT.denP * s2N) := by
      calc g * (spec.denP * s1N) = spec.denP * (g * s1N) := by ring
        _ = spec.denP * specT.denP := by rw [h1]
        _ = specT.denP * (g * s2N) := by rw [h2]; ring
        _ = g * (specT.denP * s2N) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg h3
  set F1 := fTermsToDense spec.fTerms; set F2 := fTermsToDense specT.fTerms
  set A1 := yTermsToDense spec.aTerms; set A2 := yTermsToDense specT.aTerms
  set B1 := yTermsToDense spec.bTerms; set B2 := yTermsToDense specT.bTerms
  set C1 := yTermsToDense spec.cTerms; set C2 := yTermsToDense specT.cTerms
  set s1 : ℤ := Int.ofNat s1N; set s2 : ℤ := Int.ofNat s2N
  set Kn : ℤ := yMax.num; set Kd : ℤ := Int.ofNat yMax.den
  have hKdR : (0 : ℝ) < (Kd : ℝ) := by simp only [Kd, Int.ofNat_eq_natCast]; exact_mod_cast hymd
  have hKnR : (0 : ℝ) ≤ (Kn : ℝ) := by exact_mod_cast hym0
  have ha1 : |a| ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith [abs_nonneg a]
  have hyKd : y * (Kd : ℝ) ≤ (Kn : ℝ) := by
    unfold evalRatQ at hyMax
    rw [le_div_iff₀ (by exact_mod_cast hymd)] at hyMax
    simpa [Kd, Kn] using hyMax
  -- Prove polynomial part: s1*P1 - s2*P2 ≥ 0 via Kd^12 scaling
  have hpoly : (evalFTerms specT.fTerms a b + a * evalYTerms specT.aTerms y +
      b * evalYTerms specT.bTerms y + evalYTerms specT.cTerms y) / (specT.denP : ℝ) ≤
      (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
      b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) := by
    rw [← evalPoly2D_fTermsToDense, ← evalPoly2D_fTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense]
    have hd1R : (0 : ℝ) < (spec.denP : ℝ) := by exact_mod_cast hd1
    have hd2R : (0 : ℝ) < (specT.denP : ℝ) := by exact_mod_cast hd2
    have hs1R : (0 : ℝ) < (s1 : ℝ) := by simp only [s1, Int.ofNat_eq_natCast]; exact_mod_cast hs1N
    have hs2R : (0 : ℝ) < (s2 : ℝ) := by simp only [s2, Int.ofNat_eq_natCast]; exact_mod_cast hs2N
    have hcrossR : (spec.denP : ℝ) * (s1 : ℝ) = (specT.denP : ℝ) * (s2 : ℝ) := by
      simp only [s1, s2, Int.ofNat_eq_natCast]; exact_mod_cast hcross
    suffices hdiff : 0 ≤ ((s1 : ℝ) * (evalPoly2D F1 a b + a * evalPoly1D A1 y +
        b * evalPoly1D B1 y + evalPoly1D C1 y) -
        (s2 : ℝ) * (evalPoly2D F2 a b + a * evalPoly1D A2 y +
        b * evalPoly1D B2 y + evalPoly1D C2 y)) * (Kd : ℝ) ^ 12 by
      have hnn : 0 ≤ (s1 : ℝ) * (evalPoly2D F1 a b + a * evalPoly1D A1 y +
          b * evalPoly1D B1 y + evalPoly1D C1 y) -
          (s2 : ℝ) * (evalPoly2D F2 a b + a * evalPoly1D A2 y +
          b * evalPoly1D B2 y + evalPoly1D C2 y) := by
        have hKd12 : (0 : ℝ) < (Kd : ℝ) ^ 12 := by positivity
        nlinarith
      rw [div_le_div_iff₀ hd2R hd1R]
      have hmul : (evalPoly2D F2 a b + a * evalPoly1D A2 y + b * evalPoly1D B2 y + evalPoly1D C2 y) *
          (spec.denP : ℝ) * (s1 : ℝ) ≤
          (evalPoly2D F1 a b + a * evalPoly1D A1 y + b * evalPoly1D B1 y + evalPoly1D C1 y) *
          (specT.denP : ℝ) * (s1 : ℝ) := by
        set P1 := evalPoly2D F1 a b + a * evalPoly1D A1 y + b * evalPoly1D B1 y + evalPoly1D C1 y
        set P2 := evalPoly2D F2 a b + a * evalPoly1D A2 y + b * evalPoly1D B2 y + evalPoly1D C2 y
        have hid : P1 * (specT.denP : ℝ) * (s1 : ℝ) - P2 * (spec.denP : ℝ) * (s1 : ℝ) =
            (specT.denP : ℝ) * ((s1 : ℝ) * P1 - (s2 : ℝ) * P2) := by
          linear_combination -P2 * hcrossR
        have hpos : 0 ≤ (specT.denP : ℝ) * ((s1 : ℝ) * P1 - (s2 : ℝ) * P2) :=
          mul_nonneg hd2R.le hnn
        linarith
      nlinarith
    -- Helper: |r * x| ≤ |r| * B when |x| ≤ B
    have habs_term : ∀ (r x B : ℝ), |x| ≤ B → -(|r| * B) ≤ r * x := fun r x B hB =>
      (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg r))).1
    have hy_pow_le : ∀ k ≤ 12, y ^ k * (Kd : ℝ) ^ 12 ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
      intro k hk
      have hpow : (Kd : ℝ) ^ 12 = (Kd : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hpow, ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyKd k) (by positivity)
    -- Bound 1: F difference
    have hsumF_eq : ∀ (ib ia acc : ℕ),
        checkStateLowerBoundOn.sumF s1 s2 F1 F2 ib ia acc =
          acc + ∑ j ∈ Finset.range (ia + 1),
            if j = 0 ∧ ib = 0 then 0
            else (s1 * get2D F1 j ib - s2 * get2D F2 j ib).natAbs := by
      intro ib ia
      induction ia with
      | zero =>
        intro acc
        unfold checkStateLowerBoundOn.sumF
        simp only [Nat.beq_refl, Bool.true_and, int_sub_eq, int_mul_eq, nat_add_eq]
        cases ib with
        | zero => simp [Nat.beq]
        | succ m => simp [Nat.beq]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumF
        dsimp only
        rw [ih]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.beq_eq, Bool.and_eq_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          false_and, ↓reduceIte, int_sub_eq, int_mul_eq, nat_add_eq]
        ring
    have hsumFAll_eq : ∀ (ib acc : ℕ), ib ≤ 8 →
        checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 ib acc =
          acc + ∑ j ∈ Finset.range (ib + 1), ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then 0
            else (s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs := by
      intro ib
      induction ib with
      | zero =>
        intro acc _
        unfold checkStateLowerBoundOn.sumFAll
        rw [hsumF_eq]
        simp
      | succ m ih =>
        intro acc hm
        unfold checkStateLowerBoundOn.sumFAll
        rw [ih _ (by omega), hsumF_eq]
        have h9 : Nat.sub 8 (Nat.add m 1) + 1 = 9 - (m + 1) := by
          simp only [nat_sub_eq, nat_add_eq]; omega
        rw [h9]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [nat_add_eq]
        ring
    have hF_bound : ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 -
        ((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℕ) : ℝ) * (Kd : ℝ) ^ 12 ≤
        ((s1 : ℝ) * evalPoly2D F1 a b - (s2 : ℝ) * evalPoly2D F2 a b) * (Kd : ℝ) ^ 12 := by
      rw [hsumFAll_eq 8 0 (le_refl 8), zero_add]
      have hF_exp : (s1 : ℝ) * evalPoly2D F1 a b - (s2 : ℝ) * evalPoly2D F2 a b =
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j := by
        rw [evalPoly2D_eq_sum hF1deg, evalPoly2D_eq_sum hF2deg, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        cases hg1 : listGet? F1 j <;> cases hg2 : listGet? F2 j
        · simp [evalPoly1D, get2D, hg1, hg2]
        · rename_i r2
          have hd2' : degLe1D r2 (8 - j) := fun k hk => by
            have hz := hF2deg k j (by omega); unfold get2D at hz; rwa [hg2] at hz
          rw [evalPoly1D_eq_sum hd2', show 8 - j + 1 = 9 - j by omega]
          simp only [evalPoly1D, zero_mul, mul_zero, zero_sub, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2, mul_zero, zero_sub]; push_cast; ring
        · rename_i r1
          have hd1' : degLe1D r1 (8 - j) := fun k hk => by
            have hz := hF1deg k j (by omega); unfold get2D at hz; rwa [hg1] at hz
          rw [evalPoly1D_eq_sum hd1', show 8 - j + 1 = 9 - j by omega]
          simp only [evalPoly1D, zero_mul, mul_zero, sub_zero, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2, mul_zero, sub_zero]; push_cast; ring
        · rename_i r1 r2
          have hd1' : degLe1D r1 (8 - j) := fun k hk => by
            have hz := hF1deg k j (by omega); unfold get2D at hz; rwa [hg1] at hz
          have hd2' : degLe1D r2 (8 - j) := fun k hk => by
            have hz := hF2deg k j (by omega); unfold get2D at hz; rwa [hg2] at hz
          rw [evalPoly1D_eq_sum hd1', evalPoly1D_eq_sum hd2', show 8 - j + 1 = 9 - j by omega]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2]; push_cast; ring
      rw [hF_exp]
      suffices hs : ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) -
          (∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ)) ≤
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j by
        have hcast : ((∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then 0 else (s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℕ) : ℝ) =
            ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
              if i = 0 ∧ j = 0 then (0 : ℝ)
              else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [hcast, ← sub_mul]
        exact mul_le_mul_of_nonneg_right hs (pow_nonneg hKdR.le 12)
      have hsplit : ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j =
          ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) +
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j := by
        rw [Finset.sum_range_succ' _ 8, Finset.sum_range_succ' _ 8]
        simp only [Nat.sub_zero, Finset.sum_range_succ' _ 8, pow_zero, mul_one, and_true,
          ↓reduceIte, Nat.succ_ne_zero, and_false]
        ring
      rw [hsplit]
      suffices hterms : ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            -(if i = 0 ∧ j = 0 then (0 : ℝ) else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ)) ≤
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j by
        simp only [Finset.sum_neg_distrib] at hterms; linarith
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · linarith
      · have hab_pow : |a ^ i * b ^ j| ≤ 1 := by
          rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hb]
          exact mul_le_one₀ (pow_le_one₀ (abs_nonneg a) ha1) (by positivity) (pow_le_one₀ hb hb1)
        have hcn : ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ) =
            |((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have := habs_term ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) (a ^ i * b ^ j) 1 hab_pow
        linarith
    -- Bound 2: sumY helper for A and B
    have hsumY_eq : ∀ (P1 P2 : Poly1DInt) (n : ℕ) (acc : ℤ),
        checkStateLowerBoundOn.sumY s1 s2 Kn Kd P1 P2 n acc =
          acc + ∑ k ∈ Finset.range n,
            ((s1 * get1D P1 k - s2 * get1D P2 k).natAbs : ℤ) * (Kn ^ k * Kd ^ (12 - k)) := by
      intro P1 P2 n
      induction n with
      | zero => intro acc; simp [checkStateLowerBoundOn.sumY]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumY
        rw [ih, Finset.sum_range_succ]
        simp only [int_add_eq, int_sub_eq, int_mul_eq, nat_sub_eq, intPow_eq, Int.ofNat_eq_natCast]
        ring
    have hA_bound : -((checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * (a * evalPoly1D A1 y) - (s2 : ℝ) * (a * evalPoly1D A2 y)) * (Kd : ℝ) ^ 12 := by
      rw [hsumY_eq, zero_add, evalPoly1D_eq_sum hA1deg, evalPoly1D_eq_sum hA2deg]
      have hlhs : ((s1 : ℝ) * (a * ∑ k ∈ Finset.range 6, (get1D A1 k : ℝ) * y ^ k) -
          (s2 : ℝ) * (a * ∑ k ∈ Finset.range 6, (get1D A2 k : ℝ) * y ^ k)) * (Kd : ℝ) ^ 12 =
          ∑ k ∈ Finset.range 6,
            ((s1 * get1D A1 k - s2 * get1D A2 k : ℤ) : ℝ) * (a * (y ^ k * (Kd : ℝ) ^ 12)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hlhs]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hyk_nn : 0 ≤ y ^ k * (Kd : ℝ) ^ 12 := mul_nonneg (pow_nonneg hy0 k) (pow_nonneg hKdR.le 12)
      have hbd : |a * (y ^ k * (Kd : ℝ) ^ 12)| ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [abs_mul, abs_of_nonneg hyk_nn]
        calc |a| * (y ^ k * (Kd : ℝ) ^ 12)
            ≤ 1 * (y ^ k * (Kd : ℝ) ^ 12) := mul_le_mul_of_nonneg_right ha1 hyk_nn
          _ = y ^ k * (Kd : ℝ) ^ 12 := one_mul _
          _ ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := hy_pow_le k (by omega)
      exact habs_term _ _ _ hbd
    have hB_bound : -((checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * (b * evalPoly1D B1 y) - (s2 : ℝ) * (b * evalPoly1D B2 y)) * (Kd : ℝ) ^ 12 := by
      rw [hsumY_eq, zero_add, evalPoly1D_eq_sum hB1deg, evalPoly1D_eq_sum hB2deg]
      have hlhs : ((s1 : ℝ) * (b * ∑ k ∈ Finset.range 5, (get1D B1 k : ℝ) * y ^ k) -
          (s2 : ℝ) * (b * ∑ k ∈ Finset.range 5, (get1D B2 k : ℝ) * y ^ k)) * (Kd : ℝ) ^ 12 =
          ∑ k ∈ Finset.range 5,
            ((s1 * get1D B1 k - s2 * get1D B2 k : ℤ) : ℝ) * (b * (y ^ k * (Kd : ℝ) ^ 12)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hlhs]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hyk_nn : 0 ≤ y ^ k * (Kd : ℝ) ^ 12 := mul_nonneg (pow_nonneg hy0 k) (pow_nonneg hKdR.le 12)
      have hbd : |b * (y ^ k * (Kd : ℝ) ^ 12)| ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [abs_of_nonneg (mul_nonneg hb hyk_nn)]
        calc b * (y ^ k * (Kd : ℝ) ^ 12)
            ≤ 1 * (y ^ k * (Kd : ℝ) ^ 12) := mul_le_mul_of_nonneg_right hb1 hyk_nn
          _ = y ^ k * (Kd : ℝ) ^ 12 := one_mul _
          _ ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := hy_pow_le k (by omega)
      exact habs_term _ _ _ hbd
    -- Bound 3: C difference (separating k = 0)
    have hsumC_eq : ∀ (n : ℕ) (acc : ℤ),
        checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd n acc =
          acc + ∑ k ∈ Finset.range n,
            ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1)).natAbs : ℤ) *
              (Kn ^ (k + 1) * Kd ^ (12 - (k + 1))) := by
      intro n
      induction n with
      | zero => intro acc; simp [checkStateLowerBoundOn.sumC]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumC
        rw [ih, Finset.sum_range_succ]
        simp only [int_add_eq, int_sub_eq, int_mul_eq, nat_add_eq, nat_sub_eq, intPow_eq,
          Int.ofNat_eq_natCast]
        ring
    have hC_bound : ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 -
        ((checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * evalPoly1D C1 y - (s2 : ℝ) * evalPoly1D C2 y) * (Kd : ℝ) ^ 12 := by
      rw [hsumC_eq, zero_add, evalPoly1D_eq_sum hC1deg, evalPoly1D_eq_sum hC2deg]
      have hlhs : ((s1 : ℝ) * ∑ k ∈ Finset.range 13, (get1D C1 k : ℝ) * y ^ k -
          (s2 : ℝ) * ∑ k ∈ Finset.range 13, (get1D C2 k : ℝ) * y ^ k) * (Kd : ℝ) ^ 12 =
          ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 +
          ∑ k ∈ Finset.range 12,
            ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1) : ℤ) : ℝ) * (y ^ (k + 1) * (Kd : ℝ) ^ 12) := by
        rw [Finset.sum_range_succ' _ 12, Finset.sum_range_succ' _ 12]
        simp only [pow_zero, mul_one, mul_add, sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
        have hsub : ∑ k ∈ Finset.range 12, (s1 : ℝ) * ((get1D C1 (k + 1) : ℝ) * y ^ (k + 1)) * (Kd : ℝ) ^ 12 -
            ∑ k ∈ Finset.range 12, (s2 : ℝ) * ((get1D C2 (k + 1) : ℝ) * y ^ (k + 1)) * (Kd : ℝ) ^ 12 =
            ∑ k ∈ Finset.range 12,
              ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1) : ℤ) : ℝ) * (y ^ (k + 1) * (Kd : ℝ) ^ 12) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        push_cast at hsub ⊢; linarith
      rw [hlhs]
      push_cast
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine add_le_add (le_refl _) (Finset.sum_le_sum fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hbd : |y ^ (k + 1) * (Kd : ℝ) ^ 12| ≤ (Kn : ℝ) ^ (k + 1) * (Kd : ℝ) ^ (11 - k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hy0 _) (pow_nonneg hKdR.le _))]
        simpa [show 12 - (k + 1) = 11 - k by omega] using hy_pow_le (k + 1) (by omega)
      exact habs_term _ _ _ hbd
    have herrR : ((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℕ) : ℝ) * (Kd : ℝ) ^ 12 +
        ((checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 : ℤ) : ℝ) +
        ((checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 : ℤ) : ℝ) +
        ((checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0 : ℤ) : ℝ) ≤
        (((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) +
         ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ)) * (Kd : ℝ) ^ 12 := by
      simp only [int_add_eq, int_sub_eq, int_mul_eq, intPow_eq, Int.ofNat_eq_natCast] at herr
      have h1 : (((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℤ) * Kd ^ 12 +
          checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 +
          (checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 +
           checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0) : ℤ) : ℝ) ≤
          ((((s1 * get2D F1 0 0 - s2 * get2D F2 0 0) + (s1 * get1D C1 0 - s2 * get1D C2 0)) * Kd ^ 12 : ℤ) : ℝ) := by
        exact_mod_cast herr
      push_cast at h1 ⊢; linarith
    linarith
  unfold evalFull
  linarith

/-! ## Section 4: 0-BnB 3-Vertex Affine Tail Soundness (`checkTail3D`, `y ≥ K`) -/

private lemma binom12_eq_choose : ∀ n k : ℕ, binom12 n k = Nat.choose n k
  | n, 0 => by simp [binom12]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    simp only [binom12, Nat.choose_succ_succ, binom12_eq_choose n k, binom12_eq_choose n (k + 1),
      nat_add_eq]

private lemma foldTailEp3s_sound {K : RatQ} (hKd : 0 < K.den) :
    ∀ (es : List Ep3Spec) (C : Poly1DInt) (d : ℕ) (C_tail : Poly1DInt) (denT : ℕ),
      0 < d → degLe1D C 12 →
      foldTailEp3s C d K es = some (C_tail, denT) →
      0 < denT ∧ d ∣ denT ∧ degLe1D C_tail 12 ∧
      ∀ y : ℝ, evalRatQ K ≤ y →
        (evalPoly1D C_tail y - evalPoly1D C_tail (evalRatQ K)) / (denT : ℝ) ≤
        (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) +
        (evalEp3s es y - evalEp3s es (evalRatQ K))
  | [], C, d, C_tail, denT, hd, hC, hg => by
    simp only [foldTailEp3s, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨hd, dvd_refl d, hC, fun y _ => by simp [evalEp3s]⟩
  | e :: es, C, d, C_tail, denT, hd, hC, hg => by
    unfold foldTailEp3s at hg
    by_cases hbad : (Nat.beq e.t.den 0 || Nat.beq e.wDen 0) = true
    · rw [if_pos hbad] at hg; exact absurd hg (by simp)
    · rw [if_neg hbad] at hg
      have hnb : e.t.den ≠ 0 ∧ e.wDen ≠ 0 := by
        simp only [Bool.or_eq_true, not_or] at hbad
        exact ⟨nat_ne_of_beq_ne_true hbad.1, nat_ne_of_beq_ne_true hbad.2⟩
      have het : 0 < e.t.den := by omega
      have hwd : 0 < e.wDen := by omega
      by_cases hskip : (Nat.beq e.wNum 0 || !ratLe e.t K) = true
      · rw [if_pos hskip] at hg
        obtain ⟨hdT, hdvd, hCT, hle⟩ := foldTailEp3s_sound hKd es C d C_tail denT hd hC hg
        refine ⟨hdT, hdvd, hCT, fun y hy => (hle y hy).trans ?_⟩
        simp only [evalEp3s, List.map_cons, List.sum_cons]
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
        rcases hskip with hw0 | hgt
        · have hwz : e.wNum = 0 := Nat.eq_of_beq_eq_true hw0
          simp [hwz]
        · have hnotle : ¬(evalRatQ e.t ≤ evalRatQ K) := by
            rw [← ratLe_iff het hKd]; simp [hgt]
          have hKlt : evalRatQ K - evalRatQ e.t ≤ 0 := by linarith
          rw [max_eq_left hKlt]
          have hnn : 0 ≤ ((e.wNum : ℝ) / (e.wDen : ℝ)) * (max 0 (y - evalRatQ e.t)) ^ 3 :=
            mul_nonneg (by positivity) (pow_nonneg (le_max_left 0 _) 3)
          linarith
      · rw [if_neg hskip] at hg
        have htLeK : evalRatQ e.t ≤ evalRatQ K := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hskip
          rw [← ratLe_iff het hKd]
          cases hq : ratLe e.t K
          · exact absurd hq hskip.2
          · rfl
        set td := e.t.den
        set td2 := Nat.mul td td
        set td3 := Nat.mul td2 td
        set de := Nat.mul e.wDen td3
        have hde : 0 < de := by simp only [de, td3, td2, td, nat_mul_eq]; positivity
        set g := Nat.gcd d de
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left de hd
        set sC := Nat.div de g
        set sE := Nat.div d g
        have hsCpos : 0 < sC := Nat.div_pos (Nat.le_of_dvd hde (Nat.gcd_dvd_right d de)) hgpos
        set d' := Nat.mul d sC
        have hd' : 0 < d' := Nat.mul_pos hd hsCpos
        have hd'_eq : d * sC = de * sE := by
          have h1 : g * sC = de := Nat.mul_div_cancel' (Nat.gcd_dvd_right d de)
          have h2 : g * sE = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d de)
          have h3 : g * (d * sC) = g * (de * sE) := by
            calc g * (d * sC) = d * (g * sC) := by ring
              _ = d * de := by rw [h1]
              _ = de * (g * sE) := by rw [h2]; ring
              _ = g * (de * sE) := by ring
          exact Nat.eq_of_mul_eq_mul_left hgpos h3
        set C1 := if Nat.beq sC 1 then C else scale1D (Int.ofNat sC) C
        set fac := Int.ofNat (Nat.mul e.wNum sE)
        set tn := e.t.num
        set tn2 := Int.mul tn tn
        set tn3 := Int.mul tn2 tn
        set tdI := Int.ofNat td; set td2I := Int.ofNat td2; set td3I := Int.ofNat td3
        set C2 := addMonom1D C1 0 (Int.mul fac (Int.neg tn3))
        set C3 := addMonom1D C2 1 (Int.mul fac (Int.mul 3 (Int.mul tdI tn2)))
        set C4 := addMonom1D C3 2 (Int.mul fac (Int.mul (-3) (Int.mul td2I tn)))
        set C5 := addMonom1D C4 3 (Int.mul fac td3I)
        have hdeg5 : degLe1D C5 12 := by
          intro k hk
          dsimp only [C5, C4, C3, C2]
          rw [get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero]
          dsimp only [C1]
          split_ifs
          · exact hC k hk
          · rw [get1D_scale1D, hC k hk]; ring
        obtain ⟨hdT, hdvd, hCT, hle⟩ := foldTailEp3s_sound hKd es C5 d' C_tail denT hd' hdeg5 hg
        refine ⟨hdT, dvd_trans ⟨sC, rfl⟩ hdvd, hCT, fun y hy => (hle y hy).trans ?_⟩
        have hC5_ev : ∀ z : ℝ, evalPoly1D C5 z / (d' : ℝ) =
            evalPoly1D C z / (d : ℝ) + ((e.wNum : ℝ) / (e.wDen : ℝ)) * (z - evalRatQ e.t) ^ 3 := by
          intro z
          have hC1_ev : evalPoly1D C1 z = (sC : ℝ) * evalPoly1D C z := by
            dsimp only [C1]
            split_ifs with hs1
            · have := Nat.eq_of_beq_eq_true hs1; rw [this]; simp
            · rw [evalPoly1D_scale1D]; simp [Int.ofNat_eq_natCast]
          dsimp only [C5, C4, C3, C2]
          simp only [evalPoly1D_addMonom1D, hC1_ev, pow_zero, pow_one, mul_one, evalRatQ,
            fac, tn3, tn2, tn, td3I, td2I, tdI, td3, td2, td,
            int_mul_eq, int_neg_eq, nat_mul_eq, Int.ofNat_eq_natCast]
          have hdR : (d : ℝ) ≠ 0 := by positivity
          have hsCR : (sC : ℝ) ≠ 0 := by positivity
          have hwdR : (e.wDen : ℝ) ≠ 0 := by positivity
          have htdR : (e.t.den : ℝ) ≠ 0 := by positivity
          have hd'R : (d' : ℝ) = (d : ℝ) * (sC : ℝ) := by exact_mod_cast rfl
          have hcross : (d : ℝ) * (sC : ℝ) = (e.wDen : ℝ) * (e.t.den : ℝ) ^ 3 * (sE : ℝ) := by
            have : (d : ℝ) * (sC : ℝ) = (de : ℝ) * (sE : ℝ) := by exact_mod_cast hd'_eq
            rw [this]; simp only [de, td3, td2, td, nat_mul_eq]; push_cast; ring
          rw [hd'R]; push_cast
          field_simp [hdR, hsCR, hwdR, htdR]
          linear_combination -(e.wNum : ℝ) * ((e.t.den : ℝ) * z - (e.t.num : ℝ)) ^ 3 * hcross
        have hev_diff : (evalPoly1D C5 y - evalPoly1D C5 (evalRatQ K)) / (d' : ℝ) =
            (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) +
            ((e.wNum : ℝ) / (e.wDen : ℝ)) * ((y - evalRatQ e.t) ^ 3 - (evalRatQ K - evalRatQ e.t) ^ 3) := by
          have h1 := hC5_ev y; have h2 := hC5_ev (evalRatQ K)
          linarith [show (evalPoly1D C5 y - evalPoly1D C5 (evalRatQ K)) / (d' : ℝ) =
            evalPoly1D C5 y / (d' : ℝ) - evalPoly1D C5 (evalRatQ K) / (d' : ℝ) by ring,
            show (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) =
            evalPoly1D C y / (d : ℝ) - evalPoly1D C (evalRatQ K) / (d : ℝ) by ring]
        rw [hev_diff]
        simp only [evalEp3s, List.map_cons, List.sum_cons,
          max_eq_right (show 0 ≤ y - evalRatQ e.t by linarith),
          max_eq_right (show 0 ≤ evalRatQ K - evalRatQ e.t by linarith)]
        linarith

private abbrev tailCoeff (Kn Kd : ℤ) (P : Poly1DInt) (j : ℕ) : ℤ :=
  checkTail3D.go Kn Kd P j (Nat.sub 13 j) 0

/-- Binomial Taylor expansion for any degree `≤ 12` polynomial at `K = Kn / Kd`:
`Kd^12 * (P(K + δ) - P(K)) = ∑_{j=1}^{12} (tailCoeff Kn Kd P j) * Kd^j * δ^j`. -/
private lemma taylor12_identity {P : Poly1DInt} (hP : degLe1D P 12) (Kn : ℤ) {KdN : ℕ}
    (hKd : 0 < KdN) (δ : ℝ) :
    let K : ℝ := (Kn : ℝ) / (KdN : ℝ)
    (KdN : ℝ) ^ 12 * (evalPoly1D P (K + δ) - evalPoly1D P K) =
      ∑ j ∈ Finset.range 12,
        ((tailCoeff Kn (Int.ofNat KdN) P (j + 1) : ℤ) : ℝ) *
          (KdN : ℝ) ^ (j + 1) * δ ^ (j + 1) := by
  intro K
  have hKdR : (KdN : ℝ) ≠ 0 := by positivity
  -- Identify checkTail3D.go as sum over step ∈ range n
  have hgo : ∀ (j n : ℕ) (acc : ℤ),
      checkTail3D.go Kn (Int.ofNat KdN) P j n acc =
        acc + ∑ step ∈ Finset.range n,
          get1D P (j + step) * (Nat.choose (j + step) j : ℤ) *
            (Kn ^ step * (KdN : ℤ) ^ (12 - (j + step))) := by
    intro j n
    induction n with
    | zero => intro acc; simp [checkTail3D.go]
    | succ step ih =>
      intro acc
      unfold checkTail3D.go
      rw [ih, Finset.sum_range_succ]
      simp only [int_add_eq, int_mul_eq, nat_add_eq, nat_sub_eq, binom12_eq_choose, intPow_eq,
        Int.ofNat_eq_natCast, Nat.add_sub_cancel_left]
      ring
  have htcoeff_eq : ∀ j ∈ Finset.range 12,
      ((tailCoeff Kn (Int.ofNat KdN) P (j + 1) : ℤ) : ℝ) * (KdN : ℝ) ^ (j + 1) =
      (KdN : ℝ) ^ 12 * ∑ k ∈ Finset.range 13,
        (get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [tailCoeff]
    rw [hgo (j + 1) (Nat.sub 13 (j + 1)) 0, zero_add]
    have hsub13 : Nat.sub 13 (j + 1) = 12 - j := by simp only [nat_sub_eq]; omega
    rw [hsub13]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    have hfilter : ∑ k ∈ Finset.range 13,
          (KdN : ℝ) ^ 12 * ((get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1))) =
        ∑ k ∈ (Finset.range 13).filter (fun k => j + 1 ≤ k),
          (KdN : ℝ) ^ 12 * ((get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1))) := by
      have hsub := Finset.filter_subset (fun k => j + 1 ≤ k) (Finset.range 13)
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      simp only [Finset.mem_filter, hk, true_and, not_le] at hnot
      simp [Nat.choose_eq_zero_of_lt hnot]
    rw [hfilter]
    refine Finset.sum_nbij' (fun step => (j + 1) + step) (fun k => k - (j + 1)) ?_ ?_ ?_ ?_ ?_
    · intro step hstep; rw [Finset.mem_range] at hstep; rw [Finset.mem_filter, Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
    · intro step _; omega
    · intro k hk; rw [Finset.mem_filter] at hk; omega
    · intro step hstep
      rw [Finset.mem_range] at hstep
      simp only [Nat.add_sub_cancel_left, K, div_pow]
      have hpow : (KdN : ℝ) ^ 12 = (KdN : ℝ) ^ step * (KdN : ℝ) ^ (12 - (j + 1 + step)) * (KdN : ℝ) ^ (j + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hKdR]
  rw [evalPoly1D_eq_sum hP (K + δ), evalPoly1D_eq_sum hP K]
  have hexp : ∑ k ∈ Finset.range 13, (get1D P k : ℝ) * (K + δ) ^ k =
      ∑ j ∈ Finset.range 13, (∑ k ∈ Finset.range 13,
        (get1D P k : ℝ) * (Nat.choose k j : ℝ) * K ^ (k - j)) * δ ^ j := by
    have h1 : ∑ k ∈ Finset.range 13, (get1D P k : ℝ) * (K + δ) ^ k =
        ∑ k ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          (get1D P k : ℝ) * (Nat.choose k j : ℝ) * K ^ (k - j) * δ ^ j := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [add_comm K δ, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ 13 by omega))]
      · refine Finset.sum_congr rfl fun j _ => by ring
      · intro j _ hnot
        rw [Finset.mem_range] at hnot
        have hlt : k < j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hexp, Finset.sum_range_succ' _ 12]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, add_sub_cancel_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_assoc, ← htcoeff_eq j hj]

/-- Soundness of the 0-BnB 3-vertex affine tail checker `checkTail3D`. -/
theorem checkTail3D_sound {spec : Poly3DSpec} (hok : checkTail3D spec = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ spec.K ≤ y →
      evalFull spec a b (evalRatQ spec.K) ≤ evalFull spec a b y := by
  unfold checkTail3D at hok
  by_cases hnotwf : (!checkSpecWF spec) = true
  · rw [if_pos hnotwf] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hnotwf] at hok
    dsimp only at hok
    have hwf : checkSpecWF spec = true := by
      cases h : checkSpecWF spec <;> simp_all
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    obtain ⟨⟨⟨⟨⟨⟨hdP, hKd⟩, _⟩, _⟩, hAdeg⟩, hBdeg⟩, hCdeg⟩ := hwf
    have hA0 := degLe1D_yTermsToDense hAdeg
    have hB0 := degLe1D_yTermsToDense hBdeg
    have hC0 := degLe1D_yTermsToDense hCdeg
    cases hft : foldTailEp3s (yTermsToDense spec.cTerms) spec.denP spec.K spec.ep3s with
    | none => rw [hft] at hok; exact absurd hok Bool.false_ne_true
    | some p =>
      rw [hft] at hok
      obtain ⟨C_tail, denT⟩ := p
      dsimp only at hok
      obtain ⟨hdT, hdvd, hCTdeg, hCT_le⟩ := foldTailEp3s_sound hKd spec.ep3s
        (yTermsToDense spec.cTerms) spec.denP C_tail denT hdP hC0 hft
      set scN := Nat.div denT spec.denP
      have hsc_eq : spec.denP * scN = denT := Nat.mul_div_cancel' hdvd
      set A_tail := scale1D (Int.ofNat scN) (yTermsToDense spec.aTerms)
      set B_tail := scale1D (Int.ofNat scN) (yTermsToDense spec.bTerms)
      have hATdeg : degLe1D A_tail 12 := fun k hk => by
        rw [get1D_scale1D, hA0 k (by omega)]; ring
      have hBTdeg : degLe1D B_tail 12 := fun k hk => by
        rw [get1D_scale1D, hB0 k (by omega)]; ring
      -- Extract all 12 checks from checkJ
      have hcheckJ : ∀ m : ℕ,
          checkTail3D.checkJ C_tail A_tail B_tail (tailCoeff spec.K.num (Int.ofNat spec.K.den)) m = true →
          ∀ j < m,
            let aj := tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1)
            let bj := tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1)
            let cj := tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1)
            0 ≤ cj - aj ∧ 0 ≤ cj + aj ∧ 0 ≤ cj + bj := by
        intro m
        induction m with
        | zero => intro _ j hj; omega
        | succ m ih =>
          intro hm j hj
          unfold checkTail3D.checkJ at hm
          simp only [Bool.and_eq_true, intLe_iff, int_sub_eq, int_add_eq, nat_add_eq] at hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ih hm.2 j hlt
          · exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2⟩
      have hall := hcheckJ 12 hok
      intro a b y hab hb hy
      set K := evalRatQ spec.K
      set δ := y - K
      have hδ : 0 ≤ δ := by linarith
      have hyK : y = K + δ := by ring
      -- Convex combination of T₀ vertices (-1, 0), (1, 0), (0, 1)
      have ha1 : a + b ≤ 1 := by linarith [le_abs_self a]
      have ha2 : -a + b ≤ 1 := by linarith [neg_le_abs a]
      have hlam1 : 0 ≤ (1 - a - b) / 2 := by linarith
      have hlam2 : 0 ≤ (1 + a - b) / 2 := by linarith
      have htail_nn : 0 ≤ (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
          b * (evalPoly1D B_tail y - evalPoly1D B_tail K) +
          (evalPoly1D C_tail y - evalPoly1D C_tail K)) / (denT : ℝ) := by
        have hdTR : (0 : ℝ) < (denT : ℝ) := by exact_mod_cast hdT
        have hKd12 : (0 : ℝ) < (spec.K.den : ℝ) ^ 12 := by positivity
        refine div_nonneg ?_ hdTR.le
        suffices hmul : 0 ≤ (spec.K.den : ℝ) ^ 12 *
            (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
             (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) by
          rw [hyK]; nlinarith
        have hAt := taylor12_identity hATdeg spec.K.num hKd δ
        have hBt := taylor12_identity hBTdeg spec.K.num hKd δ
        have hCt := taylor12_identity hCTdeg spec.K.num hKd δ
        dsimp only at hAt hBt hCt
        have hcomb : (spec.K.den : ℝ) ^ 12 *
            (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
             (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) =
            ∑ j ∈ Finset.range 12,
              ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
               a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
               b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ)) *
              (spec.K.den : ℝ) ^ (j + 1) * δ ^ (j + 1) := by
          have h1 : (spec.K.den : ℝ) ^ 12 *
              (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
               b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
               (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) =
              a * ((spec.K.den : ℝ) ^ 12 * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K)) +
              b * ((spec.K.den : ℝ) ^ 12 * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K)) +
              ((spec.K.den : ℝ) ^ 12 * (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) := by ring
          have hKdef : K = (spec.K.num : ℝ) / (spec.K.den : ℝ) := rfl
          rw [h1, hKdef, hAt, hBt, hCt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcomb]
        refine Finset.sum_nonneg fun j hj => ?_
        rw [Finset.mem_range] at hj
        obtain ⟨h1, h2, h3⟩ := hall j hj
        have h1r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) -
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) := by exact_mod_cast h1
        have h2r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) := by exact_mod_cast h2
        have h3r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) := by exact_mod_cast h3
        have haff : 0 ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
            b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) := by
          have hid : (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
              a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
              b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) =
              ((1 - a - b) / 2) * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) -
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ)) +
              ((1 + a - b) / 2) * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ)) +
              b * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ)) := by ring
          rw [hid]; positivity
        positivity
      -- Relate A_tail / denT = A0 / denP and B_tail / denT = B0 / denP
      have hAB_eq : (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
          b * (evalPoly1D B_tail y - evalPoly1D B_tail K)) / (denT : ℝ) =
          (a * (evalYTerms spec.aTerms y - evalYTerms spec.aTerms K) +
           b * (evalYTerms spec.bTerms y - evalYTerms spec.bTerms K)) / (spec.denP : ℝ) := by
        simp only [A_tail, B_tail, evalPoly1D_scale1D, evalPoly1D_yTermsToDense]
        have hdPR : (spec.denP : ℝ) ≠ 0 := by positivity
        have hscR : (scN : ℝ) ≠ 0 := by
          have : 0 < scN := by
            by_contra h0; push Not at h0
            have : scN = 0 := by omega
            rw [this, mul_zero] at hsc_eq; omega
          positivity
        have hdTR : (denT : ℝ) = (spec.denP : ℝ) * (scN : ℝ) := by exact_mod_cast hsc_eq.symm
        rw [hdTR]; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hdPR, hscR]
      have hC_diff := hCT_le y hy
      rw [evalPoly1D_yTermsToDense, evalPoly1D_yTermsToDense] at hC_diff
      unfold evalFull
      linarith [show (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
          b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) -
          (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms K +
          b * evalYTerms spec.bTerms K + evalYTerms spec.cTerms K) / (spec.denP : ℝ) =
          (a * (evalYTerms spec.aTerms y - evalYTerms spec.aTerms K) +
           b * (evalYTerms spec.bTerms y - evalYTerms spec.bTerms K)) / (spec.denP : ℝ) +
          (evalYTerms spec.cTerms y - evalYTerms spec.cTerms K) / (spec.denP : ℝ) by ring,
          show (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
            b * (evalPoly1D B_tail y - evalPoly1D B_tail K) +
            (evalPoly1D C_tail y - evalPoly1D C_tail K)) / (denT : ℝ) =
            (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail y - evalPoly1D B_tail K)) / (denT : ℝ) +
            (evalPoly1D C_tail y - evalPoly1D C_tail K) / (denT : ℝ) by ring]

/-! ## Section 5: Master Soundness Theorems (`checkPanel3D_sound`, `poly3D_cert_sound`) -/

/-- Soundness of `checkPanel3D` on `T₀ × [panel.ya, panel.yb]`. -/
theorem checkPanel3D_sound {spec : Poly3DSpec} {panel : PanelCert3D}
    (hok : checkPanel3D spec panel = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ panel.ya ≤ y → y ≤ evalRatQ panel.yb →
      0 ≤ evalFull spec a b y := by
  unfold checkPanel3D at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hok
  obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hya0⟩, _⟩, hlb⟩, htree⟩ := hok
  obtain ⟨_, hwfT, hle⟩ := checkStateLowerBoundOn_sound hlb
  intro a b y hab hb hy1 hy2
  have hy0 : 0 ≤ y := by
    have : (0 : ℝ) ≤ evalRatQ panel.ya := div_nonneg (by exact_mod_cast hya0) (by positivity)
    linarith
  have h1 := checkSplitTree_sound hwfT panel.tree baseLines panel.ya panel.yb hya hyb htree
    a b y (inBase_halfplanes hab hb) hy1 hy2
  exact h1.trans (hle a b y hab hb hy0 hy2)

/-- **Master `Poly3D` soundness theorem**: if `checkPoly3D spec cert = true`, then
`evalFull spec a b y ≥ 0` on ALL of `T₀ × [0, ∞)` (`|a| + b ≤ 1`, `0 ≤ b`, `0 ≤ y`). -/
theorem poly3D_cert_sound {spec : Poly3DSpec} {cert : Poly3DCert}
    (hok : checkPoly3D spec cert = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y → 0 ≤ evalFull spec a b y := by
  unfold checkPoly3D at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hlb, htail⟩, htree⟩ := hok
  obtain ⟨hwf, hwfT, hle⟩ := checkStateLowerBoundOn_sound hlb
  have hKd : 0 < spec.K.den := by
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    exact hwf.1.1.1.1.1.2
  have hK0 : 0 ≤ evalRatQ spec.K := by
    simp only [checkSpecWF, Bool.and_eq_true, intLe_iff] at hwf
    exact div_nonneg (by exact_mod_cast hwf.1.1.1.1.2) (by positivity)
  have hzero : evalRatQ ⟨0, 1⟩ = 0 := by simp [evalRatQ]
  intro a b y hab hb hy0
  rcases le_total y (evalRatQ spec.K) with hyK | hKy
  · have h1 := checkSplitTree_sound hwfT cert.tree baseLines ⟨0, 1⟩ spec.K (by norm_num) hKd htree
      a b y (inBase_halfplanes hab hb) (by rw [hzero]; exact hy0) hyK
    exact h1.trans (hle a b y hab hb hy0 hyK)
  · have h1 := checkSplitTree_sound hwfT cert.tree baseLines ⟨0, 1⟩ spec.K (by norm_num) hKd htree
      a b (evalRatQ spec.K) (inBase_halfplanes hab hb) (by rw [hzero]; exact hK0) (le_refl _)
    have h2 := hle a b (evalRatQ spec.K) hab hb hK0 (le_refl _)
    have h3 := checkTail3D_sound htail a b y hab hb hKy
    linarith

end YuQ9.Cert.Poly3D


