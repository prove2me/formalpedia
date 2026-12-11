-- Prove2me | Definitions.hex_de.hex_fe.Def_GRHPackT251
-- name    : GRHPackT251
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:58:59.382057+00:00
-- url     : https://prove2.me/theorems/defe06cb-2d06-5fe0-b120-bd5d15459539
-- title:
--   Definitions bundle GRHPackT251 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 8 declarations of that development: 1 definition and 7 theorems. The definitions and types are `GRHPack.Space.algFormEquiv`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.FinitePlaceDensity`, `Lib.Adelic.CuspForms.AlgebraicForms`, `New.DiscreteSeries.MinorExpansion`, `New.Filling.StandardLevel`.
--
--   **Imports.** It imports the bundles `GRHPackT188`, `GRHPackT189`, `GRHPackT216`, `GRHPackT233` and `GRHPackT234` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT267` and `GRHPackT268`; the proofs of `GRHPack.Filling.sum_frequencies_le` and `GRHPack.Filling.volume_nonunits_le`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT251 (b87c2faf-5f2f-5d1b-bc2f-6e5ad4c1856f).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Order.SetNotation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Germ
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_cf.hex_cf.Def_GRHPackT188
import Definitions.hex_82.hex_80.Def_GRHPackT189
import Definitions.hex_ef.hex_7b.Def_GRHPackT216
import Definitions.hex_73.hex_d1.Def_GRHPackT233
import Definitions.hex_03.hex_a5.Def_GRHPackT234

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.Adeles.FinitePlaceDensity
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.hasFiniteType_of_isLevel _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.complexPlace _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHermUnitComplexBesselIndexJ₁ _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStdProdHomStdSpace _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isHermInvolution_J₁ _root_.GRHPack.isOpen_ker_cycCharMod _root_.GRHPack.isProper_pi _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁ _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.det_paddedLeading _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.FinPlace.mem_comap _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsFreeEntry₀ _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsScalarFrame _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.boxProd_vacElem _root_.GRHPack.Space.conj_petersson _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.firstMinimum_le_one _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.below_comap _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detFin _root_.GRHPack.dsCoeff_neg _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameMatrix_liftUnitri _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.levelGU_inf_one _root_.GRHPack.linkMatrix_mulVec _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_localNorm _root_.GRHPack.norm_unitary_fst _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.stdForm_homSigns _root_.GRHPack.submatrix_id_mul _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.translatePairing _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

Part of: Siegel's formula for representing a number by a hermitian form; local density bounds (known
result; see Lib.SiegelWeil.OneVector.OneVector).

This file: Product of completions at finite set S: projection, section, measure, modulus, product
formula. Finite place as one ring: volumes, content moments, cone mass bound, slab densities. -/

open _root_.Function _root_.Pi _root_.Sum _root_.ENNReal _root_.Fintype _root_.GRHPack.stdLattice _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.GRHPack.Place _root_.Pointwise _root_.Ring
  _root_.GRHPack.SemilocalField _root_.GRHPack.Set _root_.Set _root_.Valued _root_.MeasureTheory.Measure _root_.NumberField.FinitePlace

attribute [instance 90] Place.toIsTopologicalRing Place.toLocallyCompactSpace instStarMulForall

variable {E : Type} [Field E] [CMType E] (S : Finset (FinPlace E)) (μ : ℕ)
  [h : S.StarStable]

omit [S.StarStable] in
lemma genIndex_eq_inv_prod_norm (x : LocProd S) : genIndex x = (∏ w, ‖x w‖)⁻¹ := by
  obtain h | ⟨u, rfl⟩ := em' (IsUnit x)
  simp_all [genIndex.map_nonunit, Pi.isUnit_iff, Finset.prod_eq_zero_iff.2]
  simpa [← distribHaarChar_mul, volume_pi_pi, genIndex_eq_inv_distribHaarChar,
    ↓genIndex_eq_inv_norm] using congr($((distribHaarChar_mul _ u⁻¹ _).trans congr(volume
    $(piMap_image_univ_pi (MulEquiv.piUnits u⁻¹ · • ·) (SetLike.coe <| LocInt ·.1)))).toReal)

omit h in
/-- Product formula inequality: for a nonzero S-integer y, the square root of the generalised
index [R : yR], R the integers at S, is at most the product of |y|_v over the infinite
places. -/
lemma sqrt_genIndex_le_prod_norm {y} (h : y ≠ 0 ∧
  y ∈ Filling.ratIntegralOff S) : √(genIndex (ratToPlaces S y)) ≤ ∏ v, ‖Φ v y‖ := by
  erw [Real.sqrt_le_left (by positivity), ← Finset.prod_pow, ← abs_norm_eq_prod_norm_sq,
    genIndex_eq_inv_prod_norm, S.prod_coe_sort (‖(y : 𝔸f E) ·‖)]
  refine inv_le_of_inv_le₀ ?_ ((Finset.prod_le_prod_of_subset_of_le_one₀ le_sup_left ?_ ?_).trans'
    (.trans (mod_cast (prod_eq_inv_abs_norm ?_).ge) ((finprod_comp_equiv
    equivHeightOneSpectrum.symm).ge.trans_eq (finprod_eq_prod_of_mulSupport_toFinset_subset _
    ((hasFiniteMulSupport ?_).preimage ?_) le_sup_right)))) <;> simp_all [mem_integralOff]

attribute [local simp] isCompact_O SemilocalField.volume_O

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] (u : Aˣ) {ι : Type}
  [Fintype ι] {p : ι → A} {i : ι} {κ : Type} [Fintype κ] {s μ : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  {g : Aˣ} {c : T.G}

lemma IntegralPlace.unitaryLevel_open_compact {J : Matrix ι ι A} :
  (∀ {g}, (unitaryLevel R g J).IsOpen) ∧ IsCompact (unitaryLevel R 1 J : Set (U J)) :=
  ⟨(isOpen_intGL isOpen_O).preimage_val.and isOpen_O.matrix.preimage_of_continuous,
  unitaryLevel_one.substr ((isCompact_intGL isCompact_O).preimage_val (isClosed_U J))⟩

/-- Let h(u, ·) be the z-coordinate, vanishing at u; β the z-coordinate of e, v = e − z, ς =
h(v,e) − τ(h(e,e) − h(z,z)). Then g = 1 + β⁻¹(βu h(v, ·) − (v + ςu) h(u, ·)) is unitary (β⁻¹
= 0 for non-units), in U(V_ϱ) if e ∈ V_ϱ, and ge = z if h(e,e) = h(z,z), β a unit. -/
lemma IntegralPlace.exists_eichler_orbitPoint_eq {T :
  𝔰.Form A} {e} [IsHermUnit T.splitGram] {u} : let l := 𝔰.besselFrame 𝔰.top; let z := Pi.single l 1
    let h x y := star x ⬝ᵥ T.splitGram *ᵥ y; star u ᵥ* T.splitGram = z ∧ u l = 0 → ∃ k,
    let g :=
      U.of IsHermUnit.isUnit (1 + (e l)⁻¹ʳ • (vecMulVec (e l • u) (star (e - z) ᵥ* T.splitGram) -
      vecMulVec (e - z + (h (e - z) e - P.τ * (h e e - h z z)) • u) (star u ᵥ* T.splitGram))) k
    ((∀ i, floorOf i < 𝔰.ϱ → e i = 0) → g ∈ T.GT 𝔰.ϱ) ∧ (h e e = h z z → IsUnit (e l) →
    orbitPoint 𝔰.top g = e) := fun ⟨a, b⟩ ↦ by
  refine ⟨?_, fun k ↦ mem_floorGroup.2 ?_, fun k _ ↦ orbitPoint_eq_iff.2 ?_⟩
  any_goals simp [ext_iff_mulVec, ← mulVec_mulVec, IsHermUnit.conjTranspose_eq, vecMulVec_mulVec,
    star_vecMul, star_form, ← dotProduct_mulVec, ↓op_smul_eq_smul, -mulVec_single, -Pi.star_single,
    mulVec_sub, ((dotProduct_mulVec ..).trans congr($a ⬝ᵥ ·)),
    ← star_form IsHermUnit.conjTranspose_eq u]; intros; match_scalars <;> grind [inverse_non_unit,
    besselFrame_last]
  simp [*, vecMulVec_apply]

lemma IntegralPlace.measurableSet_unitaryLevel : MeasurableSet (unitaryLevel R g T.splitGram :
  Set T.G) := unitaryLevel_open_compact.1.measurableSet

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.CuspForms.AlgebraicForms
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_torsionBy _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsPullbackVia _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms on a definite unitary group are algebraic modular forms; integrals become class
sums. -/
seal Finset.univ Finset.sum Finset.prod

attribute [-simp] Fintype.card_pi

variable {E n} [Field E] [CMType E] [Fintype n] {κ}
  {e : NumberField.InfinitePlace E → ℤ} {l s} {V : Space E n s} [i : V.IsStd] {φ : AlgForm n κ e}
  (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e)

namespace Space

open _root_.GRHPack.Subgroup _root_.Subgroup

attribute [local simp] dsKernel algFormCoeff_apply realConv typeKernel gramForm_highestVector_self
  mul_assoc schur_orthogonality

include h

variable (V)

attribute [local simp] _root_.GRHPack.Space.toAlgForm_formRep
/-- For V standard, l twice the Harish-Chandra parameter of (κ, e) and K a subgroup of G_f, the
isomorphism φ ↦ F_φ from K-fixed algebraic forms to K-fixed forms of type e_l. -/
noncomputable def algFormEquiv K : levelSpace (algFormRep κ e) K ≃ₗ[ℂ] levelSpace (V.formRep
  (typeKernel l s)) K := (V.toAlgForm h).symm.ofSubmodules _ _ (by ext; simp [↓← toAlgForm_formRep])

end Space

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.DiscreteSeries.MinorExpansion
attribute [-instance] _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInvolutiveStarFinPlace _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceLocField _root_.GRHPack.instMeasurableSpace𝔸f _root_.GRHPack.instMeasureSpaceLocField _root_.GRHPack.instMeasureSpace𝔸f _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNormedSpaceComplexSubmoduleElem _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instStarRing𝔸f _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.inverse_star_unit _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Second-order expansion of log principal minors near 1 with absolute error constants. -/

open _root_.Ring _root_.GRHPack.Matrix _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.Complex _root_.intervalIntegral

variable {n} [Fintype n] {P Q X Y : Matrix n n ℂ} {ε h} {l : @HCParam n ε} {δ c : ℝ}
attribute [local simp] mul_add add_mul mul_assoc lie_def IsIdempotentElem.eq
  IsIdempotentElem.mul_self_mul IsStarProjection.isIdempotentElem principalMinor_eq_det coordProj

/-- For orthogonal projections P, Q and Hilbert–Schmidt norms, let ‖X‖ ≤ δ ≤ ½, tr([P,Q]Y) = 0,
‖[P,X]−Y‖ ≤ δc, ‖Y‖, ‖Q−P‖ ≤ c. Then det(1+PX) = exp(tr(Q·lg X) − ¼tr Y² + r) with |r| ≤
100δc², where lg is `logOneAdd`. -/
lemma exists_det_compress_eq_exp_logOneAdd (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hδ :
  δ ≤ 2⁻¹) (hX : ‖X‖ ≤ δ) (h0 : (⁅P, Q⁆ * Y).trace = 0) (h1 : ‖⁅P, X⁆ - Y‖ ≤ δ * c) (hY : ‖Y‖ ≤
  c) (hD : ‖Q - P‖ ≤ c) : ∃ r, (1 + P * X).det = cexp
  ((Q * logOneAdd X).trace - 4⁻¹ * (Y * Y).trace + r) ∧ ‖r‖ ≤ 100 * δ * c ^ 2 := by
  obtain ⟨p, ⟨δ0, _⟩ : 0 ≤ δ ∧ 0 ≤ c⟩ := norm_proj_mul_le hP hX, by grind [norm_nonneg]
  obtain ⟨a, ⟨i, d⟩, j, k⟩ := (norm_le_insert' _ Y).trans (by grw [hY, h1, hδ]),
    trace_mul_logOneAdd (p.trans hδ) 1, trace_mul_logOneAdd (hX.trans hδ) Q
  refine ⟨_, ?_, congr(‖$(integral_add (i.sub j) (.mul_const (continuous_ofReal.intervalIntegrable
    ..) (2⁻¹ * (Y * Y).trace)))‖).ge.trans
    ((norm_integral_le_of_norm_le_const fun s h ↦ ?_).trans (by aesop))⟩
  simp_all [det_one_add_eq_exp_trace_logOneAdd (p.trans hδ), integral_ofReal]; ring
  obtain ⟨⟨⟨_, f, F⟩, w⟩, ⟨_, e, E⟩, v⟩ := inv_one_add_bounds (norm_smul_le_of_le_one s hX),
    inv_one_add_bounds (norm_smul_le_of_le_one s p)
  set W := (1 + s • X)⁻¹; set V := (1 + s • (P * X))⁻¹; set A := ⁅P, X⁆; set D := Q - P
  let Z := W - 1; let N := Z * (A * Z + A) + A * Z
  rw [show _ + _ = trace ((P * D + Q * D - D) * (A - Y + Z * A - s • (N + A) * X)) - trace (s • (P *
    A) * ((N + A) * (V - 1) + N)) - trace ((D - P * D - P * D) * D * (X + Z * X)) - trace ((s / 2) •
    (A - Y) * (A + Y)) by
      linear_combination (norm := (
      simp +zetaDelta [hP, hQ, trace_mul_comm P, trace_mul_comm V, trace_mul_comm Y (_ * _),
        trace_mul_comm X (P * X), mul_sub, sub_mul]; ring))
        h0 + congr(($E * P * W * X * P + V * P * (A * ($F * P * (1 - W) + W * P *
      $f) - $f * X * P) + (1 - P) * $e * P * X - ⁅P, D⁆ * ($F * P * W - W * P * $f) * X).trace)]
  apply le_trans; apply_rules (transparency :=
    .reducible) (maxDepth := 99) [@norm_smul_le_of_le_one, norm_proj_mul_le hP, norm_proj_mul_le hQ,
    @norm_trace_mul_le, norm_sub_le_of_le, norm_add_le_of_le, norm_mul_le_of_le] <;> grind
  nlinarith [mul_nonneg δ0 (sq_nonneg c), sq_nonneg (δ * c)]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Filling.StandardLevel
attribute [-instance] _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.complexPlace _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instContinuousSMulGpPadicComplex _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHermUnitComplexBesselIndexJ₁ _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isHermInvolution_J₁ _root_.GRHPack.isOpen_ker_cycCharMod _root_.GRHPack.isProper_pi _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁ _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.det_paddedLeading _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsFreeEntry₀ _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dsCoeff_neg _root_.GRHPack.extendGL_mul_inclMatrix _root_.GRHPack.frameMatrix_liftUnitri _root_.GRHPack.inclMatrix_transpose_mul_self _root_.GRHPack.intDiagonal _root_.GRHPack.linkMatrix_mulVec _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.submatrix_id_mul _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.translatePairing _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite place carries a level and gauges for the tower method; masses of K. -/

open _root_.Filter _root_.Fintype _root_.GRHPack.Level MatMul _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.NNReal _root_.GRHPack.Place _root_.Pointwise _root_.GRHPack.SemilocalField _root_.Sum
  _root_.Topology _root_.MeasureTheory.Measure

attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Fintype ι] {m : ℕ} {π : Aˣ} {N : A} [P : Place A] {t : A} {x : 𝔰.κ → A}

attribute [-simp] splitGram_eq_ite_oppositeIndex

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {T :
  𝔰.Form A} [IsHermUnit T.splitGram] (F : Level ι T m)

variable {g : Aˣ} {F : Level ι T (m + 1)} [h : P.IsStdLevel F]

/-- At a finite place, for self-conjugate N in R and a self-conjugate unit g of A lying in R,
and |κ| = |ι| + 2m + 1, the form in the lattice basis has a lattice level
`IntegralPlace.IsLatticeLevel` of modulus g. -/
lemma IntegralPlace.exists_isLatticeLevel {N} [IsHermUnit (latMiddleGram 𝔰 N).splitGram] (hN :
  N ∈ R ∧ star N = N) (hg : g.1 ∈ R ∧ star g.1 = g) (hm : 𝔰.k = card ι + 2 * m + 1) : ∃ F :
  Level ι (latMiddleGram 𝔰 N) m, P.IsLatticeLevel F ∧ F.g = g := by
  obtain ⟨⟨c, hc, e⟩, u, f⟩ := P.isAdelic.exists_norm_neg_one, isUnimodular_latMiddleGram 𝔰 hN,
    (equivOfCardEq (by simp +arith [hm]) : SplitIndex m ι ≃ {i // 𝔰.k₀ ≠ i})
  let E := inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) * @fromBlocks _ (SplitIndex m ι) _
    (SplitIndex m ι) A !![-1, -N * P.τ; 0, 1] 0 0 (fromBlocks 1 (fromCols 0 (P.τ • 1))
    (fromRows 0 (c • 1)) (fromBlocks 1 0 0 ((-star P.τ * c) • 1)))
  have hE : IsIntMatrix R E := .mul (by simp) (by simp [*])
  let F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m := ⟨E, by
    rw [gram_mul, gram_inclMatrix]
    simp [entrywise, latMiddleGram, diagonal, (f _).2.symm, Subtype.val_inj]
    grind, by lia, by grind [md_det_eq_one, u.2]⟩
  let l := 𝔰.besselFrame 𝔰.top; let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  let J := (latMiddleGram 𝔰 N).splitGram; let φ p :=
    F.floorBasis 𝔰.top *ᵥ flatChart (hyperbolicGram _ 1) (P.skewUnitMul (J l l)) p
  obtain ⟨t, hx⟩ : (∀ p, φ p 𝔰.z = p.1.1) ∧ star x ᵥ* J = Pi.single l 1 ∧ x l = 0 :=
    by simp +zetaDelta [entrywise, splitGram, latMiddleGram, diagonal]
  have M := measurable_unitary_of_coe (f := fun p ↦
    U.of IsHermUnit.isUnit _ (exists_eichler_orbitPoint_eq (e := φ p) hx).1) (by fun_prop)
  have C := isClosed_of_entries_eq_one (J := J) (mem_floorGroup (l := 𝔰.n))
  have w := MeasurableEmbedding.subtype_coe C.measurableSet
  let ν : Measure besselH := .inv (haarMeasure ⟨⟨_, unitaryLevel_open_compact.2.inv.preimage_val
    C⟩, 1, by simp [unitaryLevel_open_compact.1.preimage_val.interior_eq]⟩)
  have n := (w.map_apply ν (unitaryLevel R 1 J)).trans ((inv_apply ..).trans haarMeasure_self)
  refine ⟨.mk F _ _ g _ _ _ (neZero_measureH := ⟨(by simp [·] at n)⟩) ⟨(ae_map_iff M.aemeasurable
    measurableSet_floorGroup).2 (.of_forall fun _ ↦ (exists_eichler_orbitPoint_eq hx).2.1 fun i
    k ↦ by simp [φ, ← mulVec_mulVec]; exact Finset.sum_eq_zero (by simp; grind [floorOf])),
    (Measure.map_map (by fun_prop) M).trans (.trans (Measure.map_congr
    ((quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)).mono fun p k ↦
    (exists_eichler_orbitPoint_eq hx).2.2 ?_ (by simpa [t])))
    (Measure.map_map (g := mulVec _) (by fun_prop) (by fun_prop)).symm)⟩ ⟨w.ae_map_iff.2 (by simp),
    fun s k ↦ (mconv_dirac ..).trans ((w.2.measurePreserving _).of_semiconj
    (measurePreserving_mul_right ν ⟨s, k⟩) (by tauto) (by fun_prop)).2, fun y ↦ by
    simp_rw [← n, w.map_apply]; exact measure_le_of_div_mem fun x ⟨v, b, c⟩ ↦ ⟨x, fun k ⟨w, e, f⟩ ↦
      mem_unitaryLevel_of_besselU_mul (mul_mem e ((besselS_le_normalizer_besselU
      (mem_unitriGroup_of_mem_floorGroup (k / x).2) _).1 (inv_mem b))) (k / x).2 (by
      simpa [div_eq_mul_inv] using div_mem f c)⟩⟩ hg.2 ⟨intVectors_open_compact_vol.1, by simp,
    intVectors_open_compact_vol.2.1.closure⟩ ⟨unitaryLevel_open_compact.2,
    unitaryLevel_open_compact.1.mul_left.measurableSet⟩, ⟨⟨u.splitGram, hE, hg⟩, ⟨.trans (by
    simp [intVectors_open_compact_vol, -intVectors]) ((measure_mono (s := (intUnits ×ˢ intVectors R
    _) ×ˢ {b | b.1 ∈ R}) ?_).trans (le_map_apply M.aemeasurable _)), by tauto⟩, x, hx⟩, rfl⟩
  · dsimp; erw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, F.gram_floorBasis,
      form_flatChart] <;> simp +zetaDelta [k]
  rintro ⟨⟨_, w⟩, b⟩ ⟨⟨⟨d, v, r, rfl⟩, y⟩, a⟩
  refine (fun c : ∀ i, φ ((v, w), b) i ∈ R ↦ u.splitGram.mem_unitaryLevel ?_ ?_) (IsIntMatrix.mulVec
    ?_ ?_) <;> simp (maxDischargeDepth := 19) [-sum_sum_type, entrywise, vecMulVec_apply, add_mem,
    vecMul, x, u.splitGram.isIntMatrix _, F, hE _, J, y _, a.out, *]

end GRHPack


