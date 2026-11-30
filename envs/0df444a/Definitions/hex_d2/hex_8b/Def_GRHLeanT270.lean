-- Prove2me | Definitions.hex_d2.hex_8b.Def_GRHLeanT270
-- name    : GRHLeanT270
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T22:33:36.614172+00:00
-- url     : https://prove2.me/theorems/d28bcc61-4576-5e8e-a52c-776d786385bc
-- title:
--   Definitions bundle GRHLeanT270 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 26 declarations of that development: 1 definition and 25 theorems. The definitions and types are `GRHLean.scalarFin`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Weil.DualPair.PairSplitting`, `Lib.Weil.DualPair.PairSumNegation`, `Lib.Weil.MixedModel.AdaptedSplitting`, `Lib.Weil.MixedModel.ZeroTerm`, `Lib.Weil.MixedModel.ZeroTermLaw`.
--
--   **Imports.** It imports the bundles `GRHLeanT253` and `GRHLeanT254` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT290`, `GRHLeanT291`, `GRHLeanT292`, `GRHLeanT293`, `GRHLeanT294`, `GRHLeanT296`, `GRHLeanT298`, `GRHLeanT299`, `GRHLeanT300` and `GRHLeanT301`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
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
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Star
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
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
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
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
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
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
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
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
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
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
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
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_2d.hex_54.Def_GRHLeanT253
import Definitions.hex_d5.hex_2c.Def_GRHLeanT254

section
-- module Solutions.GRHLean.Lib.Weil.MixedModel.ZeroTerm
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Modulus.isSchwartzBruhat_liftFn _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instInvertibleMatrixJ _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantGVolume _root_.GRHLean.instIsMulRightInvariantGfVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.AutChar.apply_det_ratEmbed _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.coe_det _root_.GRHLean.G.det_snd _root_.GRHLean.G.mat_onHom _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reduction _root_.GRHLean.Modulus.primAddChar_reduction _root_.GRHLean.Modulus.reduction_algebraMap _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.chiAdelic_unitary _root_.GRHLean.Space.conj_petersson _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.height_pos _root_.GRHLean.Space.ratMap_mul_toAdele _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adeleMap_mem_Ohat _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleNorm_algebraMap _root_.GRHLean.adeleNorm_star _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.artinMap_locIdele _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dataInner_pairWeil _root_.GRHLean.det_atPlace _root_.GRHLean.det_fst _root_.GRHLean.dsCoeff_neg _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.holMinorsPi_one _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pairChar_apply _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Splittings along isotropic subspaces, Levi and unipotent radical of the parabolic,
adapted points. Heisenberg law in split coordinates; real vacuum becomes the Gaussian of the mixed
model. Finite vacuum and Schwartz-Bruhat data in the mixed model: partial Fourier transform. Zero
term and mixed Schrödinger model; theta expansion; vacuum is Gaussian times lattice indicator. -/

noncomputable section

section

attribute [-simp] map_inv₀ smul_mul'

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.WeilData _root_.Fintype _root_.GRHLean.G MatMul _root_.Function

attribute [local simp] Space.ratMap Space.vecAtPoint conjTranspose_nonsing_inv RingHom.map_mulVec
  comp_def

attribute [-instance] instCoeTOfCoeHTCT

attribute [-simp] Algebra.smul_mul_assoc inv_mul_cancel inv_mul_cancel₀ mul_zero zero_mul

seal dotProduct

namespace Space.Splitting

attribute [local simp] kAdelic lAdelic iAdelic kCoord iCoord lCoord mem_Γ_iff_range

end Space.Splitting

end

namespace Space.Splitting

section

attribute [-simp] map_add map_mul Set.compl_union

open _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.stdLattice _root_.Prod _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.IsIntMatrix _root_.RingHom _root_.Complex MatMul

attribute [local simp] mul_add mul_sum snd_sum fst_sum star_mulVec sliceDatum finHeisOp integralBox
  idem_compl sub_smul semichar frameAt smul_smul idem_mul_self funext_iff
  name_schrodingerAct_boxIndicator smul_mem_stdLattice G.mat

attribute [local simp ←] mul_assoc integral_const_mul conjTranspose_mul Matrix.map_mul
  AddChar.map_add_eq_mul mulVec_finVec sub_eq_add_neg dataInner_vacElem_smul_vacElem mulVec_add
  exp_add

end

open _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.IsDualFamily _root_.NumberField _root_.GRHLean.Heisenberg.IsVacuum _root_.ContinuousLinearMap
variable {E : Type _} [Field E] [CMType E] [WeilData E] {n : Type _}
  [Fintype n] {s : n → ℤˣ} {n₀ p : Type _} [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} (x) (f : 𝒮 V)

attribute [local simp] ω_ϱ

/-- For a splitting of V and f in 𝒮(V), the family θ_{V₀}(f[ξ]), ξ in E^p, is summable with sum
θ_V(f).

Known result: Schrödinger and mixed models of the Weil representation; action of parabolic
subgroups. -/
lemma hasSum_theta_mixedTerm : HasSum (fun x ↦ V₀.θ (D.mixedTerm (toAdele ∘ x) f)) (V.θ f) := by
  convert fourier_inversion
    (hχ := by convert (stdSpace E p).isDualFamily_beta_sq; ext; simp [mem_ratVectors_iff])
    (D.isContPeriodic_along_k f 0) (V₀.θ.summable (D.summable_norm_mixedTerm f).of_norm) (by
    intro; erw [zeroTerm_apply]; congr!
    erw [← θ_ϱ, theta_eq_rawTheta, ϱ_swap, map_smul,
      V.isThetaFunctional_rawTheta.1 _ (D.symm.kAdelic_mulVec_mem_ratVectors ⟨_, rfl⟩)]
    simp [D.beta_eq_coords, vecAtPoint]; rfl) 0 <;> simp

/-- If g is adapted to t in the splitting D, there is c ≠ 0 with (ω(g)vac)[x] = c·|e(t*x)|²·vac,
the vacuum of V₀, for all x in 𝔸^p; here f[x] is the mixed model and e = `vacuumFn`. -/
lemma IsAdapted.mixedTerm_omega_vacElem {g t} (h : D.IsAdapted g t) : ∃ c ≠ (0 : ℂ), ∀ x,
  D.mixedTerm x (V.ω g V.vacElem) = (c * ‖vacuumFn (t.1ᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  peel h.exists_omega_vacElem_of_isMixedLaw D.isMixedLaw_mixedTerm
  use (by simpa [·, *, ← (D.hasSum_theta_mixedTerm _).tsum_eq, dataInner_eq_quotMean,
    ← θ_ϱ, -θ_apply] using (V.dataInner_omega g ..).trans V.dataInner_vacElem_vacElem)
end Space.Splitting
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.MixedModel.ZeroTermLaw
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Modulus.isSchwartzBruhat_liftFn _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instInvertibleMatrixJ _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousSMulGpPadicComplex _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantGVolume _root_.GRHLean.instIsMulRightInvariantGfVolume _root_.GRHLean.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProbabilityMeasure_haarU _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.AutChar.apply_det_ratEmbed _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.coe_det _root_.GRHLean.G.det_snd _root_.GRHLean.G.mat_onHom _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reduction _root_.GRHLean.Modulus.primAddChar_reduction _root_.GRHLean.Modulus.reduction_algebraMap _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.chiAdelic_unitary _root_.GRHLean.Space.conj_petersson _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.height_pos _root_.GRHLean.Space.ratMap_mul_toAdele _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adeleMap_mem_Ohat _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleNorm_algebraMap _root_.GRHLean.adeleNorm_star _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.artinMap_locIdele _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dataInner_pairWeil _root_.GRHLean.det_atPlace _root_.GRHLean.det_fst _root_.GRHLean.dsCoeff_neg _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.expU_zero _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pairChar_apply _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: the Schrödinger and mixed models of the Weil representation and the action of
parabolic subgroups. This file treats adelic unitary groups over a CM field and uses vectors with
integrable coefficients instead of Schwartz functions. The representation is normalised by its
vacuum coefficient, so the parabolic and split-place formulas are proved rather than taken as the
definition. Source: C. Mœglin, M.-F. Vignéras, J.-L. Waldspurger, Correspondances de Howe sur un
corps p-adique, LNM 1291, 1987; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
Israel J. Math. 87 (1994) 361–401; A. Weil, Acta Math. 111 (1964) n° 16–19, 41.

This file: Parabolic subgroup acts on the zero term by an explicit character of the determinant. -/

open _root_.Circle _root_.Complex _root_.ComplexOrder _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.G MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.WeilData _root_.GRHLean.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n} [Fintype n] {s n₀ p} [Fintype n₀]
  [Fintype p] {s₀} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {g} (g₀ :
  G E s₀) (hi : D.iCoord * (g.mat * D.iAdelic) = g₀.mat) (a : GL p (𝔸 E)) (hk : D.ActsOnFrame g a)

namespace Space.Splitting

attribute [local simp ←] coe_inv_eq_conj conjTranspose_mul mixedTerm_zero

attribute [local simp] star_eq_conjTranspose levi_mul_iAdelic levi_mul_kAdelic levi_mul_lAdelic
  radicalElt_mul_iAdelic ω_ϱ

/-- For a in GL_p(𝔸) and x the point of the space `hypSpace` of p hyperbolic planes, some g₁ in
the adelic unitary group has matrix x⁻¹ diag(a*⁻¹, a) x, and Δ(g₁)υ(det a) is a nonnegative
real number. -/
lemma exists_hyp_levi_multiplier_nonneg : ∃ g₁ : G E (hypSigns p), 0 ≤ weilMultiplier g₁ * υ.1
  a.det ∧ g₁.mat = (hypSpace E p).x⁻¹.1 * fromBlocks a⁻¹.1ᴴ 0 0 a.1 * (hypSpace E p).x := by
  refine ⟨(hypSpace ..).toRatCoords.symm ⟨blockGL (star a⁻¹, a), by simp [U]⟩, ?_, ?m⟩
  erw [upsilon_eq_prod_mul_of_v_eq (a.map (.snd ..)).det (by simp [a.map_det]), mul_mul_mul_comm,
    ← prod_mul_distrib]
  refine mul_nonneg (b := glMultiplier (.map _ _) * _) (prod_nonneg fun w ↦ ?_) ?_
  erw [realMultiplier, ← principalMinor_conjTranspose, principalMinor, ← det_reindex_self
    (.trans (.subtypeEquivRight (by simp)) .sumIsRight), congr((($(?m)).map _)ᴴ.toBlocks₂₂.det)]
  simp [-coe_units_inv, ← evalInf_apply, RingHom.map_det]
  repeat rw [(rfl : .map _ _ = (_ : ℂ) • fromBlocks 1 _ _ 1)]
  simp [fromBlocks_smul, ← smul_add, ← det_mul, field, div_nonneg, conjTranspose_map
    (evalInf w) (by tauto), (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg]
  simp
  rw [glMultiplier_mul_of_mem _ (inv_mem ?hx) ?hx, glMultiplier_fromBlocks _ _ (.refl _),
    glMultiplier_star_inv_mul]
  simp [chiFin, chiAdelic, field]
  exacts [fromBlocks_map .., mem_intGL.2 (isOrthoIntegral_hypSpace.imp (·.2) (·.2)), rfl]

lemma integral_dataInner_mixedTerm : ∃ C, ∀ f f', ∫ x, V₀.dataInner (D.mixedTerm x f)
  (D.mixedTerm x f') = C * V.dataInner f f' := ⟨_, integral_form_eq_mul_modelInner (fun _ ↦
  V₀.dataInner.bilinearComp ..) D.integrable_dataInner_mixedTerm fun _ _ _ ↦
  .trans (congr(∫ x, V₀.dataInner $(isMixedLaw_mixedTerm ..) $(isMixedLaw_mixedTerm ..)).trans
  (by simp [← mul_assoc]; rfl)) (integral_add_right_eq_self ..)⟩

include hi hk in
lemma exists_zeroTerm_omega_eq_smul : ∃ c : ℂ, ∀ f, D.zeroTerm (V.ω g f) =
  c • V₀.ω g₀ (D.zeroTerm f) := by
  obtain ⟨r, k, h, -⟩ :=
    D.isMixedLaw_comp_rho (V₀.ω g₀⁻¹ ∘L D.zeroTerm ∘L V.ω g) (by aesop) (by simp [*, ← mat_mul,
    ← D.lCoord.mul_assoc, D.lCoord_mul_mat hk]), D.exists_isAdapted_and_frame_eq 1
  obtain ⟨⟨c', ⟨⟩⟩, c, hc⟩ := h.mixedTerm_omega_vacElem, h.exists_omega_vacElem_of_isMixedLaw r
  exact ⟨_, by simpa [rep_apply_apply] using (congr(V₀.ω g₀ <| $(V.ext_of_vacElem k (T' := (c /
    c') • _) fun _ ↦ (V.ω_ϱ .. ▸ r 0 .. :).trans (by simp [↓hc, *, smul_smul]; field_simp)) ·))⟩

/-- If g is the Levi element of a splitting attached to a in GL_p(𝔸) and g₀ in the group of V₀,
then ev(ω(g)f) = χ_𝔸(det a)⁻¹ ω(g₀) ev(f) for all f in 𝒮(V), where χ_𝔸 = υ|·|^(−½), |·| the
idele norm. -/
lemma zeroTerm_omega_levi f : D.zeroTerm (V.ω (D.levi (a, g₀)) f) =
  (chiAdelic a.det)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  set g := D.levi _
  obtain ⟨⟨c, hc⟩, ⟨_, hC⟩, ⟨g₁, ⟨L⟩⟩, k, hg, e, hs, h⟩ := D.exists_zeroTerm_omega_eq_smul g₀
    (by simp) a (D.levi_mul_kAdelic a g₀), D.integral_dataInner_mixedTerm,
    exists_hyp_levi_multiplier_nonneg a, D.exists_isAdapted_and_frame_eq 1
  have : weilMultiplier (k⁻¹ * g * k) = weilMultiplier g₁ * weilMultiplier g₀ :=
    weilMultiplier_fromBlocks hs (.trans (by
    rw [← submatrix_one_equiv e, ← mat_one, ← inv_mul_cancel k]
    simp [↓mat_mul, submatrix_mul _ _ _ id, ← h]
    simp [*, g, frameAt, ← Matrix.mul_assoc]) (one_mul _))
  cases hg.mixedTerm_omega_vacElem; set u := V.ω k _
  obtain ⟨P, e₁⟩ := integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop)
    (D.integrable_dataInner_mixedTerm u u).norm (by simp_intro _) (by simp [*, vacuumFn]),
    (hC u (V.ω g u)).symm, this ▸ V.dataInner_omega_of_vacElem _, (hC u u).symm,
    V.dataInner_omega g u u ▸ hC .., left_ne_zero_of_mul_eq_one
    (conj_delta_mul_weilRep_vacElem adelicAction (k⁻¹ * g * k)), volume_map_mulVec_adele (star a) ▸
    (integral_map (by fun_prop) ((cont (adelicHeis E 1)).norm.pow 4).aestronglyMeasurable).symm
  simp [by simpa [↓ω_ϱ, ↓mulVec_mulVec] using fun x ↦ hc (V.ϱ (D.lAdelic *ᵥ a.1ᴴ *ᵥ x) u), u, g,
    ↓dataInner_omega, dataInner_omega_left, *, chiAdelic] at *
  ring_nf at *; simp [mul_assoc, *] at *; norm_cast at *
  simp [*, field, mul_conj] at *
  simp [by simpa [field, c.norm_def, *] using norm_of_nonneg' (div_nonneg
    (pos_of_mul_pos_left (e₁.le.trans_lt' (mod_cast P)) (by positivity)).le (star_nonneg_iff.2 L))]

/-- If gk = ka with a in GL_p(𝔸) and gι = ιg₀ + kc with g₀ in the adelic group of V₀, then
ev(ω(g)f) = υ(det a)⁻¹ |det a|^{1/2} ω(g₀) ev(f) for all f.

Known result: Schrödinger and mixed models of the Weil representation; action of parabolic
subgroups. -/
lemma zeroTerm_omega (hi : D.iCoord * (g.mat * D.iAdelic) = g₀.mat) {a} (hk : D.ActsOnFrame g a) d
  (h : a.det = d.1) f : D.zeroTerm (V.ω g f) = (chiAdelic d)⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  obtain ⟨c, b, t, _, rfl, rfl, e⟩ := D.exists_eq_radicalElt_mul_levi hk
  choose d _ using (D.exists_zeroTerm_omega_eq_smul 1 (by simp) 1 <| D.radicalElt_mul_kAdelic c ·)
  obtain ⟨⟨⟩, ⟨⟩, _, _, e⟩ := t.det.ext h, ext_mat (hi ▸ e), D.exists_levi_mul_radicalElt_eq c b
  rw [← zeroTerm_omega_levi, ← mul_inv_cancel_left (_ * _) (levi _ _)]; nth_rw 3 [e]
  simp [↓map_mul, *, -mixedTerm_zero, zeroTerm_omega_levi]; module
end Space.Splitting

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.MixedModel.AdaptedSplitting
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Modulus.isSchwartzBruhat_liftFn _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instInvertibleMatrixJ _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantGVolume _root_.GRHLean.instIsMulRightInvariantGfVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AutChar.apply_det_ratEmbed _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.coe_det _root_.GRHLean.G.det_snd _root_.GRHLean.G.mat_onHom _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reduction _root_.GRHLean.Modulus.primAddChar_reduction _root_.GRHLean.Modulus.reduction_algebraMap _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.chiAdelic_unitary _root_.GRHLean.Space.conj_petersson _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.height_pos _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dataInner_pairWeil _root_.GRHLean.det_atPlace _root_.GRHLean.det_fst _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pairChar_apply _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Zero term along an isotropic subspace taken in stages; independent of the frame. Witt
decomposition: every isotropic frame splits off hyperbolic planes plus a framed complement. Adapted
splittings; the standard splitting of a space plus hyperbolic planes. -/

open _root_.Classical _root_.ComplexOrder _root_.Fintype MatMul _root_.GRHLean.Matrix _root_.Matrix Sgn _root_.GRHLean.Space _root_.GRHLean.Space.Splitting

attribute [local simp] Splitting.comp Splitting.zeroTerm_apply iAdelic kAdelic Space.ratMap
  funext_iff

variable {E n n₀ p n₁ q : Type*} [Field E] [CMType E] [Fintype n] {s : n → ℤˣ} [Fintype n₀]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} [Fintype n₁]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

variable (V V₀)

lemma Space.map_mulVec_mem_ratVectors [Fintype p] [WeilData E] c : ∀ b ∈ _root_.GRHLean.ratVectors E p,
  .map c toAdele *ᵥ b ∈ _root_.GRHLean.ratVectors E q | _, ⟨a, rfl⟩ => ⟨_, funext (toAdele.map_mulVec c a)⟩

variable [Fintype p] [Fintype q]

variable {V V₀} [WeilData E] (D : V.Splitting V₀ p) (D' : V₀.Splitting V₁ q)

/-- Two splittings of V over V₀, with isotropic frames k and k′ (of possibly different index
sets), have the same zero-term map 𝒮(V) → 𝒮(V₀) if k*Jk′ = 0 and their embeddings of V₀
coincide. -/
lemma Space.Splitting.zeroTerm_congr (D' : V.Splitting _ q) (hk : D.kᴴ * V.J * D'.k = 0) (hi :
  D'.i = D.i) : D'.zeroTerm = D.zeroTerm :=
  by have := V.gram_at_point_eq_map D.k D'.k; rcases congr($D.sum_frame_mul_coord_eq_one *
  D'.kAdelic), congr($D'.sum_frame_mul_coord_eq_one * D.kAdelic), D'.coord_mul_frame,
  D.coord_mul_frame, congr($thisᴴ); ext; rw [zeroTerm_apply, ← quotMean_comp _ (D'.kCoord *
  D.kAdelic).toLin' _ (V.gram_at_point_eq_map .. ▸ map_mulVec_mem_ratVectors _) (⟨D.kCoord *ᵥ
  D'.kAdelic *ᵥ ·, _⟩)] <;> simp_all [iCoord, lCoord, ↓conjTranspose_mul, ↓isContPeriodic_along_k]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.DualPair.PairSplitting
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Modulus.isSchwartzBruhat_liftFn _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantGVolume _root_.GRHLean.instIsMulRightInvariantGfVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reduction _root_.GRHLean.Modulus.primAddChar_reduction _root_.GRHLean.Modulus.reduction_algebraMap _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.conj_petersson _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.height_pos _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dsCoeff_neg _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Adelic Weil representation of a unitary group and the invariant theta functional.
The form here treats CM fields with enough roots of unity, a splitting character and a self-dual
rank-one lattice, and it uses no polarisation. Vectors are integrable coefficients against a vacuum,
the vacuum coefficient fixes the splitting, and the sign of the finite cocycle comes from a
congruence modulo 4. Source: A. Weil, Sur certains groupes d'opérateurs unitaires, Acta Math. 111
(1964), n° 16-19 Thm 4, n° 41 Thm 6; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
Israel J. Math. 87 (1994) 361-401; H. Reiter, Metaplectic Groups and Segal Algebras, LNM 1382 (1989)
(space of data, after H. Feichtinger, On a new Segal algebra, Monatsh. Math. 92 (1981)); E. Zelenov,
p-adic Heisenberg group and Maslov index, Comm. Math. Phys. 155 (1993) 489-502, Prop. 4 (cocycle of
three lattices); Robinson and Rawnsley, Mem. AMS 410 (1989) (real normalisation).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Rational points of the unitary group fix the theta functional, by doubling. Kronecker
coordinates of rational maps on the Hom space; invertible Gram matrix. Dual pair acting on Hom(S,T):
determinants, continuity, unitarity, automorphy of theta kernels. Mixed model for a dual pair: Levi
and unipotent action, theta expansion. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.Fintype _root_.GRHLean.G _root_.Kronecker MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.RingHom _root_.GRHLean.Space _root_.GRHLean.WeilData _root_.GRHLean.Space.Splitting

section

variable {E : Type*} [Field E] [CMType E] {n p : Type _} [Fintype n] {s : n → ℤˣ} {V : Space E n s}
  [Fintype p] {n₁ n' : Type} [Fintype n₁] [Fintype n'] {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ}
  {V' : Space E n₁ s₁} (T : Space E n' s') {m m' R : Type*}

seal dotProduct in
lemma Space.theta_omega_ratEmbed_of_mul_k [WeilData E] (γ : U V.J) (D :
  V.Splitting (stdSpace E Empty) p) (a : GL p E)
  (h : γ.1.1 * D.k = D.k * a.1) f : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := ((splittingOfGram _
  (D.gram_eq_hypSum ▸ U.gram_invariant γ ..) D.card_eq).hasSum_theta_mixedTerm _).unique (by
  convert D.hasSum_theta_mixedTerm f using 3; simp [mixedTerm]
  erw [D.zeroTerm_congr, lAdelic, ← ratMap_mul_toAdele, ← mulVec_mulVec, ← V.ω_ϱ (V.ratEmbed γ),
    D.zeroTerm_omega 1 _ (.trans (ratMap_mul_toAdele ..) _)
    _ congr($(a.map_det toAdele))] <;> simp_all [chiAdelic, upsilon_toAdele, lAdelic, kAdelic,
    ideleAbs_toAdele, ← Matrix.mul_assoc, splittingOfGram] <;> ext _ ⟨⟩)

/-- The theta functional is invariant under rational points: θ(ω(γ)f) = θ(f) for every γ in the
rational unitary group of V and every f in 𝒮(V). -/
lemma Space.theta_omega_ratEmbed [WeilData E] (γ : U V.J) f
    : V.θ (V.ω (V.ratEmbed γ) f) = V.θ f := let W := V.sum V.neg; by
    by_contra; suffices boxProd signs_comp_refl V.vacElem
      V.neg.vacElem = 0 by simpa using congr(W.dataInner $this $this)
    ext; choose z a _ using ((unitary E).subtype_injective.tendsto_cofinite.eventually (.all
      (![1, γ] ·|>.1.1ᴴ.finite_spectrum))).exists.imp fun _ h ↦ (h ·|>.mul V.isUnit_J)
    let D i : W.Splitting (stdSpace E Empty) n := by
      use -fromRows (a i).2 (z.1 • (a i).2), fromRows (![1, γ] i) 1, 0, ?_, ?_,
        .trans ?_ (a i).3 <;> simp [*, W, sub_mul, two_mul, smul_smul, ← Algebra.smul_def,
        neg_add_eq_sub, mem_U.1, ← ext_iff]
    have ⟨u, hu⟩ := W.witt (.of_isUnit_gram ((D 1).gram_eq_hypSum ▸ isUnit_J _)) (.of_isUnit_gram
      ((D 0).gram_eq_hypSum ▸ isUnit_J _)) (by simp)
    simp [fromCols_ext_iff] at hu; rw [← θ_ϱ, rho_boxProd]; set y := ϱ V.neg _ _
    have := theta_omega_ratEmbed_of_mul_k (u * U.sum rfl (γ, 1)) (D 0).symm 1 (by
      erw [Matrix.mul_assoc, fromBlocks_mul_fromRows]; aesop) (boxProd signs_comp_refl f y)
    erw [map_mul, map_mul, theta_omega_ratEmbed_of_mul_k u (D 1) (a 1 * (a 0)⁻¹) (by simp [↓hu, D]),
      sum_ratEmbed] at this
    obtain ⟨⟩ : ∃ c, _ ∘L (boxProd signs_comp_refl).flip y = c • _ :=
      V.isThetaFunctional_rawTheta.eq_smul fun _ ⟨x, h⟩ (f : 𝒮 V) ↦ by
      simpa [← h] using! congr(W.rawTheta $(boxProd_rho signs_comp_refl ..)).trans
        (W.isThetaFunctional_rawTheta.1 _ ⟨x ⊕ᵥ 0, sum_vecAtPoint ..⟩ _)
    simp_all [θ, DFunLike.ext_iff, omega_boxProd signs_comp_refl (mat_sum _)]

end

attribute [local simp] kronecker_mulVec_eq_matToVec

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] {s : n → ℤˣ} {V : Space E n s}
  {n₁ n' : Type} [Fintype n₁] [Fintype n'] {s₁ : n₁ → ℤˣ} {s' : n' → ℤˣ} (T : Space E n' s')
  {m : Type*} (p : G E s₁ × G E s') (g : G E s') {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {g : G E s} (a b : AutChar E)
  (p : G E s × G E s₁)

variable (p : G E s × G E s') [WeilData E]

attribute [local simp] AutChar.baseChange_apply_coe_toFun AutChar.spaceChar Space.conjTranspose_J
  Space.hom_J Space.map_J Space.map_J_inv

seal CStarMatrix

variable {n₀ p : Type} [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s') {q : Type} [Fintype q]
  {V₁ : Space E n₁ s₁} (D' : V₀.Splitting V₁ q)

namespace Space.Splitting

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {n₀ p : Type}
  [Fintype n₀] [Fintype p] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
  (D : V.Splitting V₀ p) (T : Space E n' s') (a b : AutChar E) (g : G E s) (g₀ : G E s₀)
  (m : GL p _) (hk : D.ActsOnFrame g m.1) (hi : D.iCoord * (g.mat * D.iAdelic) = mat (s := s₀) g₀)

attribute [local simp] homSource_iAdelic homSource_kAdelic homSource_lAdelic homTarget_iAdelic
  homTarget_kAdelic levi mixedTerm sourceTerm varrho_pairWeil υ_star mul_pow smul_smul chiAdelic

lemma sourceTerm_varrho x y f : D.sourceTerm T x (ϱ _ (matToVec y) f) =
  (stdAddChar E (toAdele (j / 2) * ((y * D.lAdelic)ᴴ * stdForm E
  s' * (x + x + y * D.kAdelic)).trace)).1 • ϱ _ (matToVec (y * D.iAdelic))
  (D.sourceTerm T (x + y * D.kAdelic) f) := by simpa [adelicHeis, add_assoc, kCoord, lCoord, iCoord,
  dualFrame] using ((D.homSource T).isMixedLaw_mixedTerm (matToVec (T.x.1 * x)) (matToVec y) f)

include hk hi

/-- Suppose gk = km, m ∈ GL_p(𝔸), and gι = ιg₀ + kc. On Hom(V,T), ev ω_{aυ^p,b}(g,h)f = χ_T(det
m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) ev f, with n′ the rank of T and χ_T(x) =
b(x/x̄)υ(x)^(−n′). -/
lemma homSource_zeroTerm_pairWeil h f : (D.homSource T).zeroTerm (pairWeil V T (a * upsilonU1 ^ card
  p) b (g, h) f) = (((b.spaceChar (card n')).1 m.det).1⁻¹ * √(ideleAbs m.det) ^ card n') • pairWeil
  _ T a b (g₀, h) ((D.homSource T).zeroTerm
  f) := by simp [pairWeil, D.det_eq_divStar_mul _ _ _ hk hi, iCoord, lCoord, ↓map_mul, ↓map_pow,
  ← hi, mat_inv, -coord_mul_frame_mul, by simpa using congr($hkᴴ * stdForm E s),
  (D.homSource T).zeroTerm_omega (.onHom (g₀, h)) _ _ (Unitary.toUnits h.det ^
  _ * star m.det ^ _) (by rw [det_kronecker' _ mᴴᵀ, det_units_conj T.dualFrame]; aesop)]; field_simp

omit hk hi

/-- For the unipotent element u = `Space.Splitting.radicalElt` c z, z hermitian, (ω_{a,b}(u,1)f)[x]
= ψ(½ tr(z x*ε′x)) ϱ(x c* ε₀) f[x], where ε′, ε₀ are the standard forms of T and V₀. -/
lemma sourceTerm_radicalElt c z x f : D.sourceTerm T x (pairWeil V T a b (D.radicalElt c z, 1) f) =
  (stdAddChar E (toAdele (2⁻¹) * (z * (xᴴ * stdForm E s' * x)).trace)).1 • ϱ _
  (matToVec (x * cᴴ * stdForm E s₀)) (D.sourceTerm T x f) := by
  erw [zeroTerm.comp_apply, varrho_pairWeil, ← div_mul_cancel a, homSource_zeroTerm_pairWeil _ _ _ _
    _ 1 1, (by simpa [-conjTranspose_mul] using D.sourceTerm_varrho T 0 :)] <;> simp [radicalElt]
  rw [← stdAddChar_half, eq_comm, ← stdAddChar_half]; congr 3
  simp [← trace_conjTranspose, cᴴ.trace_mul_comm, (stdForm E _).trace_mul_comm,
    z.trace_mul_comm]; grind
end Space.Splitting

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.DualPair.PairSumNegation
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Modulus.isSchwartzBruhat_liftFn _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantGVolume _root_.GRHLean.instIsMulRightInvariantGfVolume _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reduction _root_.GRHLean.Modulus.primAddChar_reduction _root_.GRHLean.Modulus.reduction_algebraMap _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.conj_petersson _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.Space.formRep_apply _root_.GRHLean.Space.height_pos _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.below_comap _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dsCoeff_neg _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.lowerMask _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite-place action of a dual pair on data; explicit scalars at split places. Theta
functional is canonical, transported by isometries, multiplicative on orthogonal sums. Theta kernels
under orthogonal sums (seesaw factorisation) and negation of the form. -/

section

open _root_.Fintype _root_.GRHLean.G _root_.GRHLean.Gf _root_.Kronecker _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.GRHLean.Space _root_.Unitary

section

attribute [local simp] onHom_snd mem_Kf_iff pairWeil

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type} [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
  {Ψ : (n' × n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (E := E) (n := n' × n) A Ψ]
  {p : G (n := n) E s × G (n := n') E s'} {w : FinPlace E} (g : Gf E n)

@[simp↓] lemma onHom_snd_inv_mulVec x : (onHom p).2⁻¹.1.1 *ᵥ x =
  matToVec (p.2.2⁻¹.1.1 * vecToMat x * p.1.2.1.1) := kronecker_mulVec_eq_matToVec ..

@[simp] lemma G.onHom_atPlace : ((onHom p).2.atPlace w).1 =
  (p.2.2.atPlace w).1 ⊗ₖ (p.1.2⁻¹.atPlace w).1ᵀ := rfl

@[simp↓] lemma G.onHom_mem_supportedOn : p.1.2 ∈ supportedOn n A → p.2.2 ∈ supportedOn _ A →
  (onHom p).2 ∈ supportedOn _ A := by aesop

@[simp] lemma G.onHom_atPlace_mem : p.1.2.atPlace w ∈ Kw .. → p.2.2.atPlace w ∈ Kw .. →
  (onHom p).2.atPlace w ∈ Kw .. := by simp_all [mem_intGL, ← map_inv, ← Prod.snd_inv, mul_mem]

/-- The homomorphism sending a norm-one finite adele to the corresponding scalar matrix in the
finite adelic unitary group of rank n. -/
noncomputable def scalarFin (n : Type) [Fintype n] : unitary (𝔸f E) →* Gf E n := .codRestrict
    (.comp (GeneralLinearGroup.scalar n) toUnits) _ (by simp [star_mul_self_of_mem, U])

lemma G.mat_scalarFin ν : mat (s := s) (1, scalarFin n ν) =
  ((1, ν.1) : 𝔸 E) • 1 := by simp [scalarFin]; aesop

end

end

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n₁ n₂ : Type _} [Fintype n] [Fintype n₁]
  [Fintype n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (D : Std (n₁ := n₁) E σ s₁ s) {W V : Space E n s} (V₁ : Space E n₁ s₁)

attribute [local simp] Function.comp_def blockEmb diagonal Space.vecAtPoint dotProduct funext_iff
  mem_ratVectors

/-- For two spaces V, W with the same signs, some element g of the adelic unitary group G
carries the rational vectors of V (in standard adelic coordinates) into those of W. -/
lemma Space.exists_mapsTo_ratVectors : ∃ g : G E s, ∀ γ ∈ V.ratVectors, g • γ ∈ W.ratVectors :=
  (W.exists_eq_move V).elim
  (.imp fun | _, e, _, ⟨y, rfl⟩ => ⟨· *ᵥ y, by simp [e.2, mat, RingHom.map_mulVec]⟩)

/-- If g carries the rational points of the sum of lines with signs s into those of V, then
θ_V(ω(g)ϱ(x)vac) = ∏_i θ_i(ϱ(x_i)vac) for all adelic x, θ_i the chosen theta functional of
the line of sign s_i. -/
lemma Space.theta_vacElem_eq_prod_lineTheta {g} (h : ∀ γ ∈ (signedSpace E s).ratVectors, g • γ ∈
  V.ratVectors) x : V.θ (V.ω g (V.ϱ x V.vacElem)) = ∏ i, lineTheta (s i) (x i) := (V.mem_Γ_iff_range
  (g := g * _).2 (Function.swap (by simpa [-Pi.single_apply, Pi.apply_single fun _ ↦ @toAdele E ..]
  using! (V.mem_ratVectors_iff.1 <| h _ <| exists_mapsTo_ratVectors.choose_spec _ ⟨Pi.single · 1,
  rfl⟩)))).elim fun γ ↦ by erw [← theta_omega_ratEmbed γ⁻¹, theta_eq_rawTheta, rawTheta,
  dite_eq_left exists_mapsTo_ratVectors, ← exists_isThetaFunctional_signedSpace.choose_spec.2,
  ContinuousLinearMap.comp_apply, rep_apply_apply, rep_apply_apply]; aesop

lemma Space.vacElem_apply_eq_prod_lineTheta (h : ∀ y, V.vecAtPoint y =
  (signedSpace E s).vecAtPoint y) x : V.vacElem x = ∏ i,
  lineTheta (s i) (x i) := by simp_all [← V.theta_vacElem_eq_prod_lineTheta (g := 1), ratVectors]

end

attribute [-simp] map_zero

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.WeilData _root_.GRHLean.Space _root_.Equiv _root_.GRHLean.Std _root_.Std _root_.Fintype _root_.GRHLean.G _root_.ComplexConjugate _root_.GRHLean.Weil _root_.Int
variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [Fintype n'] [Fintype n₁] [Fintype n₂] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {S V : Space E n s}
  {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s}
  {g₁ : G E s₁} {g₂ : G E s₂}

omit [WeilData E] in
lemma Space.mem_ratVectors_hom {x} : x ∈ (S.hom T).ratVectors ↔
  T.x.1 * vecToMat x * S.x⁻¹.1 ∈ ratMatrices .. := by simp [mem_ratVectors_iff, hom,
  kronecker_mulVec_eq_matToVec, mem_ratVectors, mem_ratMatrices, matToVec]

attribute [local simp] funext_iff pairSign pairWeil mat_inv stdForm mem_ratVectors_hom
  weilMultiplier realMultiplier U.principalMinor_compl ContinuousAddEquiv.mk' Subtype.ext_iff

attribute [local simp ←] ext_iff Complex.inv_eq_conj AddChar.map_neg_eq_inv

lemma normNegOne_inv : normNegOne⁻¹.1.1 = -star (normNegOne.1.1 : 𝔸f E) := rfl

omit [WeilData E] in
@[simp] lemma G.det_neg : g.neg.det = g.det := by simp

end GRHLean
end


