-- Prove2me | Definitions.hex_31.hex_4c.Def_GRHPackT315
-- name    : GRHPackT315
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-11T06:58:44.408055+00:00
-- url     : https://prove2.me/theorems/314cfb88-28e9-5dff-833a-38b95be71d2e
-- title:
--   Definitions bundle GRHPackT315 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 5 declarations of that development: 1 definition, 1 instance and 3 theorems. The definitions and types are `GRHPack.DescentsVanish`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.FormalDegree`, `Lib.Weil.DualPair.DescentsVanishDef`, `New.Data.Magnitudes`, `New.DiscreteSeries.BesselExistence`.
--
--   **Imports.** It imports the bundles `GRHPackT235`, `GRHPackT279`, `GRHPackT290`, `GRHPackT294`, `GRHPackT298`, `GRHPackT299` and `GRHPackT300` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHPackT325`; the statements `GRHPack.AuxPair.descentsVanish_of_reflectionSum`, `GRHPack.descentsVanish_hypSum` and `GRHPack.period_eq_zero`; the proofs of `GRHPack.AuxPair.descentsVanish_of_reflectionSum`, `GRHPack.Space.exists_trace_eq` and `GRHPack.period_eq_zero`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT315 (ad038390-c3b8-5ef4-bba2-600589dcc0b0).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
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
import Mathlib.Algebra.Module.Submodule.Lattice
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
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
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
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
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
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Function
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
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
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
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Holder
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
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Duality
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
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.AddChar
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
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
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
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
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
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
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
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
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
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_3e.hex_0f.Def_GRHPackT235
import Definitions.hex_00.hex_b7.Def_GRHPackT279
import Definitions.hex_69.hex_37.Def_GRHPackT290
import Definitions.hex_84.hex_b0.Def_GRHPackT294
import Definitions.hex_0c.hex_40.Def_GRHPackT298
import Definitions.hex_ec.hex_3f.Def_GRHPackT299
import Definitions.hex_76.hex_3a.Def_GRHPackT300

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.DiscreteSeries.Character.FormalDegree
attribute [-instance] _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isHermInvolution_J₁ _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁ _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.AutChar.apply_det_ratEmbed _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.coe_det _root_.GRHPack.G.det_neg _root_.GRHPack.G.det_snd _root_.GRHPack.G.mat_onHom _root_.GRHPack.G.onHom_atPlace _root_.GRHPack.G.onHom_atPlace_mem _root_.GRHPack.G.onHom_mem_supportedOn _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.upperMeasure _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.Splitting.mat_radicalCentre _root_.GRHPack.Space.Splitting.radicalCentre_mem _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dataInner_pairWeil _root_.GRHPack.det_atPlace _root_.GRHPack.det_fst _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.holMinorsPi_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.localChar_det _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.onHom_snd_inv_mulVec _root_.GRHPack.pairChar_apply _root_.GRHPack.pairWeil_integrated_fin _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.trivialHecke
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Discrete series character on the compact Cartan by orbital integrals, and the
formal degree. The form here is only for U(p,q) and parameters with large gaps, for the explicit
coefficient of the lowest K-type. It gives the formal degree, and the stable sum of elliptic orbital
integrals as Weyl's character of the compact form, exact in the compact dual measure. Source:
Harish-Chandra, Discrete series for semisimple Lie groups II: explicit determination of the
characters, Acta Math. 116 (1966), Thm 16 (with part I, Acta Math. 113 (1965), Thm 3); Knapp,
Representation Theory of Semisimple Groups (1986), Thm 12.7.

This file: Orbital integral times denominators is an antisymmetric Laurent polynomial confined by
K-types. Orbital integral is Weyl's character minus off-orbit part, which lacks low monomials.
Formal degree equals Weyl's dimension polynomial, and (−1)^{pq} times the sum over permutations of
elliptic orbital integrals equals p!q! times the conjugate of Weyl's character. -/

open _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.GRHPack.Finset _root_.Finset _root_.AddMonoidAlgebra _root_.Equiv _root_.ConjAct _root_.InnerProductSpace _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap
  _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.Metric _root_.Int _root_.Finset.Int _root_.GRHPack.HCParam

attribute [-instance] FiniteField.instGrindPowIdentity IsOrderedRing.toIsStrictOrderedRing
  instIsCharPOfIsLeftCancelAddOfCharP

/-- Harish-Chandra: for λ of gap 500n³+10n⁵ and signature (p,q), deg_λ =
∏_{λ_j<λ_i}(λ_i−λ_j)/∏_{i<n} i!; for x in the torus with distinct entries, (−1)^{pq}
Σ_{σ∈S_n} ∫_G e_λ(g⁻¹(x∘σ)g) dg = p!q!·conj χ(x), χ the character of U(n) of highest weight
λ−ρ.

Known result: Discrete series character on the compact Cartan by orbital integrals; formal
degree. -/
lemma Orbital.harish_chandra_degree_and_orbital {n : Type} [Fintype n] {ε} {l : HCParam ε} [Nonempty
  n] (hg : l.HasLargeGap (10 * Fintype.card n ^ 5)) : l.formalDegree = weylDimensionPoly l ∧ ∀ x,
  x.Injective → (-1) ^ #(oppositePairs ε) * ∑ σ : Perm n, ∫ g, l.dsKernel (g⁻¹ * diagTorus ε (x ∘ σ)
  * g) = #{σ : Perm n | ε ∘ σ = ε} * star (l.compactForm.lowestKType.kTypeChar (diagTorusK x)) := by
  let h := 500 * Fintype.card n ^ 3 + 10 * Fintype.card n ^ 5; have g : l.HasGap h := by lia
  let o := (-l).compactForm.lowerCount Eq; let κ := paramAddRho l + o
  have hκ a : l a + Fintype.card n - 1 = 2 * κ a := by
    simp [κ, o, lowerCount]; grind [two_mul_paramAddRho, twoRho, card_lt_add_card_gt_add_one g.1 a]
  have k s : (toHCParam s l).lowestKType + (toHCParam s l).lowerCount Eq =
    κ - (-toHCParam s l).lowerCount Ne := by simp [κ, o, lowestKType, twoRho, lowerCount,
    filter_and, filter_not, sdiff_inter_right_comm, funext_iff]; grind
  have vt : l.rootProd Eq * l.rootProd Ne =
    l.compactForm.rootProd Eq := by simp [rootProd, prod_filter, ← prod_mul_distrib]; grind
  obtain ⟨W, G, ⟨P, aP, eP, ht⟩, σ, s1, lk⟩ := by simpa [↓k, lowerCount, Pi.sub_def] using
    (weyl_character_kTypeChar g.signs_one.1
    g.signs_one.isKDominant_lowestKType).2, by exact_mod_cast g.3, exists_laurent_orbital_integral l
    hg, orbital_eq_char_sub_offOrbitIntegral g; set N := 4 * Fintype.card n ^ 2
  set D := (-l).rootProd Ne; let δ := (-l).lowerCount Ne; let s : ℂ := (-1) ^ #(oppositePairs ε)
  have e : D = s • l.rootProd Ne := eq_of_torusEval_eq fun x ↦ by
    simp [D, s, torusEval_rootProd_noncompact, g.1, g.neg.1, ← mul_assoc,
      ← prod_neg]; left; congr! 1; grind [HasGap, oppositePairs]
  let c := l.formalDegree * l.compactForm.lowestKType.kTypeNormSq * s / σ; let E ε :=
    D ^ N * alternant ε κ; let b := κ + N • δ
  have nn r [DecidableRel r] x γ (c : (l.compactForm.rootProd r * D ^ N).1 γ ≠ 0) :
      o ⬝ᵥ (x + (-l).compactForm.lowerCount r + N • δ) < o ⬝ᵥ x + o ⬝ᵥ γ + h := by
    simp [add_assoc, ↓dotProduct_add, dotProduct, δ, o,
      lowerCount]; grw [← ((mul_mem (rootProd_mem_leadingMonomials l.compactForm r l) (pow_mem
      (rootProd_mem_leadingMonomials l Ne l) N)).2 γ (by simpa [e, smul_pow, s] using c)).1 _]
    (repeat grw [card_le_univ]); simp [N, h]; rw [← sub_pos]; ring_nf; positivity
  have m i j (p : l j < l i) : o i < o j ∧ b j < b i :=
    ⟨by grind [two_mul_paramAddRho g, Pi.add_apply], by
    simp [b, δ, lowerCount]; by_cases N * Fintype.card n < κ i - κ j; grw [card_le_univ]; lia
    apply add_lt_add_of_lt_of_le <;> (try gcongr 3) <;> grind⟩
  -- levels of `D ^ k` times a function supported in the Weyl translates of the cone
  have lev {k a} P : IsConeSeriesMultiple l a (D ^ k) P → a + k • δ = b → P.1 b = 1 ∧ ∀ γ,
    P.1 γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b := fun ⟨t, hf, ht⟩ d ↦ by
    simp [hf]; clear * - m g ht d
    have := by simpa [leadingMonomials] using pow_mem (rootProd_mem_leadingMonomials (-l) Ne o) k
    have e γ β (c : (D ^ k).1 β * t (-β + γ) ≠ 0) : ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w +
        ite (β ∘ w = k • δ) 0 1 ≤ o ⬝ᵥ b := (ht.2 _ (right_ne_zero_of_mul c)).elim fun μ ⟨j, p⟩ ↦ by
      obtain ⟨w, q, rfl⟩ := by simpa [comp_symm_eq] using inv_surjective.exists.1 (
        exists_ne_zero_of_sum_ne_zero (j ∘ (alternant_apply _).trans))
      simp [rootCone, Pi.add_comp, Pi.neg_comp, ← d] at *
      grind [(@torusEval_comp_eq_mul_iff _ _ (D ^ k) w 1).1 (by simp [D,
        torusEval_rootProd_noncompact_comp g.neg.1, ← q])]
    refine ⟨(Finset.sum_eq_single (k • δ) (fun _ _ n ↦ by_contra (e _ _ · |>.elim fun w _ ↦ ?_))
      (by grind)).trans (by grind), by grind [exists_ne_zero_of_sum_ne_zero, Finsupp.sum]⟩
    simp [imp_iff_not_or] at m; simp_all [show ⇑w = id by ext i; grind [m i (w i), m (w i) i,
      HasGap, dotProduct_add_gain_le_comp_perm o b (fun i j ↦ by grind [m j i, HasGap]) w i]]
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := lev _ ht (by grind), lev (E ε) ⟨_,
    AddMonoidAlgebra.coeff_mul_apply_left _ _, by
    rw [alternant_apply, Fintype.sum_eq_single 1] <;> simp [funext_iff, Perm.ext_iff]
    grind [HasGap], by simp [rootCone]; grind⟩ rfl
  suffices R : P = c • E ε by
    simp [*] at p1
    refine ⟨by simpa [c, s, abs_of_pos, formalDegree_pos hg, s1,
      ← weyl_dimension_formula g.signs_one, field, ne_of_gt] using congr(‖$p1‖), fun x u ↦
      star_injective (mul_left_cancel₀ (torusEval_rootProd_ne_zero l.compactForm Eq u) ?_)⟩
    have a τ := congr(Perm.sign τ * torusEval (x ∘ τ) $R)
    have := @torusEval_rootProd_ne_zero
    simp [↓eP, *, E, pow_succ', ← mul_assoc, ← Int.cast_mul, mul_comm s, field,
      s, weyl_denominator g.signs_one.1 ▸ (torusEval_comp_eq_mul_iff
      _).2 (isWeylAntisymm_alternant _ rfl)] at a
    simp [dsKernel, integral_conj, mul_sum, ← mul_assoc, *, mul_left_comm _ (#_ : ℂ)]
    simp [alternant, torusEval, mul_sum, ← sum_filter, mul_left_comm, sum_comm,
      ← by simpa [det_apply', mul_sum] using (fun w ↦
      (det_transpose _).trans (det_permute' w⁻¹ (Matrix.of fun a b ↦ (x a).1 ^ κ (w b))))]
  ext γ; by_contra z; have ⟨w, hw, u⟩ := by_cases (fun _ ↦ q2 γ <| by simp_all) (p2 γ)
  have y : (E 1).1 (γ ∘ w) = w.sign * (E ε).1 γ := .trans ?_ ((torusEval_comp_eq_mul_iff w).1
    (by simp [E, *, torusEval_rootProd_noncompact_comp g.1, (torusEval_comp_eq_mul_iff w).2,
    isWeylAntisymm_alternant w, field]) _)
  apply z; simpa [aP w, *, field] using coeff_eq_zero_of_low_level g (P :=
    P - c • E 1) (Q := -(l.formalDegree * s / σ) • _) (by
    simp_all [E]; grind [norm_zero]) (m · · · |>.1) _ (u.trans_lt ∘ nn _ _ · ∘ right_ne_zero_of_mul)
  simp [E, AddMonoidAlgebra.coeff_mul_apply_left, alternant_apply, Finsupp.sum]; congr! with β B v
  specialize nn Ne κ β; simp [rootProd, lowerCount.eq_unfold] at nn ⊢; intro; funext i
  grind [dotProduct_add_gain_le_comp_perm o κ (by grind [Pi.add_apply]) v i, dotProduct_add,
    dotProduct_neg]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Weil.DualPair.DescentsVanishDef
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.Parameters.instWeilDataE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
set_option maxSynthPendingDepth 3

open GRHPack

/-! A step of the proof of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth,
rapid decay.

This file: Predicate: all theta descents with data vacuum at given places vanish. -/

/-- All descents g ↦ ∫θ(ω_{a,1}(g,h)f)Y(h)dh of Y from U(V) to U(W) vanish, for data f that are
the vacuum at the places of S ∪ S̄. -/
def DescentsVanish {E n m} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t} (W :
  Space E n s) (V : Space E m t) a S Y := ∀ f, Space.projOn _ S f = f →
  Space.lift (pairThetaKer W V a 1).swap f Y = 0

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Data.Magnitudes
attribute [-instance] _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.IsClassFunction _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.norm_fromBlocks _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
data. -/

noncomputable section

open _root_.Real _root_.GRHPack.Set _root_.Set _root_.GRHPack.Finset _root_.Finset _root_.Set.Finset _root_.GRHPack.Nat _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace Data

variable {P} {κ : ℝ} (D : Data P κ) {F G l l' c : ℝ} {A B : ℕ} {u}

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

instance instHasLogUpperSumRealHAddOfCastCard {κ S} {v : κ → ℝ} [D.HasLogUpper #S l] [g : ∀ y, D.HasLogUpper (v y) l'] :
  D.HasLogUpper (∑ y ∈ S, v y) (l + l') :=
  hasLogUpper_of_abs_le (by simpa using norm_sum_le_of_le S (f := v) fun y _ ↦ (g y).1)

attribute [grind] t h w

end Data
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.DiscreteSeries.BesselExistence
attribute [-instance] _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.discreteTopology_Gamma _root_.GRHPack.Space.fact_embFin_injective _root_.GRHPack.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.compactSpace_LocInt _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHPack.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeCosets _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInvertibleMatrixComplexComplexLinearPart _root_.GRHPack.instInvolutiveStarFinPlace _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNormedSpaceComplexSubmoduleElem _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instStarRing𝔸f _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_decompGroup _root_.GRHPack.isClosed_inertiaGroup _root_.GRHPack.isOpen_ker_cycCharMod _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.AutChar.apply_det_ratEmbed _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.det_paddedLeading _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.FockDualPair.centredParam _root_.GRHPack.G.coe_det _root_.GRHPack.G.det_neg _root_.GRHPack.G.det_snd _root_.GRHPack.G.mat_fst _root_.GRHPack.G.mat_mul _root_.GRHPack.G.mat_neg _root_.GRHPack.G.mat_onHom _root_.GRHPack.G.mat_one _root_.GRHPack.G.mat_reindex _root_.GRHPack.G.mat_snd _root_.GRHPack.G.mat_sum _root_.GRHPack.G.onHom_atPlace _root_.GRHPack.G.onHom_atPlace_mem _root_.GRHPack.G.onHom_mem_supportedOn _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.Gf.codRestrict_apply _root_.GRHPack.Gf.coe_inv _root_.GRHPack.Gf.coe_mul _root_.GRHPack.Gf.coe_mul' _root_.GRHPack.Gf.coe_one _root_.GRHPack.Gf.subtype_apply _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IntegralPlace.IsStdLevel.gauge _root_.GRHPack.IsClassFunction _root_.GRHPack.Kf.map_apply _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.Modulus.factor_reductionK₀ _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.Splitting.mat_radicalCentre _root_.GRHPack.Space.Splitting.radicalCentre_mem _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.block_val _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dataInner_pairWeil _root_.GRHPack.detOn_apply _root_.GRHPack.det_atPlace _root_.GRHPack.det_fst _root_.GRHPack.extendGL_mul_inclMatrix _root_.GRHPack.fockMatrixCoeff _root_.GRHPack.holMinorsPi_one _root_.GRHPack.inclMatrix_transpose_mul_self _root_.GRHPack.linkMatrix_mulVec _root_.GRHPack.localChar_det _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.onHom_snd_inv_mulVec _root_.GRHPack.pairChar_apply _root_.GRHPack.pairWeil_integrated_fin _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.posProj_mul_self _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.signMatrix_neg _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdSpace_embFin _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.translatePairing _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Record tying a Bessel system to its weight, degree and discrete series projector. Point
of controlled size, from Lagrange weights, where the Bessel phases cancel. A discrete series Bessel
function explicitly large at a point where phases cancel. -/

open _root_.GRHPack.Matrix _root_.Matrix

open _root_.Fin _root_.Matrix.Fin _root_.GRHPack.Subgroup _root_.Subgroup _root_.Complex _root_.ComplexConjugate _root_.GRHPack.Filling _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.IsHermInvolution MatMul _root_.GRHPack.MeasureTheory _root_.MeasureTheory
  _root_.Matrix.Norms.L2Operator
variable (𝔰 : Shape)

attribute [simp] ofDiv

variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]

attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe

/-- Assume `IsSteep`, p unitary, `lowestKType` 1 u = (0,…,0,a), B ≥ 1, 3B+a ≤ 2b², b ≥ 8(ϱ+1).
For some x with `besselSize` x ≤ b^{5(ϱ+1)}, the map `besselPairHom` x satisfies `IsTwoFactor`, with
phase σ − σ̄, σ(s) = `simpleRootSum` of s. -/
lemma IsSteep.exists_isTwoFactor_besselPairHom {X} [Fintype X] {B} {l : HCParam ε} {e :
  X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} (H : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ) {u : HCParam 1}
  {a : ℕ} (ha : ∀ i, u.lowestKType i = ite (i = τ (.inr ())) a 0) {b} (hB : 1 ≤ B) (hb : 3 * B + a ≤
  b ^ 2 * 2) (b1 : 8 * (𝔰.ϱ + 1) ≤ b) : ∃ x, besselSize x ≤ b ^ (5 * 𝔰.n) ∧ IsTwoFactor l u
  (besselPairHom x) (τ ∘ .inl) B e fun s ↦ simpleRootSum s.1.1 - conj (simpleRootSum s.1.1) := by
  let t i := l.lowestKType (e (.inr i)) - a
  have : 1 ≤ b := by bound
  have tb i : t i ^ 2 ≤ b ^ 5 := by simp [t]; nlinarith [(H.weight_mem i).symm, sq_nonneg (b ^ 2)]
  have ⟨c, c1, hc⟩ := exists_lagrange_weights (.vecCons (f :=
    t) (H.weight_strictAnti.add_const _) (sub_neg.2 (by rify; linarith [(H.weight_mem 0).2])))
  let C := (fromBlocks (l := X) 1 0 0
    (of fun i n ↦ (c 0 ^ 0 ^ n * t i ^ n / c i.succ : ℂ))).submatrix e.symm id
  let V := p.p.1 * C
  have hC : ∀ {a b}, a.elim 0 .pred + b.elim 0 .pred ≤ 2 * 𝔰.ϱ → (Vᴴ * 𝔰.J₁ * V) a b = fromBlocks
      1 0 0 (of fun j k ↦ ite (j + k = 0) 1 (ite (j + k = 2 * 𝔰.ϱ + 2) (-1) 0)) a b := by
    simp [V, ↓gram_mul, p.gram_eq, ↓mul_apply (N := C), signMatrix, reindex_equiv e, C, H.sign_inl,
      H.sign_inr, @eq_comm X]
    intro a b h; linear_combination (norm := skip) c 0 ^ 0 ^ a * c 0 ^ 0 ^ b * congr(ofReal
      $((hc (.X ^ (a + b)) (by simp; norm_cast; lia)).trans (sum_univ_succ _)))
    simp [mul_add, mul_sum, pow_succ, zero_pow_eq]; grind [ofReal_eq_zero, ofReal_one]
  let f := @Sum.map X _ Unit ℕ id 0 ⊕ᵥ .inr ∘ .succ ∘ @val 𝔰.n
  let Y := inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
  have ⟨g, z⟩ : ∃ g : 𝔰.G₁, (g.1 * p.p).1 * C.submatrix id f = Y := by
    simp [-Subtype.exists]; refine witt ⟨I, by simp⟩ isHermitian isUnit ⟨_,
      (Matrix.mul_assoc ..).trans (nonsing_inv_mul _
      (det_eq_one_of_unitriangular (lev := 0 ⊕ᵥ Fin.val) (Z := diagonal (1 ⊕ᵥ -1) * (Vᴴ *
      𝔰.J₁).submatrix (f ∘ .inl ⊕ᵥ (.inr <| 2 * 𝔰.ϱ + 1 - Fin.val ·)) id * _) (fun a b h ↦ ?_) ▸
      isUnit_one))⟩ ⟨_, inclMatrix_gram_eq_one (by simp)⟩ (ext fun a b ↦ (hC ?_).trans ?_)
    on_goal 3 => erw [Matrix.mul_assoc, diagonal_mul, hC]
    all_goals revert a b; simp [mul_apply, Y, splitGram, middleGram, f]; grind
  use g, pow_succ' b _ ▸ ge_trans (by gcongr) (besselSize_le_of_dual g (by bound) (.toLp 2 <| Vᵀ <|
    .inr ·.succ) (fun k ↦ by ext; simpa [frameVector, Y, ↓mul_inclMatrix] using! (congr((g⁻¹.1.1 *
    $z) _ (.inr k)).symm)) (fun k h ↦ (l2_opNorm_mulVec _ (.toLp 2 _)).trans (le_of_sq_le_sq (by
    simp [CStarRing.norm_of_mem_unitary p.2, PiLp.norm_sq_eq_of_L2, reindex_equiv e, div_pow,
      pow_right_comm _ _ 2]; grw [← (c1 _).1, tb]; simp [← pow_mul]
    grw [(by bound : _ + 2 ≤ b), ← pow_succ']; gcongr; lia) (by bound))) fun a b h ↦ .trans
    (dotProduct_comm ..) (by simpa +arith using! @hC (.inr a.succ) (.inr b.succ) h))
  have hq := gram_mul_of_gram_eq g.2 p.gram_eq; set q := _ * p.p
  have J s : subOnePair (besselPairHom g) s = (q⁻¹.1 * (s.1.1 - 1) * q,
    s.1.2.1.1 - 1) := by simp [q, besselPairHom, frameEquiv, U.conj]
  refine ⟨H, fun s ↦ ?_, fun s ↦ ?_, by simp [simpleRootSum_mul]; intros; ring, by simp, by
    simp [ha], by simp [ha, ite_nonneg], fun v hw ↦
    (exists_unitary_sub_one_eq_inclMatrix τ (by simp) hw.1).rec fun (⟨k, _⟩ : USign 1) hk ↦
    ⟨𝔰.besselGraphChart (1, ⟨k, by rwa [← signMatrix_one]⟩), (J _).trans (Prod.ext ?_ hk)⟩⟩
  rw [HCParam.phase, J, trace_mul_comm, mul_assoc, trace_mul_cycle]
  set D := _ * q⁻¹.1
  have d i := by simpa [↓mul_inclMatrix, Y, f, @eq_comm 𝔰.BesselIndex i] using (z ▸ by
    simp [D, q.1.mul_apply, f, C, t, reindex_equiv e, H.weight_eq_zero, sum_mul, ← sum_add_distrib]
    constructor <;> congr! 1 <;> ring : ∀ j, let m := Sum.map id castSucc j
    (D * Y) i m = (f m).elim (fun _ ↦ 0) (Y i m * a + Y i (.inr (j.elim 0 succ)) * c 0 ^ 0 ^ ·))
  have o : ∀ c x, 𝔰.besselFrame c = .inr x ↔ c = 𝔰.top ∧ .inl (.inr ()) = x := by simp
  rw [← sub_eq_zero, ← besselGraph_trace_mul_sub_eq_zero s (M := D - besselCharMatrix
    (𝔰.middleGram 1)) (by simp [besselCharMatrix, *, splitGram, ↓Sum.forall, ↓fun b
    j ↦ by simpa [mul_apply, splitGram, d, add_mul] using (congrFun₂ (show 𝔰.J₁ * D =
    Dᴴ * 𝔰.J₁ by simp [D, signMatrix, ← gram_inv_of_gram_eq hq, mul_comm,
    conjTranspose_nonsing_inv, ← mul_assoc (diagonal _)]) (.inl b) j)]; lia)]
  simp [↓trace_besselCharMatrix_mul, simpleRootSum_inv,
    simpleRootSum_eq_zero_of_mem_besselH, -val_toBesselH_apply_coe]
  simp [trace, mul_apply, diagonal, reindex_equiv τ, *]; ring
  rw [J, trace_mul_cycle, ← sub_eq_zero,
    ← besselGraph_trace_mul_sub_eq_zero s blockTriangular_one]; simp [trace]; ring
  have m i x := by simpa [f, C, mul_apply, reindex_equiv e, Y] using congrFun₂ z i (.inl (.inl x))
  erw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]; simp_rw [← Matrix.mul_assoc, mul_inclMatrix]
  ext i; revert i; simp [mul_apply, m, (eq_add_of_sub_eq hk : k.1 = _), reindex_equiv τ,
    fun x j ↦ by simpa [mul_apply, m, splitGram, middleGram, signMatrix, diagonal,
    H.sign_inl] using congrFun₂ hq (e (.inl x)) j]

open _root_.ContinuousLinearMap _root_.ENNReal _root_.GRHPack.HCParam _root_.InnerProductSpace

lemma isProperMap_fst_besselPairHom {𝔰 ε} [Frame 𝔰 ε] (x : 𝔰.G₁) : IsProperMap
  ((MonoidHom.fst ..).comp (besselPairHom x)) := ((Homeomorph.smul (x⁻¹ : ConjAct _)).trans
  frameEquiv.toHomeomorph).isProperMap.comp (isProperMap_fst_of_compactSpace.restrict inferInstance)

end GRHPack


