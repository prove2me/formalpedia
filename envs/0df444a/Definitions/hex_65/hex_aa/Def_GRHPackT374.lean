-- Prove2me | Definitions.hex_65.hex_aa.Def_GRHPackT374
-- name    : GRHPackT374
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-11T07:27:14.048497+00:00
-- url     : https://prove2.me/theorems/65aab466-9571-5746-b63f-75921b567849
-- title:
--   Definitions bundle GRHPackT374 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 2 declarations of that development: 2 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Rows.LineArithmetic`, `New.Seesaw.BesselGeneric`.
--
--   **Imports.** It imports the bundles `GRHPackT368` and `GRHPackT369` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT377` and `GRHPackT378`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT374 (e460c375-9c40-594b-bcc8-dd6920e91ffe).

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
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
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
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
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
import Mathlib.Algebra.Order.Floor.Semifield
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
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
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
import Mathlib.Analysis.Calculus.Deriv.Pi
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
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Countable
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
import Mathlib.FieldTheory.Finite.Extension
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
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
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
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Span.Defs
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
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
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
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.CompactlySupported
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
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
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
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Order.SetNotation
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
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
import Mathlib.RingTheory.Artinian.Instances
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
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.LocalSubring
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
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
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
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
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
import Mathlib.Tactic.Rify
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
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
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
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.LocallyConstant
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
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_74.hex_a2.Def_GRHPackT368
import Definitions.hex_04.hex_55.Def_GRHPackT369

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.New.Rows.LineArithmetic
attribute [-instance] _root_.GRHPack.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHPack.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHPack.Data.Pair.instHasLogUpperCastRealZOfT _root_.GRHPack.Data.gridChar_hasWeight _root_.GRHPack.Data.instFactNeRingOfIntegersEHPowGbOfNat _root_.GRHPack.Data.instLbHPowRealNatOfNatϱHMulLb _root_.GRHPack.Data.instNeZeroNatB₁ _root_.GRHPack.Data.instNeZeroNatCondB₁OfNat _root_.GRHPack.Data.instNonemptyY _root_.GRHPack.Data.instUbCastRealRrLogLx₁ _root_.GRHPack.Data.unitarySignFrameY _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHPack.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHPack.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_torsionBy _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousStarLocProd _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFintypeCosets _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAdelicLocProdO _root_.GRHPack.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexLevel _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUnramCMFieldE _root_.GRHPack.isProper_pi _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.localChart _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁
attribute [-simp] _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.IntegralPlace.IsStdLevel.gauge _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHPack.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.graphSplitting _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.iwahoriDegree _root_.GRHPack.levelGU_inf_one _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.relEval _root_.GRHPack.sqrt_eq_sqrt_cornerDefect _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAboveG _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.translatePairing
set_option maxSynthPendingDepth 3

open GRHPack

/-! Twisted theta forms lie on one line. Explicit theta forms on U(W_j), whose coefficient vectors
are integral off the conductor and small when untwisted, are for every twist multiples of one
twist-free form, with squared ratio a product of Hecke L-value ratios and a power of the conductor's
norm, and this gives the number carrying the twist. The rank one case (the lift is a scalar of
square modulus an L-value), twisting on a square block and integral theta data are known. Related
work: T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures
attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and
p-adic L-functions, 2005.

This file: Coefficient vectors are integral off the conductor and small when untwisted. -/

open _root_.RingHom _root_.ComplexConjugate _root_.GRHPack.Finset _root_.Finset _root_.Fintype _root_.GRHPack.Ideal _root_.Ideal _root_.GRHPack.Matrix _root_.Matrix _root_.MvPolynomial _root_.NeZero _root_.Real _root_.Sum

variable {P} {D : Data P P.c} (j : D.LiftIndex)

/-- One c ≠ 0, depending on j, makes every y = conj(c·`Data.lineMultiplier` ϑ j i h) integral at h
(`weylGauge` ≤ 1) for all ι: ℂ → ℂ_p, p prime to N(Q); if Q = ∅, all Aut(ℂ)-conjugates have squared
norm ≤ exp(rB₀).

Twisted theta forms lie on one line. -/
lemma Data.lineMultiplier_integral_and_small : ∃ c ≠ (0 : ℂ), ∀ i ϑ h, let y := star (c •
    lineMultiplier ϑ j i h); (∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
    weylGauge _ 0 h y ≤ 1) ∧ (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp (D.r * D.B₀)) := by
  have ⟨n, d, H, H₀, H₁, hQ⟩ := exists_denom_linePolyCoords j
  grw [(card_detIndex j _).2, sum_const, smul_eq_mul] at d; have g :=
    d.trans (D.nat_le_of_hasLogBound (B := D.gProd))
  obtain ⟨⟨c₀, _, K₀⟩, ⟨c₁, _, K₁⟩, ⟨c₂, _, K₂⟩, c, _, E⟩ := exists_modKernel_integral_bound
    (Fin D.m) D.CarrierIndex D 0, exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0,
    exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D n,
    exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace _ (BigIndex j))
  use D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ *
    c, by simp [ne]; grind [norm_zero]
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  rw [(?_ : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
    (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
    ((_ * conj _ : ℂ) • c₂ • modKernelBilin _ _ _ _ _ (1, _) (1, h) _ ∘ (H • linePolyCoords j i)))]
  use fun p _ _ hp ↦ ?_, fun _ φ ↦ let σ := starRingAut.trans φ; by
    grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 (sqrt_weylNormSq_classSum_le
      φ fun u ↦ sqrt_weylNormSq_classSum_le _ fun v ↦ sqrt_weylNormSq_le_of_dual σ fun w k ↦ by
    simp_rw [dotProduct_smul, dotProduct, Function.comp, ← smul_eq_mul (w _), ← map_smul, ← map_sum]
    rw [smul_eq_mul, map_mul, map_mul]
    refine norm_mul_le_of_le (norm_mul_le_of_le ((K₀ v u ?_).2 ?_ ?_ ?_ ?_ _ 1 1 ?_ ?_) ((K₁ h
      ?_).2 ?_ ?_ ?_ ?_ (starRingAut.trans σ) 1 1 ?_ ?_)) ((K₂ _ _ _ ?_).2 ?_ ?_ g ?_ σ _ _ (fun σ
      _ ↦ by rw [lPlusDatum]; split; simpa using! norm_sum_le_of_le univ fun _ _ ↦
      ((σ.toRingHom.compAddChar _).norm_apply _).le; simp) fun z hz ↦ by
      specialize k ((H : ℂ) • eval z ∘ linePolyCoords j i); grw (transparency :=
        default) [weylNormSq_comp_smul, (weylNormSq_linePolyCoords_le j _ _ σ z).2 ⟨fun τ a b ↦
        (hY (.comp σ (Φ τ)) ..).trans (by simpa using D.le_of_hasLogBound), hz⟩, (card_detIndex j
        _).2] at k; simpa [dotProduct] using k; use D.le_of_hasLogBound) <;> simp +contextual
      [smul_sum, smul_comm (_ ^ n), -aeval_eq_bind₁, apply_ite, *,
      -zsmul_eq_mul, ↓card_rowIndex] <;> clear * - <;> grind)).2]
    clear * - g d H₀ H₁; repeat grw [D.card_stdClasses_le_exp principalLevel_le_Kf]
    grw [H₁, g, card_eq_nat_card, card_GL_le, Modulus.card_resRing_le
      (levelModulus_ideal_le norm_mul_gProd_pow_mem_modulus), ← le_exp_of_log_le]
    all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul, twist_one_spec]
    grw [d]; use D.le_of_hasLogBound
  swap; ext l; simp [Y, -Pi.single_apply, inv_mul_cancel_comm, ← Pi.evalAlgHom_apply ℂ _ l (_ • _),
    lineMultiplier, bigChar, E, carrierXi, mul_classSum,
    map_classSum, ↓← Int.cast_smul_eq_zsmul ℂ H, modKernelI]; ac_rfl
  iterate 2 apply weylGauge_classSum_le_one _ (card_classAut_dvd_chosenGroupOrder (by simpa using
    D.nat_le_of_hasLogBound) le_rfl); intro
  rename_i w _; let ι := ιₚ.comp conj
  choose γ hγ _ using fun {n} [Fintype n] ↦ (exists_mul_mem_integralAbove p · 1 (stdSpace D.E n))
  erw [one_smul, star_smul, weylGauge_smul]; use mul_le_one₀ (by
    simpa [modKernel_embFin_mul (twistedChi_hasWeight ..) .one, by simpa using
      (modKernel_embFin_mul (L := Fin j) .one e.2 · · 1 1 (γ h)
      1)] using! norm_mul_le_of_le (@(K₀ _ _ (by simp)).1 p _ ⟨ι⟩ hp (hγ _) (hγ _)
    (by simp)) ((K₁ _ (by simp)).1 _ hp (by simp) (hγ h) (by simp))) (norm_nonneg _) ?_
  erw [← (?_ : (stdSpace ..).weightRep _ 0 _⁻¹ _ = star _), ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ (hγ _)]
  use fun l ↦ @(K₂ _ _ _ (hQ i (D.shortRows i * (γ _).1.1ᵀ) l).1).1 p _ ⟨ι⟩ hp
    (sum_mem_integralAbove 1 1 (by simp) (sum_mem_integralAbove _ _ (hγ i.1.out) (hγ w))) (hγ h)
    ((hQ ..).2 _ fun τ x y ↦ let σ := ι.comp (Φ τ); by simpa [← Matrix.map_mul,
      shortRows, ← transpose_mul, mul_assoc, Function.comp_def] using! ((adeleExtension_mem_intGL σ
      (hγ i.1.out)).isIntMatrix.mul (N :=
      .map _ (adeleExtension σ)) (norm_adeleExtension_le_one _ <| hL · ·) y x))
  apply star_injective ((map_weightRep conj ..).trans _); ext
  simp [weylRep, mulVec_eq_sum, RingHom.comp, @starRingEnd_apply D.E, ← modKernelBilin_apply,
    -zsmul_eq_mul, mul_left_comm _ c₂, ← mul_sum, ← smul_sum, -coe_units_inv]
  simp_rw [← smul_eq_mul (schur ..), ← map_smul, ← map_sum]
  congr 2; apply (modKernel_embFin_mul e.1 e.1 ..).trans
  erw [twoSidedSubst_firstColsCoord _ _
    (.trans (congrArg _ (congrArg _ ?_)) (twoSidedSubst_stackedDetProd _ (detRows j i) ..))]
  simp [← modKernelBilin_apply, ← map_det, mul_pow, ← card_detIndex_add_bigCharExp,
    add_assoc, -card_sum, ← mapMatrix_apply]
  field_simp [prod_ne_zero_iff]
  ext τ (k | k) x (y | y | y | y) <;> simp [U.sum, detRows, mul_apply,
    inclMatrix] <;> split <;> simp [eq_comm]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Seesaw.BesselGeneric
attribute [-instance] _root_.GRHPack.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHPack.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_torsionBy _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeCosets _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAdelicLocProdO _root_.GRHPack.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.IntegralPlace.IsStdLevel.gauge _root_.GRHPack.IntegralPlace.volume_setOf_mul_mem _root_.GRHPack.IsPullbackVia _root_.GRHPack.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHPack.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHPack.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.levelGU_inf_one _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.star_evalPlaces
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: general results applied to the objects of this proof.

This file: Names for column coordinates and projection to rows on the data. Transformation law,
support and normal form of the Bessel seed of the Poincaré series. -/
seal Finset.univ Finset.sum Finset.prod

variable {P} (D : Data P P.c) {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η}
  [Frame 𝔰 ε] (h : S.Fits V l kw Y η)

attribute [local simp] Filling.Fits.adelicEquiv_ratEquiv Filling.Fits.finiteEquiv_inclX mul_assoc
  conjWeylRep

variable [WeilData E]

/-- Under `Filling.IsAdmissible`, if jc = −(gϖ)⁻¹ (j = `WeilData.j`, c the scale of the grading),
the
Poincaré series over the rational Bessel subgroup of an algebraic form ψ of level Kc
satisfies the hypotheses `Grading.IsGeneric` of the unfolding step on Y. -/
lemma Filling.Fits.isGeneric_poincare ψ [S.IsAdmissible] (hjc : WeilData.j * Y.c = -(S.g * S.ϖ :
  E)⁻¹) : Y.IsGeneric (h.poincare (h.columnCoords ψ) Y.ratBessel) := by
  choose F L C using fun g ↦ (by_contra fun H ↦ H ⟨0, fun u y k ↦ .trans (by_contra fun e ↦ H
    ((h.exists_besselFin_mul_mem_of_ne_zero _ e).elim fun r ⟨hr, l⟩ ↦
    (Y.exists_unipotent_mul_inclX (inv_mem (mul_mem hr (Y.unipotent_le_besselGroup u.2)))).elim
    fun m ⟨_, a, d⟩ ↦ ⟨_, fun n x i ↦ by
    nth_rw 1 [← inv_mul_cancel_left _ x, d, mul_assoc, ← mul_assoc, poincare_bessel_normal_form,
      map_mul h.adelicEquiv, simpleRootSum_mul, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul,
      mul_assoc] <;> simp [*, mul_mem, ← h.mem_unipotent_iff.1]
    simpa using mul_mem l (mul_mem (inv_mem k) i), by fun_prop⟩)) (by simp), by fun_prop⟩ :
    ∃ F, (∀ (n : Y.unipotent) x,
    (g⁻¹ * x).2 ∈ S.stdPrincipalLevel → h.poincare (h.columnCoords ψ) _ (n * x) =
    stdAddChar E (_ * simpleRootSum (h.adelicEquiv n)) * F x) ∧ Continuous F)
  have K g x := by simpa [simpleRootSum_eq_zero_of_mem_besselH] using L g 1 x
  use continuous_of_cover_nhds (⟨·, S.stdPrincipalLevel.2.preimage_of_continuous.mem_nhds
    (by simp)⟩) (C · |>.continuousOn.congr (K _)), h.poincare_rat_mul _, fun g n hn _ ↦ ?_
  erw [L g ⟨n, hn⟩, K g, (?_ : Y.shift = toAdele Y.c.1 • besselCharMatrix _), smul_mul_assoc,
    Matrix.trace_smul, trace_besselCharMatrix_mul (h.adelicEquiv n), simpleRootSum_inv,
    ← stdAddChar_half (E := E), ← hjc] <;>
    simp [h.mem_unipotent_iff.1.1 hn, Y.c.2, div_eq_inv_mul, mul_add]
  rcases 𝔰 with ⟨_ | _⟩ <;> simp [Grading.shift, besselCharMatrix, ← Matrix.ext_iff, h.index_eq,
    Shape.besselIndexEquiv, splitGram, middleGram, besselFrame,
    Fin.forall_fin_succ', ← Fin.castSucc_succ]; clear * -; grind (splits := 20) [map_natCast]

end GRHPack


