-- Prove2me | Definitions.hex_b6.hex_75.Def_GRHPackT243
-- name    : GRHPackT243
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T21:00:08.659773+00:00
-- url     : https://prove2.me/theorems/b675cd60-e4af-5bc7-a22d-87229bfe532c
-- title:
--   Definitions bundle GRHPackT243 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 7 declarations of that development: 7 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.CuspForms.AlgebraicForms`, `Lib.Cohomology.ProperBaseChange.ValuativeDensity`, `Lib.DiscreteSeries.Theta.LocalThetaCorrespondence`, `Lib.GaloisRep.BaseChange.WeilDataExtension`, `Lib.GaloisRep.LocalGlobal.LocalTranslates`, `Lib.PadicHodge.Crystalline.RegularityFrobenius`.
--
--   **Imports.** It imports the bundles `GRHPackT216`, `GRHPackT218`, `GRHPackT219` and `GRHPackT221` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT254`, `GRHPackT255`, `GRHPackT256` and `GRHPackT258`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT243 (7aaf6cd7-778f-5893-bb3e-68b472879854).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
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
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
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
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Regular.Pi
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
import Mathlib.Analysis.Complex.HalfPlane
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.WithTerminal.Lemmas
import Mathlib.CategoryTheory.Yoneda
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.BigOperators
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
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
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
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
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
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Function.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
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
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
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
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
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
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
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
import Mathlib.RingTheory.AdicCompletion.Noetherian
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
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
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
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.ZMod.UnitsCyclic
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
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.Compact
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
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Basic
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
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_ef.hex_7b.Def_GRHPackT216
import Definitions.hex_eb.hex_43.Def_GRHPackT218
import Definitions.hex_67.hex_e3.Def_GRHPackT219
import Definitions.hex_44.hex_50.Def_GRHPackT221

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.DiscreteSeries.Theta.LocalThetaCorrespondence
attribute [-instance] _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.discreteTopology_Gamma _root_.GRHPack.Space.fact_embFin_injective _root_.GRHPack.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceLocField _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instBorelSpace𝔸f _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instContinuousSMulGpPadicComplex _root_.GRHPack.instCountableFinPlace _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMeasurableSpaceLocField _root_.GRHPack.instMeasurableSpace𝔸f _root_.GRHPack.instMeasureSpaceLocField _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instMeasureSpace𝔸f _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instStarRing𝔸f _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isHermInvolution_J₁ _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.Filling.frameGram_inv _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.G.mat_fst _root_.GRHPack.G.mat_mul _root_.GRHPack.G.mat_neg _root_.GRHPack.G.mat_one _root_.GRHPack.G.mat_reindex _root_.GRHPack.G.mat_snd _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.codRestrict_apply _root_.GRHPack.Gf.coe_inv _root_.GRHPack.Gf.coe_mul _root_.GRHPack.Gf.coe_mul' _root_.GRHPack.Gf.coe_one _root_.GRHPack.Gf.subtype_apply _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.Kf.map_apply _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.block_val _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detOn_apply _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.holMinorsPi_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.signMatrix_neg _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdSpace_embFin _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Theta correspondence of discrete series for real unitary dual pairs, and joint
harmonics. Only matched parameters with large gaps are treated, on Fock space. The joint harmonic
exists and is unique up to scalar, its projection is fixed by the partner's projector, and the
projection of every polynomial vector is a compactly supported smoothing of it under the second
group. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, Howe correspondence for real unitary groups, J. Funct. Anal. 159 (1998).

This file: Local theta correspondence: positivity, fixed by partner projector, generation by the
joint harmonic. -/

namespace OscillatorPair

variable {R C I} [Fintype R] [Fintype C] [Fintype I] {η} {ε ε' l l' Φ} {T :
  @FockDualPair R C ε ε' I} {π π'}
  (hp : OscillatorPair (η := η) T π π') [Nonempty R] (hΦ : IsJointHarmonic T l l' Φ)
open _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHPack.GlModule _root_.Matrix.Norms.L2Operator
include hp

include hΦ

variable [Nonempty C]

attribute [local simp] _root_.GRHPack.OscillatorPair.integratedRep_fix
/-- For an oscillator pair π, π' on Fock space, a joint harmonic Φ of parameters λ, λ' and any
polynomial P, there is a compactly supported smooth α on the second group with π(e_λ)P =
π'(α)π(e_λ)Φ. -/
lemma exists_bump_integratedRep_eq P : ∃ α : Bumps ε', integratedRep π l.dsKernel (polyVector η P) =
  integratedRep π' (α.1.1 ·⁻¹) (integratedRep π l.dsKernel Φ) := by
  obtain ⟨d, v, ⟨⟩, ⟨⟩⟩ := hp.isDerivedAction_integratedRep hΦ, hp.column_rep.unitary_rep,
    exists_integration_by_parts hΦ.hasLargeGap hp.unitary_rep hp.derives,
    isKHighest_dsGenerator hΦ.gap.neg, hΦ.gap
  set ι := (integratedRep π _).1 ∘ₗ polyVector η
  let G := .proj 1 ∘ₗ smear _ (v.1 (ι Φ))
  have a α : _ = G α :=
    (map_integratedRep v (integrable_bump_inv_smul _ α) 1 (ι Φ)).trans (by aesop)
  refine ((hΦ.howe_argument (G.range.comap ι) (fun Y y ⟨β, e⟩ ↦
    ⟨bumpDeriv Y β, eq_unitaryLiePart_add_I_smul ε' Y ▸ by simp [G, map_add, fun Y ↦
    (d Y y).unique (by simpa [map_integratedRep v (integrable_bump_inv_smul ..) (π' _), ← e,
    ← a] using (hasDerivAt_smear _ β (v.1 _) (hasDerivAt_expU Y 1 0)))]⟩) ((hΦ.swap.hasLargeGap
    le_rfl).exists_bump_conv_dsKernel.imp (a · ▸ hp.integratedRep_fix hΦ
    (integrable_bump_inv_smul ..) ·)) (fun Q Y h k ↦ eq_unitaryLiePart_add_I_smul ε Y ▸
    by simp [ι, integratedRep_eq_zero_of_notMem_rootCone hΦ.hasLargeGap hp.unitary_rep hp.derives h
    k, ← ((hp.derives ..).map_clm _).deriv]) ?_
    ?_).ge (x := P) ⟨⟩).imp (a · ▸ symm) <;> simp +contextual [ι, *]
end OscillatorPair

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.CuspForms.AlgebraicForms
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNontrivialInfinitePlaceOfStablyUnram _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isAdelic_Ô _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsScalarFrame _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.levelGU_inf_one _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.volume_codifferent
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

lemma isStd_signedSpace [StablyUnram E] (hs : s = 1) : (signedSpace E s).IsStd := ⟨hs, by aesop⟩

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.ProperBaseChange.ValuativeDensity
attribute [-instance] _root_.GRHPack.EtaleChart.mono_pointMap _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of commutative and general algebra (textbook or folklore).

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated here. Such
a ring is recovered from the Witt vectors of its tilt, tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Proper functors and the Riemann-Zariski type space of places covering them. Homotopy
quotient by one endomorphism: Wang sequence and criterion via gamma minus one. Maps from perfect b
to the tilt equal maps from O_C tensor W(b). Perfect algebras, perfection, and the two-chart exact
sequence forcing f|g or g|f. A_inf-structures on tilted algebras; tensor with W(b) has no p-torsion.
Coefficients tensored with the maximal ideal of the tilt; the ideal is idempotent. Affine maps
surjective on valuation-ring points are covers: descent along v-covers. -/

noncomputable section

namespace ResiduePlace
attribute [-simp] RingHomCompTriple.comp_apply

open _root_.Pi _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.IsLocalRing _root_.RingHom _root_.GRHPack.Ideal _root_.Ideal _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField _root_.Set _root_.algebraMap
variable {Z} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D} {F} [Field.{0} F]

variable {α} (s) (f : prodValRing α ⟶ C) (t : P) (j : ResiduePlace α)

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

variable {z} {R} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal] (x : placeSpace z C)

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

lemma projRing_mem_killingPlaces j φ : ⟨⟦projRing j ≫ φ⟧⟩ ∈ killingPlaces z j.prime.1 C := fun _ _ ↦
  mem_fractionGraph.2 (by simp_all [numerator, ← algebraMap_residueField_eq_zero,
  ← ZeroMemClass.zero_def])

end ResiduePlace

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.GaloisRep.BaseChange.WeilDataExtension
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.hasFiniteType_of_isLevel _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsMulRightInvariantGfVolume _root_.GRHPack.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.isAdelic_Ô _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProbabilityMeasure_haarU _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.measureSpaceU _root_.GRHPack.not_isUnit_p _root_.GRHPack.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.G.mat_ofMat _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsScalarFrame _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.boxProd_vacElem _root_.GRHPack.Space.conj_petersson _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.norm_det _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.boxIndicator_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.dsCoeff_neg _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.expU_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isAccretive_blockDiagPart_inv_mul _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.levelGU_inf_one _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.sphereDensity _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: An adelic polynomial root of the norm can be corrected to a rational one. Splitting data
for the Weil representation pass to suitably unramified CM extensions. -/
seal Finset.univ Finset.sum Finset.prod

attribute [-simp] Subtype.forall multiplicity_eq_one_of_not_finiteMultiplicity

open _root_.NumberField _root_.GRHPack.Matrix _root_.Matrix _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.AdjoinRoot _root_.MulAction _root_.Function
  _root_.Matrix.Norms.L2Operator _root_.Algebra _root_.AlgEquiv _root_.MulDistribMulAction _root_.GRHPack.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexConjugate _root_.Ring

/-- For a step E'/E, σ ≠ 1, σ^p = 1, z a root for P = σP = charpoly γ': some rational w and
adelic c make x = w·z·σc invertible at each adelic unitary γ killed by rad P, and a·x(γ)* =
x(γ) implies a·c(γ)* = c(γ). -/
lemma exists_global_root {E E' n} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n]
    {p μ} {σ : Gal(E'/E)} [Fact p.Prime] (ho : σ ^ p = 1) (hσ : σ ≠ 1) [hμ : IsStep (E := E) E' μ]
    {z} {γ' : U (n := n) 1} : let k := algebraMap E' _; let P := γ'.1.1.charpoly; σ • P = P →
    IsNormRoot n (adeleMap σ) p 1 (normKer _ μ) (P.map k) z → ∀ {γ : Gf _ n}, γ.1.1.charpoly =
      P.map k → let T c := z * mapRingHom (adeleMap σ.toRingHom) c; ∃ w c, ∀ x, .map k w * T c = x →
        ∀ γ : Gf _ n, aeval γ.1.1 ((radical P).map k) = 0 → IsUnit (aeval γ.1.1 x) ∧
        IsRootQuotient γ x ≤ IsRootQuotient γ c := by
  intro k P hγ hz γ e T
  obtain ⟨⟨_, v, hv⟩, hI⟩ := @id (IsCoprime P X) (isUnit_aeval_iff_isCoprime.1 (by simp)), fun {q} ↦
    mem_primeFactors.trans (P.mem_normalizedFactors_iff (p := q) (charpoly_monic _).ne_zero)
  have cj {γ : Gf E' n} (h : aeval γ.1.1 (P.map k) = 0) := by
    simpa [← aeval_comp, star, by simpa using left_inv_eq_left_inv γ.2 (by
      simpa [h] using congr(aeval γ.1.1 (map k $hv)))] using star_aeval (R := 𝔸f E') γ.1.1
  let τ := (toPerm σ).subtypePermOfFintype fun q h ↦ hI.2 ((hI.1 h).imp
    (.map (toMulEquiv _ σ)) (.imp (by simp [smul_eq_map]) (hγ ▸ map_dvd (toMulEquiv _ σ) ·)))
  have C S [CommRing S] f := pairwise_primeFactors_isRelPrime (a := P).imp fun _ _ ↦
    (·.isCoprime.map (mapRingHom (S := S) f))
  have crt {S} [CommRing S] f := exists_forall_sub_mem_ideal
    (((C S f).subtype _).mono fun _ _ ↦ (isCoprime_span_singleton_iff ..).2)
  have := e.symm.dvd.trans (charpoly_dvd_charpoly_aeval_comp (T^[p] 1 - X *
    ((T^[p] 1).map conj).comp (v.map k)))
  choose hq hm hP using fun q ↦ (hI.1 (Subtype.prop q)).imp_left Fact.mk
  let θ (q : primeFactors P) := aeval (R := 𝔸f E') (root q.1 : 𝔸f (AdjoinRoot q.1))
  choose _ h₁ sur ker F hβ using fun q ↦ adjoinRoot_cm_presentation (hm q) 1 (fun φ x h ↦ mod_cast
    (spectrum_subset_unitary_of_mem_unitary (U_one_mem_unitaryGroup ((U.map φ) γ'))
      (mem_spectrum_of_isRoot_charpoly ((isRoot_of_mem_roots h).dvd
        ((charpoly_map ..).substr (map_dvd φ (hP q)))))).2) (refl (θ q)) (.refl k)
  choose d hd e₀ using fun q ↦ (hz.2 _ e).1 _ (leftMulMatrix (Module.finBasis ..) (θ q X))
    (by simp [aeval_algHom_apply, *, mk_eq_zero.2])
  simp [← cj (e ▸ aeval_self_charpoly _), aeval_algHom_apply, ← norm_eq_matrix_det, by simpa [←
    (by rw [iterate_mul_apply, map_one, mul_one]; with_unfolding_all rfl : T^[p] 1 =
    twistedNorm (.map (adeleMap σ)) p z)] using (hz.2 γ e).2, mem_span_singleton] at this crt e₀ h₁
  have hu q := lmul_isUnit_iff.1 ((LinearMap.isUnit_iff_isUnit_det _).2 ⟨_, e₀ q⟩)
  have hw q := left_inv_eq_right_inv (by simpa [hP, mk_eq_zero.2] using congr(mk q $hv)) (h₁ q)
  let g {q q'} (h : τ q = q') := mapAlgEquiv σ q q' (.of_eq (smul_eq_map E' σ ▸ congr($h)))
  have hT {q q'} h f : θ q' (T f) = θ q' z * adeleMap (@g q q' h) (θ q f) := by
    simp [θ, g, T, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
  choose y c₁ h₂ h₄ using fun q ↦ show ∃ y c, IsUnit (θ q c) ∧ IsSelfAdjoint
      (star (θ q c) * ((principalIdele y).1 * θ q (T^[period τ q] c))) by
    have i := isReduced_of_injective (RingHom.pi (evalAt (E :=
      AdjoinRoot q.1))) DFunLike.coe_injective
    cases' by simpa [← ker, *, map_X k ▸ F q X] using (map_dvd k (hP q)).trans this with N
    obtain f | rfl := (eq_or_ne (τ q) q).imp_right
      (minimalPeriod_eq_prime (by simp [τ, ← toPermHom_apply, ← map_pow, *] : (τ ^ p) q = _))
    have ⟨hg, hx⟩ : Semiconj (of q.1) σ (g f) ∧ g f (root _) = root _ := by simp [g, Semiconj]
    have := orderOf_eq_prime (coe_toAlgHom_injective (by ext <;> simp [iterate_fixed, ← coe_pow σ,
      ← hg.iterate_right p _, *]) : g f ^ p = 1) fun h ↦ hσ (ext (coe_injective' <| h ▸ hg ·))
    simpa [hT f, period_eq_one_iff.2, *, (sur _).exists, mul_assoc] using
      hμ.exists_selfAdjoint_of_norm hx
      adjoinRoot_eq_top (hu q).unit (.trans congr(μ $(by ext; simp [*])) (hd q))
      (by simpa [*, Semiconj.iterate_right (gb := (_ * adeleMap _ ·)) (hT f) p _] using! N)
    peel exists_star_principalIdele_mul_eq _ N using ⟨1, by simpa⟩
  let r q := @invFun _ _ ⟨q⟩ (periodicOrbit τ) (periodicOrbit τ q)
  choose e j J hr using by simpa [periodicOrbit] using (by simp [r, τ.injective.mem_periodicPts,
    invFun_eq, periodicOrbit_apply_eq] : ∀ q, r (τ q) = r q ∧ q ∈ periodicOrbit τ (r q))
  obtain ⟨⟨c, Y⟩, w, W⟩ := crt k fun q ↦ T^[j q] (c₁ (r q)),
    crt (.id _) fun q ↦ surjInv mk_surjective (y q ^ 0 ^ j q).1
  use w, c, fun x X γ h ↦ (crt k fun q ↦ surjInv (sur q) (θ q x)⁻¹ʳ).elim fun d hd ↦ ?_
  simp [← ker, ← mk_eq_mk, surjInv_eq] at W Y hd
  choose H G using @id (∀ q, IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x))
      ((reindex_equiv τ).1.2 fun q ↦ by
    simp_rw [← X, map_mul, hT rfl, Y, ← hT, ← iterate_succ_apply', F, W]
    rw [iterate_injOn_Iio_minimalPeriod (J _) ((j q).succ.mod_lt (J _).pos)
      (by simp [↓iterate_succ', ↓← hr, e]), e, congrArg τ (hr q), ← iterate_succ_apply' τ]
    use .mul (.map _ ⟨_ ^ _, rfl⟩) ((j q).succ.rec (h₂ _) fun _ _ ↦ by simp [*, -hr, iterate_succ',
      -iterate_succ, IsUnit.map]), (Nat.eq_or_lt_of_le (J q)).elim (by
      rw [·, iterate_minimalPeriod]; simpa using! (h₄ _))
      (by simp [Nat.mod_eq_of_lt ·, -iterate_succ]))
  have K (f g : (𝔸f E')[X]) := by
    simpa [Subtype.forall', ← ker] using (aeval_eq_zero_of_dvd_aeval_eq_zero · h) ∘ (map_prod
      (mapRingHom k) ..).dvd.trans ∘ Finset.prod_dvd_of_coprime (C _ k) (z := f - g)
  use .of_mul_eq_one _ (by simpa [*, inverse] using K (x * d) 1), fun a b ↦ by rw [IsRootQuotient,
    cj, K _ (_ * (c * d)), map_mul, ← mul_assoc, ← cj, b, ← map_mul, mul_left_comm, K] <;> simp [*,
    -hr, -Y, K _ 0, ← mul_assoc, mul_inverse_cancel_right, (star_star_mul ..).symm.trans (G _)]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.GaloisRep.LocalGlobal.LocalTranslates
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.Space.conj_petersson _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.below_comap _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.mem_OC _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms spherical off S; simultaneous diagonalisation of Hecke operators; levels off finite
sets. Local component of a form: smooth, admissible, translates keep the Hecke eigensystem. -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] {V : Space E n 1} {κ : Weight E}
  {w : FinPlace E} (hw : _ ≠ w)

/-- A form f has Hecke polynomial P at a split place w if and only if K_w fixes f and there are
scalars t_j with T_{w,j} f = t_j f for all j and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff {f w} hw {P} : HasHeckePolyAt f.1 w hw P ↔
  f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t, P
  = heckePoly w.q (Fintype.card n) t ∧ ∀ j, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  simp [HasHeckePolyAt, Subtype.ext_iff]
  congr!; exact .symm (map_heckeSplit _ _ (V.forms κ).subtype)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicHodge.Crystalline.RegularityFrobenius
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PadicTest.ker_theta _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Potentially crystalline representations, Hodge–Tate weights and the Weil–Deligne
Frobenius. The file uses abstract modules over any p-adic coefficient ring, takes Colmez's B_max as
period ring, and defines crystalline by the condition that the invariants span. Polynomials killing
one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

This file: Admissibility under subobjects, tensors, duals; the linear Weil–Deligne Frobenius and
killing polynomials. -/

open _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Filter _root_.Classical _root_.Submodule _root_.Finsupp _root_.Module _root_.GRHPack.LinearMap _root_.LinearMap _root_.Function _root_.Polynomial _root_.GRHPack.Lift _root_.Module.Free
  _root_.GRHPack.Bcris _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal Fint _root_.Multiset
attribute [-simp] Set.forall_neg_mem _root_.map_eq_zero map_smul_of_tower smul_assoc
attribute [local simp] isWeilPair_zero_iff tensorAction_smul
variable {p} [ThePrime p] {Γ R'} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p] {F} (hF
  : nearOne Γ ≤ F) {s t m k R T T' T''} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T'] {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ _} {ι κ :
  Type*} (h : IsPotCrys ρ) (hs : IsWeilPair (𝒥.toGp s) m) {b : Bcris} [Finite κ] {S : κ → _} [∀ i,
  AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S
  i)] {τ : ∀ _, Representation R Γ _} {P} (hA : ∀ i, IsAdmissible (τ i) F) (f : ∀ i, T' →ₗ[ℤ_[p]] S
  i) (hf : ∀ i, ∀ᶠ g in F, ∀ x, f i (ρ' g x) = τ i g (f i x)) (hi : ∀ x, (∀ i, f i x = 0) → x = 0)

section

include hF

/-- Elimination. Let j have open image, F be coarser than 'near 1', and W ⊂ B^(ι) a saturated
submodule, each v in W having j(g)v in W for F-almost all g. Then the vectors of W fixed by
F-almost all g span W. -/
lemma le_of_fixed_mem_of_saturated {W W' : Submodule Bcris (ι →₀ Bcris)} (hs : ∀ b ≠ (0 : Bcris),
  ∀ w, b • w ∈ W → w ∈ W) (hW : ∀ v ∈ W, ∀ᶠ g in F, toGp g • v ∈ W) (H : ∀ w ∈ W, (∀ᶠ g in F,
  toGp g • w = w) → w ∈ W') : W ≤ W' := le_of_echelon 1 fun v hv n h ↦ (ne_iff.1 n).rec fun k n ↦
  (fontaine_regularity hF v n ((hW v hv).mono fun _ ↦ (h _ · (by aesop) k))).imp
  (by simp; grind [Finsupp.smul_apply, smul_eq_mul, left_eq_mul₀, mul_eq_zero])

include hA

lemma IsAdmissible.of_retraction (Φ : ∀ i, _ →ₗ[Bcris] Bcris ⊗ S i) (H : ∀ i, ∀ᶠ g in F, ∀ x,
  Φ i (tensorAction Bcris (toGp g) (ρ' g) x) = tensorAction _ (toGp g) (τ i g) (Φ i x)) (Ψ :
  _ →ₗ[Bcris] _) (e : LeftInverse Ψ (pi Φ)) : IsAdmissible ρ' F := by
  choose s v hv using (hA · |>.exists_basis hF)
  let Θ := (Pi.basis v).1.1 ∘ₗ pi Φ; have I : Injective Θ := by simp [Θ, e.injective]
  have E x : ∀ᶠ g in F, Θ (tensorAction _ (toGp g) (ρ' g) x) = toGp g • Θ x := .mono (.all fun i ↦
    (H i).and (eventually_tensorAction_eq (hv i) ((v i).1 (Φ i x)))) (by aesop)
  exact top_unique ((gciMapComap I).l_le_l_iff.1 (le_of_fixed_mem_of_saturated hF
    (by simp_all [Θ, range_comp, range_eq_ker_of_leftInverse e]) (by simp; peel E; bound)
    fun _ ⟨y, h⟩ k ↦ ⟨y, subset_span ((E y).mp (k.mono (by lia))), h.2⟩))

end

end GRHPack


