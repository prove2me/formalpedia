-- Prove2me | Definitions.hex_c7.hex_01.Def_GRHLeanT322
-- name    : GRHLeanT322
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T00:00:13.806027+00:00
-- url     : https://prove2.me/theorems/c7011a4e-7d8c-5677-b409-b9fa71cd4943
-- title:
--   Definitions bundle GRHLeanT322 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 32 declarations of that development: 6 definitions, 1 instance and 25 theorems. The definitions and types are `GRHLean.AuxPair.genIdele`, `GRHLean.AuxPair.genIntAdele`, `GRHLean.AuxPair.levelGroup`, `GRHLean.Data.e₀`, `GRHLean.Space.homBicharacter`, `GRHLean.Space.ratParabolic`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Kunneth.LerayHirschBasis`, `Lib.Cohomology.ProjectiveLine.NormalizationPullback`, `Lib.Cohomology.ProperBaseChange.PointwiseTests`, `Lib.Weil.DualPair.ModularDataDecay`, `Lib.Weil.DualPair.ThetaIntegralLaws`, `Lib.Weil.DualPair.TwoEdgesOnePair`, `Lib.Weil.Lift.Arrow`, `Lib.Weil.Lift.Edge`, `Lib.Weil.Periods.BesselIntegral`, `Lib.Weil.Periods.UnfoldingStep`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Data.Weights`, `New.Rows.StackedDeterminants`, `New.Seesaw.EdgePair`, `New.Seesaw.IndexTypes`.
--
--   **Imports.** It imports the bundles `GRHLeanT306`, `GRHLeanT307`, `GRHLeanT308`, `GRHLeanT309` and `GRHLeanT310` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT331`, `GRHLeanT332`, `GRHLeanT333`, `GRHLeanT335`, `GRHLeanT337` and `GRHLeanT338`; the statement `GRHLean.Data.range_tupleIdem_le`; the proof of `GRHLean.exists_isEquivariantLift`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.Units.Fintype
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
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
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
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Quantale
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
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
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
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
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
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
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
import Mathlib.Analysis.Complex.TaylorSeries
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
import Mathlib.Analysis.InnerProductSpace.PiL2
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
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.CategoryTheory.Category.Preorder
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
import Mathlib.CategoryTheory.Functor.Functorial
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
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
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FP.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Intervals
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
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
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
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
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Basic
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
import Mathlib.MeasureTheory.Integral.CompactlySupported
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
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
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
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Order.SetNotation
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
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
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
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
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
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Unramified.LocalStructure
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
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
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
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_2d.hex_b4.Def_GRHLeanT306
import Definitions.hex_e9.hex_47.Def_GRHLeanT307
import Definitions.hex_e9.hex_91.Def_GRHLeanT308
import Definitions.hex_0e.hex_da.Def_GRHLeanT309
import Definitions.hex_60.hex_63.Def_GRHLeanT310

section
-- module Solutions.GRHLean.Lib.Cohomology.ProperBaseChange.PointwiseTests
attribute [-instance] _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.TestOver.hasCoveringPoints _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.HodgeH.map_zero _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.affineSpace.snoc _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.detCochain _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pi_comp_detCocycle _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.tensorPush_comp _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper base change with supports: classes detected on geometric points, field-extension
invariance. -/

open _root_.AddEquiv _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.Function _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.projLine _root_.CategoryTheory.MonoidalCategory

variable {A} [CommRing A] {D} [Category D] (g : D ⥤ TestOver A) {X} (I :
  IdealFamily (elementsProj (X ⊗ reprBy (of A)))) {ℓ : ℕ}

/-- Proper base change: ℓ invertible in A, X proper over ℤ. On pairs (test over A, point of X),
if β from locally constant ℤ/ℓ-valued functions to F is bijective where I vanishes, and this
locus is dense for F, then F satisfies `IsDetectedAtPoints`. -/
lemma IdealFamily.isDetectedAtPoints_of_proper (I : IdealFamily _) [InvertsPrime A ℓ] {p} (hX :
  @IsProperOver X ⟨ℤ⟩ p) {F} (β : locConstAlong (testOfPoint A X) ⟶ F) (hβ : ∀ a,
  I.pullToTests.I a = ⊥ → Bijective (β a)) (hΓ : IsCohomDense F I.pullToTests.botLocus) :
  IsDetectedAtPoints (testOfPoint A X) F := let W : Subfunctor (baseChangeOf _ (zIsInitial.to _)) :=
    ⟨_, fun f x ↦ @I.botLocus.map ⟨_, x.1⟩ _ ⟨f, rfl⟩ ⟨⟩⟩
  have ⟨h, T, a, ha⟩ := hX.baseChange _
  let s := W.ι ≫ fibreProd.snd ..
  have k {C} f := @I.2 ⟨_, a.1⟩ ⟨C, ((baseChangeOf ..).map f a).1⟩ ⟨f, rfl⟩
  have hs : IsProperOver s := ⟨(by convert h · ·.1 ·.1; exact Subtype.ext_iff), _, ⟨_, (k (ofHom
    _)).symm.trans (map_quotient_self _)⟩, fun O z i ↦ (ha O z.1 i).elim fun u e ↦ ⟨ofHom
    (Ideal.Quotient.lift _ _ fun _ b ↦ Subtype.ext (((k _).trans (e ▸ z.2)).le (le_comap_map b))),
    Subtype.ext ((Functor.map_comp_apply ..).symm.trans e)⟩⟩
  let κ : Comparison (locConstCoeff _) F := ⟨_ ⋙ TestOver.toTest A, β⟩
  let u c : (I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))).toFunctor ⟶ κ.φ
    ⋙ testIncl ⋙ baseChangeOf s (ofHom _) := ⟨fun _ ↦ ↾fun x ↦ ⟨(⟨⟨_, congr(⟨$(zIsInitial.hom_ext
    ..)⟩)⟩, x.2⟩, ⟨_⟩), congr(⟨ofHom $(x.1.1.1.1.comp_algebraMap.symm)⟩)⟩, fun _ _ f ↦
    .symm congr(↾fun _ ↦ ⟨(⟨$(baseChangeOf.ext f.2 f.1.1.1.2), _⟩, _), _⟩)⟩
  have t c := Comparison.HasUnivPoints.isBijective (u :=
    u c) fun T y ↦ let : Algebra A T.1 := y.1.1.1.1.2.1.1.toAlgebra
    ⟨⟨⟨_, T.2⟩, _⟩, ⟨⟨⟨CommAlgCat.ofHom ⟨_, (congr($(y.2).1.1 ·).symm)⟩⟩⟩, y.1.1.2⟩,
      𝟙 T, .symm
      (Functor.map_id_apply ..), fun _ _ f k ↦ ⟨⟨⟨CommAlg.homOfRingHom _ (congr($k.1.1.1.1.2.1.1
      ·).symm)⟩, congr($k.1.1.1.1.1).symm⟩, ⟨congr(⟨⟨⟨CommAlg.homOfRingHom $k.symm.1.2.1.1 _⟩⟩, _⟩),
      rfl⟩, fun _ e ↦ e.2 ▸ rfl⟩, .comp (hβ _ y.1.1.2) bijective_id⟩
  let e {c n} := (ofBijective _ ((hΓ.preimage _).isCohomEquiv n)).trans (ofBijective _ (t c n)).symm
  have w {c k} φ n x : HV.map _ (baseChangeTransition s ((ringOf (𝟭 _)).map φ) (hom_ext
    φ.1.1.comp_algebraMap)) n _ = e _ := (t k n).1 (.trans (κ.map_pull_eq_pull_map (a :=
    freeAbMap (u c)) (a' := freeAb.map (Subfunctor.fromPreimage _
    (Functor.whiskerLeft _ (reprMap φ)))) ..).symm (by simp [e, H.map_map, -Functor.map_comp]; rfl))
  ⟨fun c n x ↦ by simpa only [← e.map_eq_zero_iff, ← w] using!
    hs.isOpen_zero_set_and_eq_zero InvertsPrime.isUnit_prime ⟨of _, c.2⟩, fun V k φ a b n ↦
    (Comparison.bijective_iff_of_comm_sq (w φ n) e.bijective e.bijective).2
    (hs.isCohomEquiv_field_extension InvertsPrime.isUnit_prime _ a b V.2.1 k.2.1 n)⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.Kunneth.LerayHirschBasis
attribute [-instance] _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.HodgeH.map_zero _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.affineSpace.snoc _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.detCochain _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pi_comp_detCocycle _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: The Künneth formula over a field for mod-ℓ étale cohomology, in Leray–Hirsch form.
Here it is stated only over the special fibre of an absolutely integrally closed local domain. A
basis of the cohomology over the residue field, containing a given non-zero class, stays a basis
over every test ring of the special fibre. Source: SGA 4; Milne, Étale Cohomology, Ch. VI.

This file: Künneth in Leray–Hirsch form over the special fibre, passed from geometric points to
tests. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.Classical _root_.CommAlgCat _root_.Finsupp _root_.IsLocalRing _root_.GRHLean.TotalH _root_.CategoryTheory.ObjectProperty

variable {ℓ A} [CommRing A] [InvertsPrime A ℓ] {D} [Category D] {g : D ⥤ TestOver A}

lemma isDetectedAtPoints_projLine : IsDetectedAtPoints (testOfPoint A _)
  (locConstAlong (testOfPoint A projLine)) := have h := isProperOver_projLinePow Unit
  IdealFamily.isDetectedAtPoints_of_proper ⟨⊥, by simp⟩
    (h.of_isPullback h (.of_vert_isIso (snd := (NatIso.ofComponents fun _ ↦ (Equiv.piUnique
    _).toIso).2) (f := 𝟙 _) ⟨rfl⟩) h (𝟙 _) rfl) (𝟙 _) (fun _ _ ↦ Function.bijective_id) .of_top_le

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.ProjectiveLine.NormalizationPullback
attribute [-instance] _root_.GRHLean.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHLean.Lift.Chart.instNeZeroNatE _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instAlgebraWittFqWittCFlat _root_.GRHLean.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHLean.Lift.instLinearOrderIdealOb _root_.GRHLean.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.adeleAlgebra _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.flat_padicInt_of_algebra_padic _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeSortGroupOverGpType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHLean.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDirectedOrderCoeffRing _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CoeffRing.normLength_natCast_mul _root_.GRHLean.CoeffRing.norm_le_one _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.HodgeH.map_zero _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHLean.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHLean.Lift.Chart.seriesEquiv_symm_z _root_.GRHLean.Lift.KummerChart.frobE_ne_zero _root_.GRHLean.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHLean.Lift.card_flatFq _root_.GRHLean.Lift.tau_ne_zero _root_.GRHLean.Lift.thetaPhiInv_smul _root_.GRHLean.Lift.thetaPhiInv_succ _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.affineSpace.snoc _root_.GRHLean.algebraMap_mem_hodgeFil_zero _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.card_algHom_eq_finrank _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coefEnd_tmul _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.detCochain _root_.GRHLean.ellVal_ell _root_.GRHLean.ellVal_pow _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pi_comp_detCocycle _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
(tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.

Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
coefficient theories in which the projective line is computed, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison; the route is in the spirit of Dold–Puppe dualisability.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
coincidences among finitely many maps to a proper functor form a cover. Comparison property for
opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
projection to projective space is injective (transfer). -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

section

open _root_.AddMonoidAlgebra _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.GRHLean.projLine _root_.GRHLean.TotalH _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.CategoryTheory.Limits _root_.CategoryTheory.ShortComplex

set_option backward.isDefEq.respectTransparency false

attribute [-simp] Bool.cond_eq_ite

attribute [local simp] Bool.cond_true Bool.cond_false

end

section

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.Finsupp _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.TotalH _root_.CategoryTheory.MonoidalCategory

open _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHLean.Finset _root_.Finset _root_.IsLocalRing _root_.GRHLean.projLine _root_.GRHLean.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHLean.relFreeAb

open _root_.Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ} [Category Γ] {ℓ d} {A B R T : Type} [CommRing A] {g : Γ ⥤ TestOver A} [CommRing B]
  [CommRing R] {E Y : TestOver A ⥤ Type 1} {U V : Subfunctor Y} [CommRing T] [Algebra A T]
  (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

namespace ComparedTheory

variable (L : D.IsGood (relFreeAb IdealFamily.ofMaximalIdeal.topLocus)) [Algebra A R] (P :
  StandardEtalePair R)

open _root_.AdjoinRoot _root_.Ideal.Quotient _root_.GRHLean.testSpec _root_.Finsupp

include L

/-- Let O be the locus where 𝔪_A generates the unit ideal, and a ∈ T ≅ A[X_1,…,X_d]. If
`ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for ℤ[(P¹)^d]/ℤ[U], U the union of (P¹)^d × O
and the locus in Spec T ⊂ (P¹)^d where a is a unit. -/
lemma isGood_principal_open a :
  D.IsGood (relFreeAb (.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre _)) := by
  let I J : IdealFamily (elementsProj (projLinePow _ ⊗ reprBy (.of A))) :=
    ⟨fun x ↦ multihomIdeal (e.symm a) J x.2.2.1.1 (unimodularRow ∘ x.2.1),
    (·.2 ▸ map_multihomIdeal _ _ fun _ ↦ unimodularRow_map ..)⟩
  let Q := @IdealFamily.ofMaximalIdeal A _ _
  have γ := Theory.locallyConstant.onElements.isCohomDense_botLocus (I (maximalIdeal A)).pullToTests
  have δ := γ.mono (V := Q.botLocus.whisker (testOfPoint ..)) fun _ _ ↦ eq_bot_mono le_sup_right
  obtain ⟨ι, -, h⟩ :=
    exists_lerayHirsch_basis (Theory.onZeros ..) ((I _).isDetectedAtPoints_of_proper
    (isProperOver_projLinePow _) _ (IdealFamily.bijective_toZerosCoeff _ _) γ) δ ⟨0, 0⟩
  choose θ l using fun i : ι ↦ (δ.isCohomEquiv_of_bijective_on (α :=
    (restrictAlong _).map (Q.toZerosCoeff _)) (fun _ ↦ Q.bijective_toZerosCoeff _ _) _).2 i.1.2
  have t {E Y} (u : NatTrans E Y) (h : ∀ c k, _) := have b c k := (FreeAbelianGroup.equivOfEquiv
    (.ofBijective (u.1 c) (h c k))).bijective; (Comparison.bijective_iff_of_comm_sq
      (lerayHirsch_mapRange_comp θ (map_homClass (f := freeAb.map u))) (mapRange_bijective _ _
      ((Theory.locallyConstant.isCohomDense_botLocus Q).isCohomEquiv_of_bijective_on
      b).bijective_totalH) (δ.isCohomEquiv_of_bijective_on (b ·.1)).bijective_totalH).2
  choose _ q _ _ u k using (TestOver.exists_quotient · (Q.I _))
  have R {Y} := bijective_lerayHirsch_iff.2 ∘ @IsAffinelyCovered.devissage_bijective _ _ _ _ _ _ _
    TestOver.hasCoveringPoints Y _ _ _ lerayHirsch.devissage fun c ↦ bijective_lerayHirsch_iff.1 (t
    (reprMap _) (fun _ h ↦ ULift.map_bijective.2 (.of_existsUnique _ (u c _ · ((Q.2 _).trans h))))
    (.imp (·.of_comp_right (mapRange_surjective _ _ ((sectionEquiv ..).surjective.forall.2
    (Quot.ind (⟨sectionEquiv _ _ ·, by erw [of_comp_homClass, push_homReprEquiv_symm]; rfl⟩)))))
    .of_comp ((funext (lerayHirsch_naturality _ (comp.flip (.homClass _)) (r' := .id _)
    fun _ _ ↦ by erw [map_comp_assoc, map_homClass, homClass_comp_of, l]; rfl)).symm.subst
    (h _ ((Q.2 _).symm.trans (k c))))))
  have h : _ ⊔ offClosedFibre _ ≤ (I _).pullToTests.topPoints := fun c q ↦ Or.rec (eq_top_mono
    (sup_le_sup_left (by simp) _) ∘ (multihomIdeal_eq_top_iff e).2) (eq_top_mono le_sup_right)
  refine (D.isGood_iff_of_isCohomEquiv (relFreeAb.map (𝟙 _) h) fun g z ↦
    isCohomEquiv_of_le (U := .whisker ..) (U' := .whisker ..) (by tauto) (z fun c q m M ↦ ?_)).2
    (D.isGood_topPoints_of_surjective _ ((isClosedClass_lerayHirsch.2 _ (shortExact _).2 (t (homOfLe
    (le_sup_left.trans h)) (fun c k ↦ ⟨injective_of_mono _, (⟨⟨_, (multihomIdeal_eq_top_iff e).1 <|
    eq_top_mono (sup_le_sup_left (k.le.trans bot_le) _) ·.2⟩, rfl⟩)⟩)
    ((isClosedClass_lerayHirsch.iff_of_isIso (freeAb.map ((testUnitLocus.nonempty_iso_away a).some.1
    ≫ toRange _))).1 (R (isAffinelyCovered_reprBy _))))).1 (R isAffinelyCovered_projLinePow :)).2
    ((D.isGood_iff_of_isCohomEquiv _ (Q.isCohomEquiv_constToZeros · .locallyConstant rfl)).1
    ((D.isClosedClass_isGood.2 _ (shortExact_nsmul_abCoker (N := relFreeAb _)).2 L).1 L)))
  exact by_cases (fun k ↦ ((I ⊥).pullToTests.exists_notMem_eq_top (c := ⟨_, q.1⟩) fun h ↦
    M.ne_top (eq_top_mono (sup_le (le_sup_left.trans h) k) q.2)).imp fun _ ↦
    .imp_right fun H c f u ↦ .inl <| (multihomIdeal_eq_top_iff e).1 <| H ⟨g c, _⟩
    ⟨g.map f, rfl⟩ u) (by peel (Q.whisker g).exists_notMem_eq_top ·; tauto)

end ComparedTheory

end

open _root_.MvPolynomial _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Function _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.DualPair.ModularDataDecay
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.det_neg _root_.GRHLean.G.onHom_atPlace _root_.GRHLean.G.onHom_atPlace_mem _root_.GRHLean.G.onHom_mem_supportedOn _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.coe_conjForm _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.onHom_snd_inv_mulVec _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Operator norm of block diagonal matrices; block embeddings are proper maps. Rapid decay
of theta kernels for data mod m supported on full-rank matrices. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.Function _root_.IsLocalRing _root_.GRHLean.Space
variable {n m : Type _} [Fintype n] [Fintype m] {ε : n → _} {ε' : m → _}

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [Fintype n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

lemma Space.height_sum_le g h : (S.sum T).height (.sum (g, h)) ≤ S.height g * T.height h := by
  simp [height, field, firstMinimum_pos, inf_le_firstMinimum_sum.trans']

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.DualPair.ThetaIntegralLaws
attribute [-instance] _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IntegralPlace.IsStdLevel.gauge _root_.GRHLean.IntegralPlace.volume_setOf_mul_mem _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.coe_conjForm _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Name for the real slice of a datum in the mixed model. Real part of the slice at an
isotropic line in the constant term. Basic laws of theta integrals: equivariance, linearity,
automorphy, boundedness for full-rank data. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Space _root_.CompactlyCoherentSpace
variable {E : Type} {n} {n'} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s)
  (T : Space E n' s') {v} [SemilocalField F] {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ}
  {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)} (r : ReadsAt A π) (𝔠 : SplitTameChar E μ)

variable {S} {T} {α : AutChar E} {β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

lemma thetaIntegral_pairWeil p g : thetaIntegral S T α β (pairWeil S T α β p f) g =
  thetaIntegral S T α β f (g * p.1) :=
  by simpa [lift] using! ((pairThetaKer ..).swap.lift_equivariant (isAutomorphic_const _ 1) ..).symm

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Periods.BesselIntegral
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.det_neg _root_.GRHLean.G.onHom_atPlace _root_.GRHLean.G.onHom_atPlace_mem _root_.GRHLean.G.onHom_mem_supportedOn _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.apply_vecAtPoint _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.onHom_snd_inv_mulVec _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Heisenberg cocycle and translations on Hom in rational coordinates; kernels and
theta-lift predicate. Eichler maps; integral over the Bessel quotient reduced to the definite
unitary quotient. -/

open MatMul _root_.GRHLean.Space _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHLean.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype
variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V : Space E ι ε}
  {V' : Space E ι' ε'} [A : WeilData E] (x y) (a : ∀ n [Fintype n], AutChar E)

variable (V V') in
/-- The Heisenberg bicharacter β of Hom(V, V') evaluated at two adelic matrices x, y given in
rational coordinates. -/
noncomputable abbrev Space.homBicharacter :=
  (adelicHeis E (homSigns ε ε')).β (V.homAtPoint V' x) (V.homAtPoint V' y)

lemma Space.homBicharacter_eq : V.homBicharacter V' x y = stdAddChar E
  (toAdele (A.j / 2) * (V.formAdjoint V' y * x).trace) := by simp [homBicharacter, adelicHeis,
  homAtPoint, kronecker_mulVec_eq_matToVec, formAdjoint, map_J_inv, map_J, V.x.1.trace_mul_cycle']

namespace Grading

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

attribute [local simp] HasDegreeGe mul_assoc eichlerMap

attribute [local grind] gradeOf_stringReversal gradeOf_inl Finset.sum_eq_zero

end Grading

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.DualPair.TwoEdgesOnePair
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.apply_vecAtPoint _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Heisenberg group law and its normalisation by the dual pair, in rational coordinates.
Parabolic elements act on the zero term along an isotropic subspace; determinant bookkeeping. Tensor
of two Weil representations as one pair via adjoint; theta kernels multiply. -/
seal Finset.univ Finset.sum Finset.prod

lemma x_inv_mulVec_matToVec {E ι ι'} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V :
  Space E ι ε} {V' : Space E ι' ε'} w : (V.hom V').x⁻¹.1.mulVec (matToVec w) = V.homAtPoint V' w :=
  kronecker_mulVec_eq_matToVec ..

section

open _root_.GRHLean.Matrix _root_.Matrix _root_.Kronecker _root_.GRHLean.Space _root_.GRHLean.Space.Splitting _root_.Subtype _root_.GRHLean.WeilData MatMul
variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀]
  {t t₀ m g g₀ u N s} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}
  (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)

attribute [local simp] ratCoordMatrix_eq map_inclMatrix kAdelic iAdelic HasDegreeGe
  toSquareBlockProp_def

lemma det_eq_one_of_hasDegreeGe_one (h : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
  g.det = 1 :=
  Subtype.ext (det_ratCoordMatrix g ▸ det_eq_one_of_unitriangular (lev := -wt) (by simpa using h))

end

open _root_.Fintype _root_.GRHLean.LinearMap _root_.LinearMap MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Space _root_.Submodule _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.GRHLean.Weil _root_.GRHLean.WeilData

attribute [local simp ←] smul_eq_diagonal_mul smul_eq_mul_diagonal mul_smul Std.map_ϱ map_inv

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype ι'] [Fintype
  ι''] {ε ε' ε''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V'))
  (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g) (t :
  (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

attribute [local simp] rho_boxProd flipSpace_x arrowTensor arrowProduct tripleWeil

lemma theta_tripleWeil_rat_mul f : let F x := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f); ∀ γ ∈
    V.Γ, ∀ δ ∈ V'.Γ, ∀ g g' k, F (γ * g, δ * g', k) = F (g, g', k) := fun γ h@⟨_, e⟩ δ k@⟨_, d⟩ g g'
  l ↦ by simpa [pairWeil, ← e, ← d, ← G.sum.map_mul] using (pairThetaKer _ _ 1 1).4 (γ' := .sum
  (γ.neg, 1)) k (by simpa [↓sum_mem_Γ, mem_Gamma_iff_ratCoordMatrix] using h) g' (.sum (g.neg, l)) f

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Lift.Edge
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.

This file: Theta lifts with joint harmonic data carry discrete series forms to the corresponding
type. -/

noncomputable section


open _root_.NumberField _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Matrix _root_.Matrix _root_.ComplexConjugate _root_.MvPolynomial _root_.Fintype _root_.Matrix.Norms.L2Operator
  _root_.Classical _root_.Complex _root_.CompactlySupported _root_.GRHLean.Set _root_.Set _root_.NumberField.Set _root_.GRHLean.Heisenberg.IsVacuum
variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [Fintype n'] [Fintype ι] {s : n → _} {t : n' → _} (γ γ' : InfinitePlace E → ℤ)
  (l : _ → n → ℤ) (l' : _ → n' → ℤ) {η : ι → _}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

variable {γ γ' l l' Ω} {π π' Φ : _ → _} [Nonempty n] [Nonempty n']
attribute [local simp] realConv rep_apply_apply realPairWeil pairHomInf realWeil_piTensor mul_assoc
  ContinuousMultilinearMap.map_smul_univ

/-- Let n, n' ≥ 1. If l, l' correspond for the weights γ, γ' and signs s, t, the Fock vector of
the product `jointHarmonic` of joint harmonics is an edge e_l → e_{l'} for the real Weil
representation of weights γ, γ'. -/
lemma ParamsCorrespond.isEdge_jointHarmonic (h : ParamsCorrespond γ γ' l l' s t) :
  IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t) :=
  isEdge_of_isJointHarmonic (epsilon_spec <| h · |>.exists_isJointHarmonic)
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Lift.Arrow
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Data.hasWeight_liftChar _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Data.omega_eq_one_of_not_isChosen _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.G.det_neg _root_.GRHLean.G.onHom_atPlace _root_.GRHLean.G.onHom_atPlace_mem _root_.GRHLean.G.onHom_mem_supportedOn _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsPullbackVia _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.onHom_snd_inv_mulVec _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.pderiv_subst _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Theta lift on forms: equivariance, adjoint, matched real data lift types to types. -/

noncomputable section


open _root_.ComplexConjugate _root_.GRHLean.Space _root_.InnerProductSpace _root_.Submodule _root_.GRHLean.LinearMap _root_.LinearMap
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {s t X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] [CompleteSpace X] {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T)
  (e e') {φ φ'}

variable {K e e'}

/-- Let Φ be an edge e → e' for the real Weil representation of weights γ, γ', a, b characters
of these weights, and f ∈ 𝒲_f. Then for ω_{a,b}, Φ ⊗ f is an arrow e → e' and, for the
swapped pair, ē' → ē.

Known result: Joint harmonics and global theta lifts between discrete series types. -/
lemma IsEdge.isArrow [WeilData E] {γ γ' Φ ψ ψ' f} (h : IsEdge (realPairWeil γ γ') e e' Φ) (a b :
  AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ'] (hf : f ∈ (S.hom T).finitePart) :
  IsArrow (pairThetaKer S T a b) e e' (integrated _ Φ f) ∧ IsArrow (pairThetaKer S T a b).swap
  (star e') (star e) (integrated _ Φ f) := (exists_level_pairWeil a b hf).elim fun K ⟨L,
  _⟩ ↦ by use fun y ↦ ⟨y.2.mem_rapidFunctions h.isCuspKernel_source,
  ((h.lift_isForm_and_eq_realConv _ ⟨0, rfl⟩).choose_spec _ ?_ y.2).1 L ?_⟩, fun y ↦
  ⟨y.2.mem_rapidFunctions h.2.1, ((h.2.3 _ ⟨0, rfl⟩).choose_spec _ ?_ y.2).1 K ?_⟩ <;>
  simp_all [lift_mul_right, ← Prod.mk_one_one, pairWeil_integrated]

namespace IsArrow

variable (h : IsArrow K e e' φ) {ε ε'} (h' : IsArrow K.swap ε' ε φ)
include h

attribute [local semireducible] formLift in
lemma eq_formLift_of_coe_eq {y} z (a : z.1 = lift K φ' y.1) : z = formLift K e e' φ' y :=
  have l := @leftInverse_apply_of_inj; l (ker_subtype _) z ▸
  congrArg _ (a.trans congr(K.liftBilin φ' $(l (by simp) ⟨_, (h y).1⟩)).symm)

/-- If φ is an arrow e → e' from S to T, then for every form y of type e on S, `formLift` of φ
and y equals, as a function, the theta lift `Space.lift` of y. -/
lemma coe_formLift y : formLift K e e' φ y = lift K φ y :=
  h.eq_formLift_of_coe_eq ⟨_, (h _).2⟩ rfl ▸ rfl

/-- If φ is an arrow e → e', then for k, k' in the finite groups of S, T and a form y of type e,
the right translate by k' of L_φ y equals L_{ω(k,k')φ} applied to the translate of y by k. -/
lemma formRep_formLift k k' y : T.formRep _ k' (formLift K e _ φ y) =
  formLift K e e' (K.ω ((1, k), 1, k') φ) (S.formRep e k y) :=
  h.eq_formLift_of_coe_eq _ (h.coe_formLift y ▸ funext (K.lift_equivariant y.2.1 _ _ _) :)

end IsArrow
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Periods.UnfoldingStep
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.apply_vecAtPoint _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: the transfer of Bessel and Fourier–Jacobi periods under a theta lift (one
unfolding step). This file treats unitary pairs and hook orbits with a definite complement, with the
Bessel and Fourier–Jacobi cases together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, with absolute
convergence. Source: B. Wang Peng Jun, Global theta lifting and automorphic periods associated to
nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5; for the local case,
R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K. Morimoto, Math. Ann.
391 (2025) §3.

This file: Surviving rational orbit by Witt's theorem, its stabiliser, twists killing other terms.
Constant terms along graded isotropic subspaces: substitution rules, Fourier expansion, next generic
function. One unfolding step transferring Bessel or Fourier-Jacobi periods across a theta lift. -/

noncomputable section

section

open _root_.GRHLean.Finite _root_.Finite _root_.GRHLean.Finset _root_.Finset MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Space _root_.GRHLean.WeilData

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero IsOrderedRing.toIsStrictOrderedRing

attribute [-simp] Matrix.one_apply

attribute [local grind] HasDegreeGe sum_eq_zero Grading.hasDegreeGe_neg_one_stringMap
  Grading.gradeOf_stringReversal Matrix.sub_apply star_zero

attribute [local simp] HasDegreeGe Fin.val_inj mulVec_neg mul_vecMulVec eichlerMap mul_sub star_form

end

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

open _root_.GRHLean.Matrix _root_.Matrix _root_.QuotientAddGroup _root_.Subtype _root_.GRHLean.WeilData _root_.Function _root_.GRHLean.Space _root_.GRHLean.Space.Splitting _root_.Circle _root_.GRHLean.Set _root_.Set _root_.GRHLean.Heisenberg MatMul
  _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.MulAction _root_.ProbabilityTheory _root_.ENNReal _root_.ContinuousLinearMap
variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s : ℕ} {s' : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

omit [WeilData E] in
lemma Space.mul_mem_ratMatrices {γ δ w} : γ ∈ V.Γ → δ ∈ V'.Γ → w ∈ ratMatrices E ι' ι →
  V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) ∈ ratMatrices .. := by simp +contextual [Γ,
  ratCoordMatrix, ratEmbed, ratMatrices, U.map, comm, ← Matrix.map_mul]

/-- The rational points of U(V) whose matrix in rational coordinates lowers no d-grade, that is,
has entry (i, j) zero whenever d(i) < d(j). -/
def Space.ratParabolic (V : Space E _ ε') :=
  V.Γ ⊓ (parabolic (-d ·)).comap V.ratCoordMatrix.toHomUnits

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Data.omega_eq_one_of_not_isChosen _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.IsScalarFrame _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.pderiv_subst _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Eichler commutation relation of Hecke polynomials through theta lifts at split places. -/


open _root_.GRHLean.Matrix _root_.Matrix _root_.Fintype _root_.GRHLean.WeilData _root_.GRHLean.AutChar _root_.GRHLean.HeckeChar _root_.Valued _root_.GRHLean.Space _root_.GRHLean.G _root_.GRHLean.CharUnramifiedAt
open _root_.Finset hiding card

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [Fintype m] {w : FinPlace E} [AddCommGroup W]
  [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k}
  (hk : card m = card n + k) (ha : CharUnramifiedAt a.baseChange.finPart w) (hb :
  CharUnramifiedAt b.baseChange.finPart w) (hw : w.IsSplit)

lemma CharUnramifiedAt.apply_locFullIdele {χ} (h : CharUnramifiedAt (finPart χ) w) x :
  χ.1 (locFullIdele w x) =
  χ.atUnif w ^ (-(v x.1).log) := by simpa using! congr($(h.apply_locIdele_eq_zpow x).1)

lemma heckePolyOp_eq_sum {v} (hv : v ∈ sphericalAt π w) X : heckePolyOp π hw X v = ∑ U,
  heckePolyCoeff X U • π (atSplit hw (transposeGL (basicCosetRep U))) v ∧
  heckePolyOp π hw.star X v = ∑ U, heckePolyCoeff X U • π (atSplit hw (basicCosetRep U)⁻¹)
  v := by simp [heckePolyOp, heckePolyEval, ↓← mem_sphericalAt_iff, heckeSplit_star, *,
  heckeFun_basicDoubleCoset_inv, heckeSplit.eq_1 _ hw, heckeGL_eq_sum, sum_filter, smul_sum,
  sum_comm, heckePolyCoeff, card_ResField, le_card_of_mem_basicDoubleCoset (basicCosetRep_spec _).1]

/-- At a split place w of norm q, a vector fixed by the finite adelic unitary group of rank n is
spherical, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l X). -/
lemma isSphericalWith_trivialHecke {v} (hv : ∀ g, π g v = v) : IsSphericalWith π hw
  (trivialHecke w.q (card n)) v := by simp [IsSphericalWith, heckePolyOp_eq_sum, *,
  ← sum_smul, by simpa [card_ResField] using q_binomial_submodule n (ResField w) ⊤]

include ha hw

lemma CharUnramifiedAt.det_maxCompactAt_eq_one {g s} (hg : g ∈ maxCompactAt n w) :
  a.1 (detFin s g) = 1 := by ext; erw [det_of_supportedOn, detOn_eq_prod, prod_singleton,
  ha.apply_locFullIdele] <;> simp_all [mem_intGL_iff_det.1 (mem_Kf_iff.1 ..)]


variable [WeilData E] {s t} {S : Space E n s} {T : Space E m t} {f p}
  (hf : (S.hom T).projOn {w} f = f)
include hb hf

/-- Let w be split, f vacuum at w, a, b unramified there. The Hecke sum at X of U(T), or U(S),
sends f to f named at w by `trivialHecke`(d − rk(x mod w), νX) on integral x; (d, ν) = (m,
a.frobValue n w), or (n, b.frobValue m w) (`AutChar.frobValue`). -/
lemma sum_heckePolyCoeff_smul_pairWeil X : let N d c :=
    (name _ {w} (residueDatum (fun _ ↦ w) fun x ↦ trivialHecke w.q (d - (x ()).rank)
    (X * c)) f); ∑ U, heckePolyCoeff X U • pairWeil S T a b ((1, 1), 1, atSplit hw (transposeGL
    (basicCosetRep U))) f = N (card m) (a.frobValue n w) ∧ ∑ U, heckePolyCoeff X U • pairWeil S T a
    b ((1, atSplit hw (basicCosetRep U)⁻¹), 1, 1) f = N (card n) (b.frobValue m w) := by
  nth_rw 2 3 [← hf]
  simp (disch := simp [*]) only [← name_boxIndicator, pairWeil_name_on, smul_name,
    ← _root_.sum_apply, ← map_sum, ← coe_singleton, detOn_eq_prod, frobValue, AutChar.spaceChar]
  constructor <;> congr with <;> simp [*, apply_locFullIdele, atUnif, ideleAbs_locFullIdele,
    charUnramifiedAt_upsilon, norm_locField_eq_q_zpow, basicCosetRep_spec, (basicCosetRep_spec
    _).1.2, -coe_units_inv, Real.sqrt_eq_rpow, ← Real.rpow_pow_comm, mem_integralBox,
    Real.inv_rpow, idem_mul_mem_Ô, ← evalAt_apply, matToVec, RingHom.map_matrix_mul, ite_and,
    ← transpose_apply (_ * Matrix.map _ _), -transpose_apply, @forall_comm m, ← card_ResField,
    residueDatum, v_mul_inv_le_one_iff
    (basicCosetRep_spec _).1, -rank_transpose, -mulVecLin_transpose, sum_filter, ↓card_sub_rank,
    ← rank_transpose (.map _ _), ← q_binomial_submodule, atSplit, Gf.atPlace, evalAt_star_locGL,
    ← GeneralLinearGroup.val_map_apply, -Units.coe_star] <;> congr! 3 <;> ring

include hk

/-- Hecke transfer: w split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, Λ
linear, Λ(ω(g,h)f) = π(g)ρ(h)Λf for finite g, h. Then Λf is K_w-fixed for π and ρ, and
P_w^ρ(X)Λf = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·P_{w̄}^π(q^{k/2}χ_Sχ_T⁻¹(w)X)Λf.

Known result: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation. -/
lemma hecke_transfer_of_equivariant (Λ : _ →ₗ[ℂ] W) π ρ (hΛ : ∀ g h,
  Λ (pairWeil S T a b ((1, g), 1, h) f) = π g (ρ h (Λ f))) : Λ f ∈ sphericalAt π w ∧
  Λ f ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (Λ f) = trivialHecke w.q k (a.frobValue n w * X) •
  heckePolyOp π hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X) (Λ f) := by
  simp [heckePolyOp_eq_sum, *, -hΛ, -map_inv, -map_smul, ← by simpa using And.intro (hΛ · 1) (hΛ 1),
    ← Prod.mk_one_one, pairWeil_eq_smul_of_projOn_eq {w}, det_maxCompactAt_eq_one _
    hw, -LinearMap.map_smulₛₗ, ← map_sum, sum_heckePolyCoeff_smul_pairWeil, smul_name,
    ← LinearMap.map_smul_of_tower]
  congr!
  simp [funext_iff, residueDatum, add_comm, prod_range_add, Nat.add_sub_assoc, rank_le_card_width]
  congr! 4 <;> simp [frobValue, atUnif, field, pow_add]

/-- Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, B bilinear,
ρ(h)B(f,v) = B(ω(g,h)f, π(g)v) for finite g, h, and v K_w-fixed. Then B(f,v) is K_w-fixed
and P_w^ρ(X)B(f,v) = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·B(f, P_w^π(q^{k/2}χ_Sχ_T⁻¹(w)X)v). -/
lemma hecke_transfer_of_pairing {ρ} {M : Submodule ℂ _} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z) o (hB : ∀ g h v,
  ∃ Ψ, Ψ.1 = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, o⟩ v) = B Ψ (π g v)) {v} (hv :
  v ∈ sphericalAt π w) : B ⟨f, o⟩ v ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (B ⟨f, o⟩ v) =
  trivialHecke w.q k (a.frobValue n w * X) • B ⟨f, o⟩ (heckePolyOp π hw
  (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v) := by
  obtain ⟨B, ⟨⟩⟩ := B.exists_extend
  have ⟨h, K, H⟩ := hecke_transfer_of_equivariant hk ha hb hw hf B (π.linHom 1) (.linHom 1 ρ)
    (by simp [DFunLike.ext_iff, by simpa using hB ·])
  use (congr($(K ·) v)), (by erw [← map_heckePolyOp (.applyₗ v) _ ?_, H ·,
    heckePolyOp_adjoint _ .applyₗ hv h] <;> simp)

/-- Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, f an arrow
e → e' (`IsArrow`). If y is spherical at w with Hecke eigenvalue p(X), so is its lift, with
∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·p(q^{k/2}χ_Sχ_T⁻¹(w)X). -/
lemma isSphericalWith_formLift {e e' y} (A : IsArrow (pairThetaKer S T a b) e e' f) (h :
  IsSphericalWith (S.formRep e) hw p y) : IsSphericalWith (T.formRep e') hw (fun X ↦ trivialHecke
  w.q k (a.frobValue n w * X) * p (w.q ^ k * a.frobValue n w / b.frobValue m w * X)) (formLift
  (pairThetaKer S T a b) e _ f y) := (hecke_transfer_of_pairing hk ha hb hw hf (.domRestrict _ ⊤) ⟨⟩
  (by simp [← A.formRep_formLift]) h.1).imp_right (by simp [h.2, mul_smul])

end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Weights
attribute [-instance] _root_.GRHLean.Data.finite_pair _root_.GRHLean.Data.hasLogBound_rootDisc _root_.GRHLean.Data.hasLogBound_varpi _root_.GRHLean.Data.hasWeight_liftChar _root_.GRHLean.Data.instCoeTwistTameChar _root_.GRHLean.Data.instCoeTwsTwist _root_.GRHLean.Data.instFactPrimeN _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHLean.Data.instOneTwist _root_.GRHLean.Data.instOneTws _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts. -/

open _root_.Real _root_.GRHLean.Set _root_.Set

namespace Data

variable {P} (D : Data P P.c) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

include hj

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance instHasLogUpperCastRealWOfNatNatHAddLogB : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

end Data

end GRHLean
end

section
-- module Solutions.GRHLean.New.Rows.StackedDeterminants
attribute [-instance] _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Records of the data and parameters used below, and names for their objects.

Dictionaries between two encodings of the same objects.

Set-up for this proof: Exchange of theta kernels with explicit determinant polynomials. A fixed
multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides, times a
non-zero factor sized by Hecke L-values and the conductor. A block form moves the twist onto a
square block. Known: the first term identity between theta integrals of complementary
spaces, and determinant harmonics. See Gan–Qiu–Takeda, The regularized Siegel–Weil
formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the Segal–Shale–Weil
representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel modular forms and
theta series attached to quaternion algebras, 1991.

This file: Record of auxiliary dual pair: levels, characters, data, theta descent, Hecke test
polynomial. Record of the splitting of V, residue rings modulo squared level, generator idele.
Bordered determinant, trivial modulus, the carrier lift and the summing form. Products of bordered
determinants, their substitution law, and coordinates in a Schur basis. -/

noncomputable section

open _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate _root_.Fintype _root_.GRHLean.Subgroup _root_.Subgroup _root_.GRHLean.Space _root_.GRHLean.WeilData _root_.Sum MatMul

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]

namespace AuxPair

variable {E r n} (O : AuxPair E r n)

/-- The subgroup of K₀ of elements fixing the basis vectors indexed by `O.incl` modulo places of M
and preserving the span of the others modulo places of Q. -/
abbrev levelGroup := levelOf _ (auxLevel O.1 O.incl)

end AuxPair

open _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHLean.Modulus _root_.GRHLean.Set _root_.Set _root_.NumberField.Set _root_.GRHLean.Gf _root_.GRHLean.LevelPlaces _root_.Quotient _root_.Ideal.Quotient _root_.Set.Quotient _root_.MvPolynomial _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N]
  [Fintype m] {S : LevelPlaces E} (O : AuxPair E r n)

/-- The chosen integral idele generating the product M of the places `O.chosenPlace`, equal to 1 at
the places not dividing M. -/
def AuxPair.genIdele := (O.levelModulus 1 false).generator

/-- For an auxiliary pair O, the idele `AuxPair.genIdele` generating the modulus M, regarded as an
element of the ring Ô of integral finite adeles of E. -/
abbrev AuxPair.genIntAdele : Ô E := ⟨O.genIdele, (generator_spec _).1⟩

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Seesaw.EdgePair
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.apply_vecAtPoint _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Finite part of the zero term; its frequency lies in the dual period lattice. Two lifts as
one arrow: weight-zero splitting, finite evaluation map and its equivariance. -/

noncomputable section

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.GRHLean.Grading _root_.Kronecker _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Space _root_.GRHLean.Space.Splitting

attribute [-simp] Unitary.mul_star_self_of_mem

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype
  ι'] [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype X₀] [Fintype q] {ε ε' ε'' s s'
  s''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') {Y'' : Grading V'' N X₀ s''} {w : ι → ℤ} (Y'' : Grading V'' N X₀ s'')

attribute [local simp] Fintype.card_subtype ratCoordMatrix_inclX diagonal_apply det_inclX entrywise
  inclMatrix ratCoordMatrix_sum

omit [WeilData E] in
lemma inclX_mul_stringMap_mul_inclX_inv g g' : V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' *
  V.ratCoordMatrix (Y.inclX g)⁻¹ = Y.stringMap Y' := by
  simp [← map_inv, stringMap, reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv]

attribute [local simp ←] Function.Embedding.toFun_eq_coe

attribute [local simp] Function.Injective G.blockEmb stringMap stringReversal Subtype.ext_iff
  stackedT flipSpace gradedGram hypSum

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Seesaw.IndexTypes
attribute [-instance] _root_.GRHLean.Data.finite_pair _root_.GRHLean.Data.instCoeTwsTwist _root_.GRHLean.Data.instOneTws _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Modulus.instFintypeResRing _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.finite_torsionBy _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Different generator and root discriminant lie between x^10 and x^12. Chosen places above
g, tame characters there, base characters and pairs for the data. Row parameter, level prime N and
its size, tame twists, characters of the lifts. Index types, signs, parameters, level group and good
idempotent for the proof's spaces. -/

noncomputable section

open _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Nat _root_.Nat _root_.GRHLean.AutChar _root_.GRHLean.Finset _root_.Finset Fint _root_.MulChar _root_.NeZero _root_.NumberField _root_.GRHLean.Parameters _root_.Polynomial

variable {P} (D : Data P P.c) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}

namespace Data

variable [Fintype S] [Fintype T] {P : Parameters} (D : Data P P.c) (j : ℕ)

/-- The element e₀ of ℂ[𝖦], the sum of `tupleIdem` c over c in `goodTupleFamilies` for the integer
`Parameters.Mω`. -/
def e₀ := ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c
end Data
end

end GRHLean
end


