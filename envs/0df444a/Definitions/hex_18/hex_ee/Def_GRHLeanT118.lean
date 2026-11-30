-- Prove2me | Definitions.hex_18.hex_ee.Def_GRHLeanT118
-- name    : GRHLeanT118
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T20:07:14.495161+00:00
-- url     : https://prove2.me/theorems/18eeea8b-0bcf-5b72-91bf-b3f893f0e0fe
-- title:
--   Definitions bundle GRHLeanT118 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 80 declarations of that development: 25 definitions, 3 inductive types or structures, 3 instances and 49 theorems. The definitions and types are `GRHLean.AnalyticFamily`, `GRHLean.CMLattice`, `GRHLean.CMLattice.monomialSection`, `GRHLean.CMLattice.multiplier`, `GRHLean.CMLattice.phiThetaCube`, `GRHLean.CMLattice.sections`, `GRHLean.CMLattice.translatedWp`, `GRHLean.CMLattice.translatedWpDeriv`, `GRHLean.CMLattice.twistedTranslate`, `GRHLean.CMLattice.Λ`, `GRHLean.CMLattice.θ`, `GRHLean.PeriodMap.bicharacter`, `GRHLean.PeriodMap.exists_thetaSpace_lagrangian_le_span`, `GRHLean.PeriodMap.thetaCoord`, `GRHLean.PolyRep.blockScalar`, `GRHLean.PolyRep.branchVector`, `GRHLean.PolyRep.comulMatrix`, `GRHLean.PolyRep.newRowOrder`, `GRHLean.ThetaObject.TorusModel`, `GRHLean.ThetaObject.TorusModel.π`, `GRHLean.ThetaTorus.doubledCoeffs`, `GRHLean.ThetaTorus.thetaProduct`, `GRHLean.countTerm`, `GRHLean.heckeAlgebra`, `GRHLean.heckeCosetFn`, `GRHLean.paddingTuple`, `GRHLean.stdLattice.traceOneAdele`, `GRHLean.weylNormSq`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.CM.Sigma.CurveTheta`, `Lib.CM.Sigma.PadicSeriesDefs`, `Lib.ClassField.Local.ArtinMapAtPlace`, `Lib.GLn.Branching.BranchingVector`, `Lib.GLn.SchurModule.Gram`, `Lib.Shimura.IntegralModel.NeatLevel`, `Lib.Shimura.ThetaModuli.ThetaTorus`, `Lib.Shimura.ThetaNormality.RiemannRelation`, `Lib.Shimura.Uniformisation.ModelAlongArc`, `Lib.Weil.Construction.FiniteHeisenberg`.
--
--   **Imports.** It imports the bundles `GRHLeanT099`, `GRHLeanT100`, `GRHLeanT101`, `GRHLeanT102` and `GRHLeanT103` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT134`, `GRHLeanT135`, `GRHLeanT136`, `GRHLeanT137`, `GRHLeanT138`, `GRHLeanT140`, `GRHLeanT141`, `GRHLeanT142`, `GRHLeanT146`, `GRHLeanT147`, `GRHLeanT148`, `GRHLeanT149` and `GRHLeanT150`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.Basic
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
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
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
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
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
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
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
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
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
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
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
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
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
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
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
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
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
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.AsymptoticCone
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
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
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_8c.hex_72.Def_GRHLeanT099
import Definitions.hex_df.hex_3e.Def_GRHLeanT100
import Definitions.hex_41.hex_b5.Def_GRHLeanT101
import Definitions.hex_6f.hex_40.Def_GRHLeanT102
import Definitions.hex_59.hex_83.Def_GRHLeanT103

section
-- module Solutions.GRHLean.Lib.CM.Sigma.CurveTheta
attribute [-instance] _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instHeegD _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instGermClassAnalyticAtComplex _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sizeAt_mul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.thetaNorm_zero _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

-- Elaborated asynchronously, as in the release's build: synchronously (the verifier's default)
-- a proof below fails.
set_option Elab.async true

namespace GRHLean
open GRHLean

/-! Known result: sigma and theta functions of a lattice, addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Weierstrass functions cover the cubic; sigma doubling; zeros and derivative of ℘'. Taylor
series, normalised CM lattice, theta function and coordinates at a 2-torsion origin. Generator of
the imaginary quadratic integer ring; stability under conjugation. Lattice invariants via E4, E6,
discriminant; uniformisation of elliptic curves. CM lattices correspond to scaled fractional ideals;
existence and area formula. Theta function shifted by a two-torsion point: cubic, addition,
doubling, multiplier. -/

noncomputable section

open _root_.Set _root_.Complex _root_.ComplexConjugate _root_.EisensteinSeries _root_.FractionalIdeal _root_.GRHLean.IsAppellHumbert _root_.GRHLean.QuadField
  _root_.ModularForm _root_.ModularFormClass _root_.Module _root_.NeZero _root_.NumberField _root_.GRHLean.PeriodPair _root_.PeriodPair _root_.Submodule _root_.UpperHalfPlane
  _root_.nonZeroDivisors _root_.Module.Basis

open scoped _root_.Real

variable (L) {z} (hz : z ∉ PeriodPair.lattice L) (d : ℕ)

include hz

/-- A lattice Λ, a point t of order two with g₂ = 12℘(t)² − 4 (that is, ℘″(t) = 2), and a₁ with
a₁² = 12℘(t); if d ≠ 0, also 𝒪_K Λ ⊂ Λ and ωt, ω̄t ∉ Λ. -/
structure CMLattice (d) extends periodPair : PeriodPair where
  (t a₁) g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  mul_mem_of_quadInt [NeZero d] {a} : a ∈ quadInt d → ∀ ⦃x⦄, x ∈ periodPair.lattice →
    a * x ∈ periodPair.lattice
  two_t_mem : t + t ∈ periodPair.lattice
  t_notMem : t ∉ periodPair.lattice
  quadGen_mul_t_notMem [NeZero d] :
    quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

variable {d : ℕ} (C : CMLattice d) (m : ℕ) (z : ℂ)

/-- The period lattice Λ ⊂ ℂ of a CM datum. -/
abbrev CMLattice.Λ := C.lattice

/-- The twisted translation by y for the form mH: (U^m_y F)(z) = exp(−mπ(zȳ + |y|²/2)/A)·F(z +
y), A the area of Λ. -/
abbrev CMLattice.twistedTranslate y f := (m • C.hermitianForm).thetaShift y f

/-- The multiplier l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
form of H. -/
def CMLattice.multiplier l := sigmaSign C.1 l * C.hermitianForm.riemannPhase l C.t

/-- The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
multiplier χ^m, with H = `PeriodPair.hermitianForm` and χ = `CMLattice.multiplier`. -/
abbrev CMLattice.sections := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

/-- The function z ↦ (U_tσ)(z)/(U_tσ)(0): the twisted translate of the sigma function by the
2-torsion point t, normalised to 1 at 0. -/
def CMLattice.θ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

/-- The function z ↦ ℘(z+t)−℘(t) for the lattice Λ and its 2-torsion point t. -/
def CMLattice.translatedWp := ℘[C.1] (z + C.t) - ℘[C.1] C.t

/-- The function φ(z)=½(℘′(z+t)−a₁ξ(z)), where ξ(z)=℘(z+t)−℘(t). -/
def CMLattice.translatedWpDeriv := (℘'[C.1] (z + C.t) - C.a₁ * C.translatedWp z) / 2

/-- The entire function G = σ·(σ′θ − σθ′ − ½a₁σθ), which equals φθ³ off t + Λ. -/
def CMLattice.phiThetaCube := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

omit hz

/-- The function φ(z) = ½(℘′(z+t) − a₁ξ(z)) vanishes at z = 0. -/
@[simp] lemma CMLattice.translatedWpDeriv_zero : C.translatedWpDeriv 0 = 0 := by grind
  [translatedWpDeriv, translatedWp, derivWeierstrassP_eq_zero_iff, CMLattice]

lemma CMLattice.quadGen_mem_quadInt [PrimeSevenModEight d] : quadGen d ∈ quadInt d := ⟨c₀ d, rfl⟩

variable [PrimeSevenModEight d]
  {C : CMLattice d}
  {x}
  {d'}
  (C' : CMLattice d')
  {z : ℂ}

attribute [-simp] map_zero

namespace CMLattice

instance isAppellHumbert_multiplier : IsAppellHumbert C'.hermitianForm C'.multiplier := .shift _

/-- The function θ of a CM lattice is a section of degree one: a theta function for Λ with
hermitian form H and multiplier χ. -/
lemma θ_mem : C'.θ ∈ C'.sections 1 := ⟨by fun_prop [θ], by
  simp_all [θ, twistedTranslate, (thetaShift_mem sigma_mem_thetaSpace _).2, multiplier, field]⟩

@[fun_prop] lemma differentiable_θ : Differentiable ℂ C'.θ := C'.θ_mem.1

attribute [local simp] thetaShift_apply CMLattice.t_notMem CMLattice.two_t_mem CMLattice.θ exp_add
  exp_neg exp_sub canonicalMultiplier deriv_comp_add_const fieldEq riemannForm_def sigmaSign

@[simp] lemma θ_zero : C'.θ 0 = 1 := by simp

/-- The theta function θ of C vanishes at z if and only if z − t lies in Λ, with t the point of
order two of C. -/
@[simp] lemma θ_eq_zero_iff : C'.θ z = 0 ↔ z + C'.t ∈ C'.Λ := by simp

variable {d : ℕ} (C : CMLattice d) {z : ℂ} (z' : ℂ)

/-- The theta function θ of a CM lattice is even: θ(−z) = θ(z) for all complex z. -/
@[simp] lemma θ_neg : C.θ (-z') = C.θ z' := by simp [-hermitianForm_apply, ← sigma_neg,
  sub_add_add_cancel z' .. ▸ sigma_mem_thetaSpace.2 _ C.two_t_mem _, neg_add_eq_sub]

/-- For z outside the lattice Λ, θ(z)² = (℘(z) − ℘(t))·σ(z)², with t the point of order two of
C. -/
lemma θ_sq : z ∉ C.Λ → C.θ z ^ 2 = (℘[C.1] z - ℘[C.1] C.t) * C.σ z ^ 2 := by
  nth_rw 1 [sq, ← θ_neg]; simp; grind [→ sigma_add_mul_sigma_sub, CMLattice]

lemma g₃_eq : C.g₃ = 4 * ℘[C.1] C.t ^ 3 - C.g₂ * ℘[C.1] C.t := by
  grind [→ derivWeierstrassP_sq, CMLattice, derivWeierstrassP_eq_zero_iff]

attribute [local grind! .] CMLattice.a₁_sq CMLattice.g₃_eq CMLattice.quadGen_mul_t_notMem
  CMLattice.g₂_eq CMLattice.translatedWp.eq_1 ofReal_ne_zero derivWeierstrassP_sq area_pos

/-- The discriminant g₂³ − 27g₃² of a CM lattice equals a₁⁴ − 64. -/
lemma disc_eq : C.g₂ ^ 3 - 27 * C.g₃ ^ 2 = C.a₁ ^ 4 - 64 := by grind

@[simp] lemma deriv_translatedWp : deriv C.translatedWp z' = 2 * C.translatedWpDeriv z' + C.a₁ *
  C.translatedWp z' := by simp [translatedWp.eq_unfold, translatedWpDeriv]

lemma deriv_translatedWpDeriv_eq (hz : z + C.t ∉ C.Λ) : deriv C.translatedWpDeriv z = 1 + 3 *
  C.translatedWp z ^ 2 - C.a₁ * C.translatedWpDeriv z := by simp (disch := fun_prop)
  [translatedWpDeriv.eq_unfold, translatedWp, deriv_derivWeierstrassP _ hz]; grind

lemma theta_add_mul_theta_sub (hz : z + C.t ∉ C.Λ) : ∀ w, C.θ (z + w) * C.θ (z - w) =
  C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedWp z * C.σ w ^ 2) := C.eq_of_eq_off_lattice 0
  (by simp +contextual [↓θ_sq, -hermitianForm_apply]; grind [→ sigma_add_mul_sigma_sub])

@[fun_prop] lemma analyticAt_translatedWp_zero :
  AnalyticAt ℂ C.translatedWp 0 := by fun_prop (disch := simp) [translatedWp]

@[fun_prop] lemma analyticAt_translatedWpDeriv_zero :
  AnalyticAt ℂ C.translatedWpDeriv 0 := by fun_prop (disch := simp) [translatedWpDeriv]

attribute [-simp] CMLattice.θ hermitianForm_apply map_mul

/-- For a CM datum, the function φ(z) = ½(℘′(z + t) − a₁ξ(z)), with ξ(z) = ℘(z + t) − ℘(t), has
derivative 1 at 0. -/
@[simp] lemma deriv_translatedWpDeriv_zero :
  deriv C.translatedWpDeriv 0 = 1 := by simp [deriv_translatedWpDeriv_eq, translatedWp]

/-- At every z outside t + Λ one has σ² = ξθ² and G = φθ³, where G = `CMLattice.phiThetaCube` and φ
= `CMLattice.translatedWpDeriv`. -/
lemma phiThetaCube_spec : ∀ z, z + C.t ∉ C.Λ → C.σ z ^ 2 = C.translatedWp z * C.θ z ^ 2 ∧
  C.phiThetaCube z = C.translatedWpDeriv z * C.θ z ^ 3 := by
  have x := by simpa [θ.eq_1 _ (_ + _), add_assoc, sigma_mem_thetaSpace.2,
    C.θ_eq_zero_iff.2] using (@C.theta_add_mul_theta_sub _ · · (-C.t))
  have e := by simpa +contextual (disch := (try unfold translatedWp); fun_prop) [EqOn] using
    (EqOn.deriv · C.isClosed_lattice.1.preimage_of_continuous) x
  simp [phiThetaCube]; grind [exp_ne_zero, by
    simpa (disch := fun_prop) using
      EqOn.deriv e C.isClosed_lattice.1.preimage_of_continuous (by simp : 0 + C.t ∉ _)]

/-- Duplication formula for the theta function of a CM lattice: θ(2z) = θ(z)⁴ − σ(z)⁴ for all
complex z. -/
@[simp] lemma θ_two_mul : ∀ z, C.θ (2 * z) = C.θ z ^ 4 - C.σ z ^ 4 := C.eq_of_eq_off_lattice C.t (by
  grind [phiThetaCube_spec, theta_add_mul_theta_sub, θ_zero, two_mul])

end CMLattice
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.CM.Sigma.PadicSeriesDefs
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Supporting lemmas (textbook or folklore).

Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: Sections of degree m on the curve: division and spanning monomials. Taylor series at 0 of
analytic functions: ring laws and injectivity. Ring of integers of C_p and inclusion of integral
power series. -/

open _root_.Complex _root_.GRHLean.Nat _root_.Nat _root_.AnalyticAt _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.GRHLean.IsAppellHumbert _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Submodule

variable {d} (C : CMLattice d) (x : ℕ × ℕ × ℕ) {f g : ℂ → ℂ} {p : ℕ} [Fact p.Prime] {σ : Type}

/-- For a triple (a, b, c) of natural numbers, the function θ^a·σ^{2b}·G^c on ℂ, with σ the
sigma function and G = `CMLattice.phiThetaCube` the entire function φθ³. -/
@[local simp] noncomputable def CMLattice.monomialSection :=
  C.θ ^ x.1 * ((C.σ ^ 2) ^ x.2.1 * C.phiThetaCube ^ x.2.2)

@[fun_prop] lemma CMLattice.differentiable_monomialSection :
  Differentiable ℂ (C.monomialSection x) := by fun_prop [monomialSection, phiThetaCube]

attribute [fun_prop] Differentiable.analyticAt

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Local.ArtinMapAtPlace
attribute [-instance] _root_.GRHLean.FrobGal.galAct _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.actAmax _root_.GRHLean.actBPlus _root_.GRHLean.actBdR _root_.GRHLean.actBdRPlus _root_.GRHLean.actOFlat _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.finIdeleAbs_locIdele _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isBiInvariant_basicDoubleCoset _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.residueOrZero_eq_zero _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Local class field theory, covering the invariant of the Brauer group, the Artin
map, norms and the tame symbol. It is proved here for henselian fields such as fixed fields of
decomposition groups, and the norm index in prime degree comes from Tate's lemma on the Herbrand
quotient. The Artin map sends uniformisers to geometric Frobenii. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

This file: Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame
generator. -/

attribute [-simp] map_smul one_apply


open _root_.Filter _root_.GRHLean.WithZero _root_.WithZero _root_.Units _root_.Module _root_.GRHLean.LinearMap _root_.LinearMap _root_.Classical _root_.GRHLean.Subgroup _root_.Subgroup _root_.DFunLike _root_.GRHLean.QZChar _root_.GRHLean.IsProGalois _root_.Valued
variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

variable [Algebra K Ω]

namespace IsPlaceOver

variable [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {A : ClosurePlace} (h : IsPlaceOver A w)

include h

open _root_.Valuation

attribute [-simp] _root_.GRHLean.valuation_intQpBar_lt_one_iff in
/-- Tame symbol: let π ∈ K be a uniformiser at A over w, y^(N w − 1) = π, and u a unit of K_w with
local Artin symbol s. Then for x ∈ K, u ≡ x at w iff sy/y ≡ x at A. -/
lemma localArtin_tame_symbol {π} (hπ : IsUniformiser A π) {s : decompGroup Γ A} {u} (hu :
  v u.1 = 1) (e : localArtin Γ A w u = s) {y} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x} :
  v (u.1 - algebraMap K _ x) < 1 ↔ A.valuation (s.1 • y / y - algebraMap K Ω x) < 1 := by
  obtain ⟨a, p, _, b, j, ⟨F⟩⟩ := v_algebraMap_eq_valuation π ▸ h.isUniformiser_iff.1 hπ,
    h.exists_isCompletionEmb Γ
  obtain ⟨_, hF, q, hv, rfl, d⟩ := F.2.1, (h.isLocalArtin_localArtin F).1, F.residueCard_eq,
    map_one_sub_of_lt _ (F.residueCard_eq ▸ valuation_residueCard_lt_one), F.comap_eq,
    (isEquiv_iff_valuationSubring ..).2 F.valRingBelow_eq
  refine ((((intQpBar p).valuation.ltAddSubgroup 1).add_mem_cancel_left (x := j (s.1 • y / y) - b.2
    u.1) ?_).trans d.lt_one_iff_lt_one).symm.trans (by simp [F.map_algebraMap, val_comap_lt_one])
  let ϖ := mk0 _ (ne_zero_of_map (a ▸ exp_ne_zero))
  apply_fun j at hy
  cases' _ : w.q with n <;> simp_all [F.map_algebraMap]
  obtain ⟨⟨_, n0⟩, φ, ⟨hφ⟩⟩ := ne_zero_of_tame_root (π := ϖ) hv hy,
    hF.exists_frob_of_isUniformiser (π := ϖ) (F.isUniformiser_iff.2 a)
  have e : ∀ g, cycCharMod _ n g = 1 := (F.frobenius_spec.2.1 hφ).eq
    (by simp_all [cycCharMod_of_mem_inertiaGroup _ hv, hφ.cycCharMod_eq,
    ← val_inj]) (.of_isOpen_ker _ isOpen_ker_cycCharMod.1)
  choose a f ha hf using
    (exists_kummer_cocycle e <| DiscreteUnits.ofBase (K := LocField w) _ _ <| .ofMul ·)
  have := (kummer_cup_eq_neg_cyclicClass (ha u) (f ϖ) _ ?_).symm.trans ((cupProduct_flip (W :=
    unitsModule _) (M := .of (.trivial ..)) (.compr₂ .mul (rootPowHom _ n).1) ?_ (f ϖ) (f u)).trans
    (neg_inj.2 (kummer_cup_eq_neg_cyclicClass (ha ϖ) (f u) _ ?_)))
  all_goals simp_all [← map_cycCharMod_mul, ← hf _ _ (ha _), ← map_nsmul, mul_comm, ← hF _,
    DiscreteUnits.ext_iff,
    F.isClassOfInv_classOfInv.1.eq_iff, QZ.ofZMod_injective.eq_iff, -Subtype.forall]
  simp [← d.eq_one_iff_eq_one, ← ha, n0.1] at hu
  erw [F.equivariant, ← hf ϖ (.mk0 _ (by simpa)) hy, this, hf _ _ (ha _)]
  simpa [div_sub', pow_succ', *] using hφ.2 _ hu.le

end IsPlaceOver

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.GLn.SchurModule.Gram
attribute [-instance] _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Contravariant form on Weyl's lattice: symmetric, positive, invariant, inverse to the
Fischer product up to the hook number. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.MvPolynomial _root_.Module _root_.GRHLean.PolyRep _root_.ComplexOrder _root_.Sigma _root_.Function _root_.Fintype _root_.Equiv _root_.GRHLean.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHLean.Matrix _root_.Matrix
variable {Φ R S} [CommRing R] [CommRing S] [Fintype Φ] {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
  [∀ τ, Fintype (n' τ)] {κ} (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S) (N)
  (ι : ∀ τ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ, Matrix (n τ) (n τ) R) (ξ η s : _ → R)
  (y : (Σ τ, n τ) × ℕ → R) (h : FitsRanks n n' κ) (z : ∀ τ, Matrix (n' τ) (n τ) R)
attribute [local simp] comp_def weylEval Fin.val_inj ite_and permArray Matrix.mul_apply mul_sum
  minor linearCombination_apply dotProduct Matrix.map mulVec RingHom.map_det detPow tableauPoly
  AlgHom.map_det

namespace PolyRep

lemma rowSubst_highestPoly : rowSubst (fun τ ↦ of fun i a ↦ y (⟨τ, a⟩, i.1)) (highestPoly R κ N) =
  ∏ τ, ∏ h ∈ range (N τ), (of fun s t : Fin h ↦ ∑ a,
  y (⟨τ, a⟩, s) • X (⟨τ, a⟩, ↑t)).det ^ κ τ h := by simp [highestPoly, prod_range, rowSubst]

/-- The kernel K(x, y) = f(yᵀx) of `weylKernel` is symmetric: K(x, y) = K(y, x) for all arrays x,
y over a commutative ring. -/
lemma weylKernel_symm : weylKernel n κ y = eval (C ∘ y) (weylKernel n κ X) := by
  simp [weylKernel, rowSubst_highestPoly, ← C_mul', mul_comm]; congr! 3; apply det_transpose

lemma weylKernel_borelMul b : weylKernel n κ (borelMul fst b y) =
  ((diagramWeight (rankAt n) κ).prod fun p ↦ (b (p.1, p.2, p.2) ^ ·))
  • weylKernel n κ y := by simpa [← C_mul', map_finsuppProd, borelMul, @weylKernel_symm _ R] using!
  (mem_nabla.1 (weylKernel_mem_nablaFam X) _ (C ∘ b) (C ∘ y))

/-- For square matrices g_τ and scalars s_τ, the block diagonal matrix diag(g_τ,s_τ), reindexed
by n'_τ through the bijection n_τ ⊔ {point} ≅ n'_τ. -/
noncomputable def blockScalar τ := ((g τ).fromBlocks 0 0 (diagonal fun _ ↦ s τ)).reindex (ι τ) (ι τ)

lemma rowSubst_weylKernel_permArray (hg : ∀ τ, (g τ)ᵀ.BlockTriangular (e τ)) :
  rowSubst g (weylKernel n κ (permArray e)) =
  (∏ τ, ∏ a, g τ a a ^ diagramWeight (rankAt n) κ (τ, e τ a)) • weylKernel n κ (permArray e) := by
  convert weylKernel_borelMul _ (∏ τ, ∏ a, ∏ b, if · = ⟨τ, e τ a, e τ b⟩ then g τ b a else 1)
  erw [rowSubst_rowSubst]; congr
  simp +instances [funext_iff, ← ext_iff, reindex_equiv (e _), borelMul]; tauto
  simp [← prod_pow, Finsupp.prod_finsetProd_comm, ← and_assoc, ← Prod.ext_iff (y := (_, _))]
  congr!; aesop

include ι

omit [Fintype Φ] in
lemma rankAt_eq_succ τ : rankAt n' τ = rankAt n τ + 1 := by simp [← card_congr (ι _)]

end PolyRep

/-- The polynomial attached by the Gram matrix to the evaluation vector ev_y is the kernel x ↦
f(yᵀx), f the highest weight product of leading minors. -/
@[simp] lemma toPoly_weylEval : toPoly n κ (weylEval n κ y) = weylKernel n κ
  y := by simpa [map_weylKernel, toPoly, weylGram, ← eval_map, aeval_def, ← C_mul'] using
  (congr(mapAlgHom (aeval y) $(congr(∑ i, $(sum_coords_nablaBasis (coord_mem_of_coeff_mem
  (nablaFam ℤ ..).toAddSubgroup 0 rfl (by simp [mem_nabla, aeval_eq_eval₂Hom, ← coeff_map,
  sum_coords_nablaBasis (weylKernel_mem_nablaFam X), map_weylKernel, weylKernel_borelMul]) i)) •
  _).trans (sum_coords_nablaBasis (weylKernel_mem_nablaFam X)))))

@[simp] lemma map_toPoly : map φ (toPoly n κ ξ) = toPoly n κ (φ ∘ ξ) := by simp [toPoly, ← C_mul']

include h

lemma PolyRep.vecMul_schur_eq_iff {c x} : c ᵥ* schur κ z = x ↔ rowSubst z (nablaCombination κ c) =
  nablaCombination κ x * detPow R n (schurDetExp n n' κ) := (isRegular_detPow.2.comp
  nablaCombination_injective).eq_iff.symm.trans (by simp [h, vecMul_eq_sum, sum_mul]; rfl)

variable [IsDomain R] [CharZero R]

/-- Over a domain of characteristic zero, if the ranks fit κ (`FitsRanks`), the polynomial
`toPoly` of S_κ(z)ξ is x ↦ (fD)(zᵀx), where f is the polynomial of ξ and D = ∏_τ
det_τ^{d_τ} with d given by `schurDetExp`. -/
@[simp] lemma toPoly_schur z ξ : toPoly n' κ (schur κ z *ᵥ ξ) = rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n
  κ ξ * detPow R n (schurDetExp n n' κ)) := congr($((ext_weylEval (schurDetExp n n' κ) fun y _ k ↦
  (smul_right_inj k).1 (by
  simp [← map_smul, -map_mul, -detPow, schur_mulVec_weylEval h, weylKernel, mul_comm (z ..)]
  erw [← rowSubst_rowSubst, rowSubst_highestPoly]; congr
  simp [rowSubst_highestPoly, ← C_mul', ← prod_mul_distrib]; congr with τ
  rw [← prod_range_mul_prod_Ico _ (h _).1, schurDetExp, mul_left_comm, ← mul_pow, ← det_transpose,
    ← det_mul, (Ico ..).prod_eq_ite (rankAt n τ) (by simp_all [FitsRanks, lt_of_le_of_ne'])]
  simp [-det_mul, reindex_equiv (rowPos n τ).symm]; rfl) :
    toPoly .. ∘ₗ toLin' _ = (rowSubst fun τ ↦ (z τ)ᵀ).toLinearMap ∘ₗ .mulRight .. ∘ₗ _)) ξ)

omit h

/-- Over a domain of characteristic zero, the Fock pairing of the polynomial Σ_i (Gξ)_i b_i, G
the Gram matrix, with the basis element b_k equals the hook number times the coordinate ξ_k. -/
@[simp] lemma fockPairing_toPoly_nablaBasis k : fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) =
  hookNumber κ (rankAt n) * ξ k := by
  have H j := map_nablaBasis_eq_mul_weylEval (rowPos n) j (fockPairing R
    (weylKernel n κ (permArray (rowPos n)))) fun k τ a ↦ by
    have := fockPairing_rowSubst (fun _ ↦ diagonal (if mk _ · = ⟨τ, a⟩ then 2 else 1))
      (weylKernel n κ (permArray (rowPos n))) (nablaBasis R n κ j)
    simp_all [rowSubst_weylKernel_permArray, schur_diagonal, diagonal_apply]
    norm_cast at *; simp_all
  erw [fockPairing_rowSubst, rowSubst_rowSubst] at H
  simp [rowSubst, ← eq_symm_apply] at H
  exact congr($((ext_weylEval 0 fun y _ ↦ schur_squarePart_mulVec (rowPos n)
    y ▸ by simp [fockPairing_rowSubst, H, hookNumber, map_fockPairing, -eq_intCast, mul_left_comm] :
    (fockPairing _).flip _ ∘ₗ toPoly .. = algebraMap ℤ R _ • .proj k)) ξ)

@[simp] lemma fockPairing_toPoly_toPoly : fockPairing R (toPoly n κ ξ) (toPoly n κ η) =
  hookNumber κ (rankAt n) * ξ ⬝ᵥ
  weylGramOver *ᵥ η := by simp [← nablaCombination_weylGramOver_mulVec η, mul_rotate']

/-- The integer Gram matrix of the kernel f(yᵀx) in the basis of minor products is symmetric. -/
lemma weylGram_isSymm : (weylGram n κ).IsSymm := .ext fun i j ↦ by
  simpa using
    (fockPairing_comm ..).trans (fockPairing_toPoly_toPoly (Pi.single i 1) (Pi.single j (1 : ℤ)))

/-- Over a domain of characteristic zero, for square matrices g_τ, G·S_κ(g) = S_κ(gᵀ)ᵀ·G with G
the Gram matrix: the Schur matrices of g and gᵀ are adjoint for the bilinear form given by
G. -/
lemma weylGram_mul_schur : weylGramOver * schur κ g = (schur κ fun τ ↦ (g τ)ᵀ)ᵀ * weylGramOver :=
  .symm <| ext_iff_mulVec.2 (by simp [← mulVec_mulVec, mulVec_transpose,
  vecMul_schur_eq_iff, ↓nablaCombination_weylGramOver_mulVec, -Matrix.map])

lemma toPoly_injective : Injective (toPoly (R := R) n κ) :=
  .of_comp (f := (fockPairing R · ∘ nablaBasis R n κ)) fun _ ↦ by simp [funext_iff]

/-- The integer Gram matrix, viewed as a complex matrix, is positive definite. -/
lemma weylGram_posDef : (weylGramOver : Matrix (WeylIndexFam n κ) _ ℂ).PosDef :=
  .of_dotProduct_mulVec_pos (.ext (by simp [weylGram_isSymm.apply])) fun ξ h ↦ by
  simpa [-mul_sum] using fockPairing_star_self_pos ((map_ne_zero_iff _ toPoly_injective).2 h)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.GLn.Branching.BranchingVector
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Branching from GL(n+1) to GL(n) with multiplicity one (known result; see
Lib.GLn.Branching.Branching).

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Norm on Weyl's lattice, Zariski density of U(n), hook number clears denominators. Cartan
multiplication: integral, isometric, equivariant, split; submultiplicativity of norms. Denominator
of the branching vector bounded by the columns of height at least q. -/

open _root_.MvPolynomial _root_.GRHLean.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.NormedSpace _root_.ComplexStarModule _root_.GRHLean.Finset _root_.Finset

section

variable {Φ R} [CommRing R] [Fintype Φ] {n} [∀ τ : Φ, Fintype (n τ)] {κ} (ξ : WeylIndexFam n κ → ℂ)

/-- For a complex coordinate vector ξ, the real part of ξ* G ξ, where G is the integer Gram
matrix. -/
noncomputable def weylNormSq := (star ξ ⬝ᵥ (weylGram n κ).map (↑) *ᵥ ξ).re

@[simp] lemma weylNormSq_nonneg : 0 ≤ weylNormSq ξ :=
  weylGram_posDef.posSemidef.re_dotProduct_nonneg ξ

lemma weylNormSq_smul (t : ℂ) :
  weylNormSq (t • ξ) = ‖t‖ ^ 2 * weylNormSq ξ := by simp [weylNormSq, ← mul_assoc, mul_conj', sq]

@[simp] lemma weylNormSq_comp_smul {F} [FunLike F ℂ ℂ] [MulHomClass F ℂ ℂ] (σ : F) t :
  weylNormSq (σ ∘ (t • ξ)) = ‖σ t‖ ^ 2 * weylNormSq (σ ∘ ξ) := by convert weylNormSq_smul ..; aesop

namespace PolyRep

lemma analyticOnNhd_evalMat {P} : AnalyticOnNhd ℂ (@evalMat Φ ℂ _ n · P) ⊤ :=
  .eval_linearMap ⟨⟨_, by tauto⟩, by tauto⟩ P

lemma coe_weylNormSq : weylNormSq ξ = star ξ ⬝ᵥ weylGramOver *ᵥ ξ :=
  Complex.ext rfl (weylGram_posDef.posSemidef.dotProduct_mulVec_nonneg ξ).2

lemma star_weylEval y : star (weylEval n κ y) =
  weylEval n κ (star y : _ → ℂ) := by ext; simp [weylEval, map_eval]; rfl

/-- For bijections e_τ from the rows n_τ onto {0, …, |n_τ| − 1}, the evaluation vector at the
permutation array `permArray` of e has squared norm 1 for the Gram form `weylNormSq`. -/
lemma weylNormSq_weylEval_permArray (e : ∀ τ, n τ ≃ Fin (rankAt n τ)) : weylNormSq (weylEval n κ
  (permArray e)) = 1 := by simpa [weylNormSq, ↓star_weylEval, Pi.star_def,
  permArray] using! congr(re $(eval_weylKernel_permArray e))

open _root_.Kronecker _root_.SetLike
variable {Φ R : Type} [CommRing R] [Fintype Φ] {n : Φ → _} [∀ τ, Fintype (n τ)] {κ : _} {κ'}

attribute [scoped simp] vecMulVec_apply kronecker_mulVec_vec mul_vecMulVec vecMulVec_mul
  vecMul_transpose vec_dotProduct_vec star_vec vecMulVec_mulVec

attribute [local simp] weylKernel highestPoly tableauPoly mulVec_transpose

variable (R n κ κ') in noncomputable def comulMatrix := of fun (p, q) k ↦ (↑(Function.invFun
  (nablaCombination (κ + κ')) (nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q) k) : R)

end PolyRep

end

namespace PolyRep

attribute [-simp] zsmul_eq_mul

variable {Φ : Type} (R : Type) [CommRing R] [Fintype Φ] {n N : Φ → _} [∀ τ, Fintype (n τ)]
  [∀ τ, Fintype (N τ)] (ι : ∀ τ, n τ ⊕ Unit ≃ N τ) {γ κ' : Φ → ℕ → ℕ}

/-- The numbering of the rows N_τ by 0, …, |N_τ|−1 that gives the added row the number i_τ and
keeps the rows of n_τ in their fixed order. -/
noncomputable def newRowOrder (i : ∀ _, _) τ :=
  (((((finCongr (rankAt_eq_succ ι τ)).trans (finSuccEquiv'
  (i τ))).trans (rowPos ..).symm.optionCongr).trans (.optionEquivSumPUnit _)).trans (ι τ)).symm

/-- The product over τ and h < |N_τ| of the leading h×h minors to the power γ_τ(h) with the added
row first, and to the power κ_τ(h) with it last. -/
noncomputable def branchVector γ κ := weylKernel N γ (permArray (newRowOrder ι 0)) * weylKernel
  (R := R) N κ (permArray (newRowOrder ι ⊤))

end PolyRep

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.IntegralModel.NeatLevel
attribute [-instance] _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Marked triples, orbital counts, local embeddings, Hecke operators at split places, local
terms. Frames determine forms, automorphisms are similitudes, levels of large norm are neat. -/

noncomputable section

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Classical _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) (K : Subgroup (GL n (𝔸f E))) (ε : Prop) (y : GL n E) {ν : ℕ}
  (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type _) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

variable (n)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n] {d₀ : ℕ}
  [HasQuadSubfield d₀ E] (k : Type _) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

/-- The Hecke algebra: the subalgebra of elements ∑ a_g [g] of k[G] supported on GUPlus E n whose
function ∑ a_g 1_{gK} is left K-invariant. -/
def heckeAlgebra := (spanOn k (GUPlus E n) ⊓ fixedToEigen (levelGU n 𝔑) (.id _)
  (levelGU n 𝔑)).toSubalgebra ⟨Submodule.subset_span ⟨1, by simp, rfl⟩, by simp [fixedToEigen]⟩
  (by simp_all [fixedToEigen, -mem_levelSpace, spanOn.mul _ _ fun _ h _ ↦ mul_mem h])

end

variable {n 𝔑} (f : heckeAlgebra n ℂ 𝔑) (ω : _ → n → ℂ)

/-- For an element f = ∑ a_g [g] of the Hecke algebra of level 𝔑, the combination of cosets ∑
a_g [gK], K = K(𝔑): the function ∑ a_g 1_{gK}. -/
abbrev heckeCosetFn {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {n : Type}
    [Fintype.{0} n] {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) := cosetFn (levelGU n 𝔑) f.1

/-- On a GL_n(E)-orbit of triples, with chosen representative (xK, y, i): f(x⁻¹y⁻¹xK)·ω(P_y, i),
P_y the characteristic polynomial, if x satisfies `IsSignedFrame` at v₀ for J =
`eigenReflection` at Φ(v₀); else 0. -/
def countTerm (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) := let (q, y, μ) :=
    c.out
  ite (IsSignedFrame q.out (eigenReflection ε y μ))
    (heckeCosetFn f (γ y q.out) * ω y.1.charpoly μ) 0

open _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.Multiset _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.AddMonoidHom _root_.Rat _root_.RingHom _root_.Algebra _root_.Ideal.Algebra

attribute [local simp] map_smul' IsIntegrallyClosed.isIntegral_iff mul_smul trace_mul_cycle

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaModuli.ThetaTorus
attribute [-instance] _root_.GRHLean.CMLattice.isAppellHumbert_multiplier _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.G.mat_ofMat _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Projective embeddability passes to composites and to closed subschemes of finite
products. A positive Riemann form forces the signature condition on the hermitian form. Canonical
theta coordinates of PEL complex tori and their Heisenberg law. -/

noncomputable section

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory Fint _root_.Pi _root_.CategoryTheory.Pi _root_.ComplexOrder

/-- For a polarised period map for (g, ℓ) with matrix β: g is a frame for β, and Φ_{v₀}(β)·ℓ and
the Φ_w(β), w ≠ v₀, are positive definite (`IsSignedFrameFor`). -/
lemma PeriodMap.isSignedFrameFor {E} [Field E] [CMBase E] {V} [FinComplexSpace V] {D : PEL E}
    {g ℓ} (x : PeriodMap D g ℓ V) : IsSignedFrameFor g ℓ x.β := ⟨x.4, fun v ↦ by
  have key a b := x.5 (Pi.single v ∘ b) ▸ x.7 _ (Pi.single v ∘ a)
  simp +contextual [polarisationForm, Fintype.sum_eq_single v, ← zero_def, ← smul_def,
    -smul_eq_mul, -mul_ite] at key
  suffices _ from .of_dotProduct_mulVec_pos this fun u _ ↦ ⟨by
    simpa [riemannForm_swap, *, D.xi_im_pos_and_re_eq_zero] using x.8.1 (x.Q (Pi.single v ∘ u)) (by
    simp_all [funext_iff]), (this.im_star_dotProduct_mulVec_self u).symm⟩
  exact .ext fun i j ↦
    ext_inner_right ℝ fun c ↦ by simpa [-single_apply, ne_of_gt, D.xi_im_pos_and_re_eq_zero] using
    ((fun a b ↦ (key a b).symm.trans (.trans (by simpa [riemannForm_def, x.6] using (x.6
    (Complex.I • _) (Complex.I • _))) (key b a))) (Pi.single j 1) (Pi.single i c))⟩

open _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.Complex _root_.Function _root_.Pi.Function _root_.NumberField _root_.AddChar _root_.GRHLean.Set _root_.Set _root_.NumberField.Set _root_.GRHLean.thetaSpace _root_.GRHLean.IsAppellHumbert _root_.GRHLean.PEL
variable {E n} {v : Valuation ℂ NNReal} [Field E] [CMBase E] [Fintype.{0} n] (D : PEL E)

variable {D g ℓ y z V} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.T) {u S S'}

namespace PeriodMap

attribute [local simp] torsionLift periodPoint canonicalMultiplier RealComplexForm.riemannPhase
  thetaShift_apply map_add_eq_mul map_neg_eq_inv ne_of_gt
  Nat.mul_add_div map_nsmul_eq_pow add_mul toRealVectors_injective frameTorsionClass_surjective

attribute [local simp ←] fourierChar_eq_one

attribute [instance] isPosRiemann

instance isAppellHumbert_latticeOver_lagrangian : IsAppellHumbert (L :=
  x.latticeOver D.lagrangian) x.B x.multiplier := x.isAppellHumbert_of_le le_rfl

lemma dualLattice_le_latticeOver_top : x.B.dualLattice (L := x.latticeOver S) ≤ x.latticeOver ⊤ :=
  x.isAppellHumbert_periodLattice.exists_nsmul_mem_of_mem_dualLattice.rec fun _ ⟨a, b⟩ _ h ↦
  x.latticeOver_mono le_top
  ((x.nsmul_mem_latticeOver a).1 (b _ (h · <| x.latticeOver_mono bot_le ·)))

lemma dualLattice_periodLattice : x.B.dualLattice = x.latticeOver D.T :=
  inf_of_le_left x.dualLattice_le_latticeOver_top ▸ x.dualLattice_inf_latticeOver_top D.mem_T

instance discreteTopology_latticeOver_lagrangian : DiscreteTopology (x.latticeOver D.lagrangian) :=
  isFullRankLattice_dualLattice.1.of_subset
  (x.dualLattice_periodLattice ▸ x.latticeOver_mono D.lagrangian_le_T)

lemma sub_mem_periodLattice_iff : x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔
  frameTorsionClass g y = frameTorsionClass g z := by simp [← map_sub, ← sub_eq_zero]

lemma riemannPhase_rescaledBeta_eq (h : u ∈ x.latticeOver D.T) (t : x.periodPoint y ∈ x.latticeOver
  D.T) (k : frameTorsionClass g z = frameTorsionClass g y) : x.B.riemannPhase
  (x.intAction D.rescaledBeta u) (x.periodPoint y) =
  x.B.riemannPhase (x.periodPoint z) ((.card D.T / 2) • u) := by
  obtain := x.dualLattice_periodLattice.ge t _
    (x.intAction_mem_periodLattice D.β _ (x.card_nsmul_mem_periodLattice h)),
    x.dualLattice_periodLattice.ge h _ (x.sub_mem_periodLattice_iff.2 k)
  simp_all [rescaledBeta, riemannForm_swap (x.Q _), inv_mul_eq_one, -nsmul_eq_mul]

/-- For u in the lattice over T, the additive character t ↦ exp(2πi·e(β₁u, a_t)) of T, with e
the Riemann form of B and a_t the chosen lift of t. -/
def bicharacter (h : u ∈ x.latticeOver D.T) : AddChar D.T ℂ :=
  ⟨(x.B.riemannPhase (x.intAction D.rescaledBeta u) <| x.torsionLift ·), by simp [ratLift],
  fun s t ↦ by simp [riemannPhase_rescaledBeta_eq (z := ratLift g s + ratLift g t),
  riemannPhase_rescaledBeta_eq _ h _ rfl, add_mem, h]⟩

/-- A chosen non-zero theta function for B, the canonical multiplier of β₁ and the lattice over
the self-annihilating subgroup L, of which every such theta function is a complex multiple. -/
def exists_thetaSpace_lagrangian_le_span := Classical.indefiniteDescription _ (finrank_eq_one_iff'.1
    (by simpa [inf_of_le_left x.dualLattice_le_latticeOver_top ▸
  x.dualLattice_inf_latticeOver_top D.mem_lagrangian] using
  x.isAppellHumbert_latticeOver_lagrangian.finrank_sq_eq_relIndex.2.1))

/-- For t in T, the function θ_t on V: the normalised translate `normalizedShift`, by the chosen
lift a_t of t, of a chosen generator of the line in
`PeriodMap.exists_thetaSpace_lagrangian_le_span`. -/
def thetaCoord := normalizedShift x.B (x.intAction D.rescaledBeta) (x.torsionLift t)
  x.exists_thetaSpace_lagrangian_le_span

@[simp] lemma thetaCoord_mem_thetaSpace : x.thetaCoord t ∈ x.B.thetaSpace x.multiplier :=
  smul_mem _ _ (thetaShift_mem_of_dual (by simp [dualLattice_periodLattice])
  (x.exists_thetaSpace_lagrangian_le_span.1.2.imp id (· · <| x.latticeOver_mono bot_le ·)))

lemma thetaCoord_ne_zero : x.thetaCoord t ≠ 0 :=
  ne_of_apply_ne (x.B.thetaShift (-x.torsionLift t)) (by simp [thetaCoord, normalizedShift,
  x.isAppellHumbert_periodLattice.thetaShift_thetaShift, x.exists_thetaSpace_lagrangian_le_span.2])

attribute [irreducible] thetaCoord bicharacter

end PeriodMap
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaNormality.RiemannRelation
attribute [-instance] _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Normal generation of sections on abelian varieties, kept under good reduction.
Only degrees that are powers of one integer r are treated here, over a rank-one valuation ring of
the complex numbers. Powers of the sup-norm ball of theta functions are the balls, reduction keeps
the ranks, and no cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. They are stated here in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. The proof uses Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.

This file: Riemann's theta relation; largest theta constants; reduction cut out by level points. -/

open _root_.Complex _root_.GRHLean.Finite _root_.Finite _root_.GRHLean.LatticeForm _root_.GRHLean.Finset _root_.Finset Fint _root_.Function _root_.Module _root_.MvPolynomial _root_.NNReal _root_.NumberField
  _root_.GRHLean.PeriodMap _root_.Submodule _root_.GRHLean.thetaSpace

variable {V E k K : Type} [FinComplexSpace V] {v} [Field E] [CMBase E] {D : PEL E} {g ℓ} (x :
  ThetaTorus D g ℓ V) [Fintype K] (a : K → 𝓞 E) {μ μ' : K → D.T} {w t} (p : K → 𝓞 E × 𝓞 E)

namespace ThetaTorus

attribute [-simp] iInf_neg map_eq_zero map_smul nsmul_eq_mul

/-- The family of coefficient pairs, on two copies of the index set, made of (0, second entry of
k_l) on the first copy and of p_l on the second. -/
def doubledCoeffs (k : K → 𝓞 E × _) := Sum.elim (0, k · |>.2) p

/-- For pairs p_k = (a_k, b_k) in O_E, μ_k in T and w in V, the function z ↦ ∏_k θ_{μ_k}(a_k z +
b_k w) on V. -/
noncomputable def thetaProduct (μ : K → _) w z := ∏ k,
  x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)

attribute [local simp] thetaShift_apply exp_add exp_neg Ideal.Quotient.eq_zero_iff_mem map_eval
  PeriodMap.torsionLift bicharacter thetaCoord_ne_zero periodPoint
  PeriodMap.sub_mem_periodLattice_iff adjoint thetaProduct Valuation.pos_iff canonicalMultiplier
  div_eq_inv_mul mul_pow thetaNorm_pow thetaRanks

/-- The family of pairs in O_E consisting of (1, 0) twice, (c, 1), (1, −c̄), and (a_l, 0) for
every l. -/
noncomputable def _root_.GRHLean.paddingTuple bicharacter := @Sum.elim Bool _ _ (fun _ ↦ (1, 0))
    (Sum.elim (cond · (bicharacter, 1) (1, -star bicharacter)) (a ·, 0))
end ThetaTorus

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.ModelAlongArc
attribute [-instance] _root_.GRHLean.CMLattice.isAppellHumbert_multiplier _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Linear maps to the torsion module come from finite-adelic matrices. Objects modelled on
theta tori: uniformisation, torsion points, Weil pairing, multiplier. Isogenies of modelled PEL
abelian varieties correspond to rational matrices. Analytic families of period maps; theta
coordinates vary holomorphically after scaling. Uniformisation of the generic fibre extends over a
valuation ring by properness. -/

open _root_.GRHLean.Set _root_.Set _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.GRHLean.LinearMap _root_.LinearMap _root_.Submodule _root_.GRHLean.LineBundle _root_.AlgebraicGeometry
  _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.AddChar _root_.IsIntegrallyClosed _root_.CategoryTheory.Category _root_.Function _root_.GRHLean.ValuativeArc
variable {E n} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

variable {E : _} [Field E] [CMBase E] {D : PEL E} {Z τ} {X :
  ThetaFamily D Z τ} {O} [CommRing O] [ValuativeArc O] (y
  : ThetaObject X (Spec ⟨O⟩)) {g ℓ V} [FinComplexSpace V] (Y : PeriodMap D g ℓ V)

/-- A model of y on (g, ℓ): a polarised period map and an O_E-linear uniformisation with the
period lattice as kernel, giving theta coordinates and the level points; O_E → ℂ is Φ_{v₀}. -/
structure ThetaObject.TorusModel where
  baseHom_eq c : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val
  uniformisation : Uniformisation y.groupScheme V
  (χ θ) hasThetaCoords :
    HasThetaCoords uniformisation.L (atGeneric uniformisation.expMap) y.lineBundle Y.B χ θ
  equivariant (c : 𝓞 E) w : uniformisation.expMap (Y.Q (cmEmbedding c.val • w)) =
    c • uniformisation.expMap (Y.Q w)
  level_eq l : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)
  lattice_eq : uniformisation.L = Y.periodLattice

namespace ThetaObject.TorusModel

variable {y Y} (m : y.TorusModel Y)

/-- The map π of a model m, from (E ⊗ ℝ)ⁿ to the sections of A over O: the period map Q followed
by the uniformisation. -/
noncomputable def π w := m.uniformisation.expMap (Y.Q w)

attribute [local simp] PeriodMap.intAction riemannForm_pullForm polarisationForm star_mulVec
  dotProduct_mulVec π ext_iff₂

end ThetaObject.TorusModel

/-- A family of theta tori with fixed frame g over a domain U in ℂ^(n−1): periods analytic, with
differential injective modulo ℂ-linear maps; β and B(Q·, ·) constant; Re B positive
definite. -/
structure AnalyticFamily (D : PEL E) where
  U : TopologicalSpace.Opens (BallBase D.Index)
  isConnected : _root_.IsConnected U.1
  (frame) reflection : _ → _
  torus b : ThetaTorus D frame (reflection b) (BallFibre E D.Index)
  analyticAt : ∀ b₀ ∈ U, ∀ w, AnalyticAt ℂ (torus · |>.Q w) b₀
  eq_zero_of_linear : ∀ b ∈ U, ∀ v, let d y := fderiv ℂ (torus · |>.Q ((torus b).Q.symm y)) b v
    (∀ y, d (Complex.I • y) = Complex.I • d y) → v = 0
  form_const b' b : (torus b).β = (torus b').β ∧ ∀ w, (torus b).B ((torus b).Q w) =
    (torus b').B ((torus b').Q w)
  re_pos b : ∀ u ≠ 0, 0 < ((torus b).B u u).re

attribute [local fun_prop] ContinuousLinearMap.analyticAt analyticAt_fst analyticAt_snd

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.FiniteHeisenberg
attribute [-instance] _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite adelic Heisenberg group, self-dual lattice, additive character, semicharacter and
vacuum. -/

noncomputable section

namespace stdLattice

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.AddChar _root_.Circle _root_.GRHLean.WeilData
variable (E ι : Type _) [Field E] [CMType E] [WeilData E] [Fintype ι]

variable {E ι}

/-- The integer c₀ of the Weil data (c₀ + c̄₀ = 1), viewed as a finite adele of E. -/
def traceOneAdele : 𝔸f E := (WeilData.traceOne : E)

end stdLattice
end

end GRHLean
end


