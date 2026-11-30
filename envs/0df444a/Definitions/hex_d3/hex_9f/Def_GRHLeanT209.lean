-- Prove2me | Definitions.hex_d3.hex_9f.Def_GRHLeanT209
-- name    : GRHLeanT209
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T21:32:06.710768+00:00
-- url     : https://prove2.me/theorems/d39f5222-1792-5045-993a-42c66754c11b
-- title:
--   Definitions bundle GRHLeanT209 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 1 declaration of that development: 1 theorem.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Shimura.ThetaModuli.FamilyFromPoints`.
--
--   **Imports.** It imports the bundles `GRHLeanT149`, `GRHLeanT168` and `GRHLeanT186` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHLeanT283`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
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
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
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
import Mathlib.AlgebraicGeometry.Fiber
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
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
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
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
import Mathlib.Analysis.Complex.Schwarz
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Basic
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
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.AsymptoticCone
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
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
import Definitions.hex_c4.hex_71.Def_GRHLeanT149
import Definitions.hex_c8.hex_04.Def_GRHLeanT168
import Definitions.hex_7c.hex_88.Def_GRHLeanT186

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaModuli.FamilyFromPoints
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instInnerProductSpaceComplexForm _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.instNormedAddCommGroupForm _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.Space.peterssonCore _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousSMulGForall𝔸 _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isVacuum_vacuumFn _root_.GRHLean.not_isUnit_p _root_.GRHLean.stdLattice.isVacuum_finVac _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.G.mat_ofMat _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHermitianAction.map_divLattice_mem _root_.GRHLean.IsHermitianAction.multiplier _root_.GRHLean.IsHermitianAction.normShift _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.Space.height_pos _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.action_isInvertible _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.artinMap_locIdele _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.detOn_apply _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.entryMask _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.expU_zero _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.latticeMeasure_stdLattice _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_eq_mat_mulVec _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.stdLattice.norm_psi₀ _root_.GRHLean.stdLattice.star_mulVec_dot_mulVec _root_.GRHLean.stdLattice.traceOneAdele_add_star _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Closure of theta points is an abelian scheme with action and theta structure. -/


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField
  _root_.GRHLean.ThetaObject _root_.CategoryTheory.Obj _root_.GRHLean.LineBundle _root_.GRHLean.PointFn _root_.GRHLean.AddObj _root_.AlgebraicGeometry.Scheme _root_.GRHLean.ThetaTorus _root_.GRHLean.PeriodMap _root_.CategoryTheory.Category _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec
  _root_.IsLocalRing Fint
attribute [local simp] pullback.lift_fst pullback.lift_snd IsHomogCoords.pull_iff paddingTuple
  doubledCoeffs thetaProduct pull_pi coordSection
  landsIn_iInf AddChar.map_add_eq_mul Finset.prod_ne_zero_iff Int.cast_smul_eq_zsmul funext_iff
attribute [-simp] map_smul
variable {V ι κ : Type} [FinComplexSpace V] {S} [IsReduced S] [IsLocallyNoetherian S] [Finite ι]
  {η : κ → _} (j : ι → κ) (hη : @IsDenseFamily ι S (η <| j ·))

include hη

unseal ThetaObject.groupScheme ThetaObject.toFamily in
/-- Let S be reduced, locally Noetherian, embedded over R (Spec R → Spec O_E mono, β̄ − β and
|T| units) by systems c lifting level coordinates of theta tori x_k at points η_k over
Φ_{v₀}, finitely many dense. Under cl (`IsCutOutAt`) and cv, S carries a family
modelled on x_k at η_k.

Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). -/
theorem exists_thetaFamily_of_points {E} [Field E] [CMBase E] {D : PEL E} {R} {π : S ⟶ Spec R}
  {φ : 𝓞 E →+* R} (hd : Mono (specMap φ)) (ho : ∀ i c, (preimage (η i ≫ π ≫ specMap φ)).hom c = Φ v₀
  c.val) {g ℓ : κ → _} {c : D.levelTorsion → LineBundle S D.T} {x : ∀ k, ThetaTorus D (g k) (ℓ k) V}
  (hc : ∀ ω, (c ω).IsLinearSystem) [Fintype D.levelTorsion] (hπ : (pi c).IsProjEmbedding π) (hx :
  ∀ i ω, (c ω).IsHomogCoords (η i) ((x i).thetaCoord · ((x i).torsionLift ω))) (hβ :
  IsUnit (φ (star D.β - D.β))) (hT : IsUnit (Nat.card D.T : R)) (cl : AllSpecializeTo S fun t ↦ ∃ 𝔭,
  IsCutOutAt D.r D.i (thetaRanks D.T D.r) c t 𝔭) (cv : ∀ t s, ∃ o, ∀ (l : D.T) k, l + k ∈ [o, -o,
  s - o] → t ∈ (c ⟨l, D.T_le_levelTorsion l.2⟩).opens k) : ∃ X : ThetaFamily D S (π ≫ specMap φ),
  ∀ i, ∃ m : TorusModel (X := X) (η i) (x i).toPeriodMap, m.θ = fun μ v ↦ (x i).thetaCoord v μ := by
  have u := @Valuation.one_apply_le_one ℂ NNReal
  have ⟨A, N, e, hN@⟨hn, _, _⟩, _, hl, he, red, s₁⟩ := exists_flat_closure j hη hc
    (Nat.le_of_lt D.three_le_r) D.degree_spec.1 (x · |>.thetaCoord_vector_ne_zero)
    (fun i ↦ have k z : IsIntegralCoords _ fun _ ↦ ⟨_, u _⟩ := ⟨1, by
                                simpa using (x i).thetaCoord_vector_ne_zero z⟩
    (x i).isCutOutAt_reduction (φ :=
      algebraMap ..) (by tauto) (x i).hasGoodReduction_trivial k (fun _ ↦ k _) (hx i)) cl
  have s₀ : IsSeparatingFamily fun i ↦ (toUnit (Over.mk (η i))).1 := ⟨‹_›, hη.of_comp⟩
  obtain ⟨s₂, ⟨a, hA, h₁⟩, b, -, h₂⟩ := s₁.prod hη s₁.1 (he ·.1), D.exists_padding
  choose σ hσ hσ' using (s₀.exists_map_of_coords (hW := hc ·) hN (hx · _) (hl · _))
  -- Riemann's relation has regular coefficients where suitable theta constants are units
  have H (a : Fin (D.r - 3) → 𝓞 E) (c : 𝓞 E) (h : star c * c + 3 + ∑ l, star (a l) * a l = D.r)
    (ψ := fun c : _ × _ ↦ ite (c.1 = 1) (fst ..) (ite (c.2 = 1) (snd ..) (toUnit _ ≫ σ 0))) (b := by
    simp +zetaDelta [← comp_left, -lift_left, hσ, hl, hA]) :=
    let P b := paddingTuple (cond b a 1) (cond b c 0)
    have q b :
      IsRiemannTuple (P b) D := by cases b <;> simp [IsRiemannTuple, P, D.three_le_r, ← h] <;> ring
    (exists_isLinearSystem (fun b a ↦
      ((x a.1.1).thetaProduct (doubledCoeffs (P b) (P !b)) · a.1.2 a.2)) s₂ (.pi fun l ↦ hn.pull
    (ψ (doubledCoeffs (P false) (P true) l)).1) (forall_imp (fun _ ↦ .pi) b) fun b μ s ↦
    let y := ∑ l, star (P b l).1 • μ (.inr l) - ∑ l, star (P (!b) (.inr l)).1 • μ (.inl (.inr l))
    (cv _ y).elim fun o a ↦ let ν := Sum.elim (cond · (y - o) o) (μ ∘ .inl ∘ .inr)
      ⟨_, by exact ⟨⟨a 0 _ (by simp), a 0 _ (by simp)⟩, ⟨⟩⟩, fun q ↦ Sum.elim (μ ∘ .inr - (·.1 • q)
        ∘ P b) (ν + (·.1 • q) ∘ P !b), _, ((((hc 0).mul (hc 0)).1 (o, y - o) (μ (.inl (.inl true)),
    μ (.inl (.inl false)))).1.mul (isRegularOn_ofSection ((hT.map (toSpecΓ R ≫
        π.appTop).hom).unit⁻¹.1 * ↑(D.rTorsion.relIndex D.T).sqrt))).pull (A ⊗ A).hom, fun ⟨⟨i, u⟩,
        v⟩ U ↦ by simp [ofSection_eq, hx .., by simpa [hx ..] using U, P, ν, ↓Over.w, mul_assoc,
        ← by simpa [P, ν, mul_assoc] using (x i).riemann_relation (w := u) (q b) rfl (q !b) (μ :=
        μ ∘ .inr) (μ' := ν) (by simp [ν, y, P]) v, mul_left_comm ((x i).thetaCoord o 0)⁻¹]⟩).elim
      fun _ H ↦ (s₂.exists_map_of_coords H.1 (isProjEmbedding_pi _ (fun _ ↦ hN) (Pi.hom_ext _ _))
      H.2.1 fun z ↦ .pi (t := (Pi.lift fun k ↦ e _ _).1) fun k ↦ by
      simpa [← comp_left] using hl _ _).imp fun _ k ↦ And.intro (k.1 ⟨⟨·, ·⟩, ·⟩) (k.2 ▸ H.2.2)
  obtain ⟨g, hg, -⟩ := H a (-1) (by simp [← h₁])
  let μ k := g ≫ Pi.π _ (.inr (.inr k))
  choose f q using (Submodule.mem_span (x := ·) |>.1 (hA.ge ⟨⟩) (AddSubgroup.ofSub {d | ∃ f, ∀ i a,
    e i a ≫ f = e i ((x i).intAction d a)} ⟨1, 𝟙 _, by simp⟩ fun _ ⟨f, h⟩ _ ⟨k, l⟩ ↦ ⟨lift k f ≫ μ
    (.inl true), by simp [*, μ, ← assoc, neg_add_eq_sub, sub_eq_add_neg]⟩).toIntSubmodule
    fun | _, ⟨l, rfl⟩ => ⟨lift (𝟙 A) (𝟙 A) ≫ μ (.inr l), by simp [μ, hg, ← assoc]⟩)
  obtain ⟨_, _, e, rfl, hA⟩ := exists_isAbelianScheme j hη he s₁ red
    q (μ (.inl false)) (σ 0) (by simp [μ, hg, ← assoc]) (by simp [hσ])
  let ψ (c : 𝓞 E × 𝓞 E) := c.1 • fst A A + c.2 • snd A A
  have G i l h := by simpa using (OverMorphism.ext (hN.eq_of_isHomogCoords (by simp)
    (funext ((x i).thetaCoord_mem_thetaSpace · |>.2 l h 0) ▸ hl i _)
    ((hl i 0).smul (by simp [(x i).isAppellHumbert_periodLattice.ne_zero h]))) :)
  have w : D.HasClassLaws N.picClass := by
    simp_rw [PEL.HasClassLaws, Pic.ParallelogramLaw, ← forall_and]
    intro T y z
    have w {c a} h (y z : T ⟶ A) := (H a c h ψ).elim fun g k ↦ by
      simpa -implicitDefEqProofs [ψ, fun l ↦ (s₂.hom_ext (by simp [*, ← assoc]) : g ≫ Pi.π _ l =
        ψ (doubledCoeffs (paddingTuple a c) (paddingTuple 1 0)
        l)), -lift_left, ← pull_comp, ← comp_left] using (congr($(k.2).pull (lift y z).1))
    have := congr(($(w h₁ z 0) - $(@w (-1) a (by simp [← h₁]) z y), $(w h₂ y 0) - $(w h₂ y z),
      $(w h₂ z 0) - $(@w (-star D.β) b (by simp [← h₂, mul_comm]) z z),
      $(w h₁ y 0) - $(w h₁ y (star D.β • z))))
    simp [Pic.pairing, Pic.atPoint, sub_smul,
      D.star_beta] at this ⊢; clear * - this; grind [sub_eq_add_neg]
  have hp i := isGroupBaseChange_counit (A := A) (η i)
  let L i : (.mk (η i) ⟶ A) →ₗ[𝓞 E] _ := ((hp i).pointEquiv (T := 𝟙_ _)).symm.1
  have H i u : (L i u).1 = (lift u (𝟙 _)).1 :=
    pullback.hom_ext (by simpa using! (hp i).1.lift_fst ..) (by simpa using! (L i u).w)
  have U i d h := by refine ((x i).exists_uniformisation_of_dense d h (hN.of_isPullback (hp i).1) ?_
    (.comp (L i) (e i)) ?_ ?_ ?_) <;> simp +contextual [Pic.ParallelogramLaw,
    w.1 _, ↓(hp _).atPoint_picClass_pull, H, hl, G]; apply he
  have dim := smoothOfRelativeDimension_of_fibres s₁.2 (U ·.1 · · |>.choose_spec.2.2.2)
  choose u t using (U · (abelianDim E D.Index) (by simp; infer_instance))
  let ς :
    D.levelTorsion →ₗ[𝓞 E] _ := by use! σ <;> exact fun a b ↦ s₀.hom_ext fun i ↦ sub_eq_zero.1 (by
              simp [hσ, hA, PeriodMap.torsionLift, intAction, ← toRealVectors_smul, ← map_add,
                ← map_sub]; exact G i _ ⟨_, by simp, rfl⟩)
  refine ⟨{
    A := A, N := N, class_laws := w, relative_dim := dim, embeds := hN, η := ς
    theta_law t T _ _ q h := by
      as_aux_lemma =>
        have L i l k := by simpa [thetaShift_apply, ← eq_inv_mul_iff_mul_eq₀,
          ← PeriodMap.torsionLift.eq_1]
          using ((x i).thetaShift_thetaCoord (s := l) (frameTorsionClass_ratLift _) k)
        choose W r hr hW v using fun l m ↦ ((cv _ m).elim fun o H ↦ ⟨_, _, (((hc _).mul (hc 0)).1
          (-o - l, m - o) (m - o - l, -o)).1, landsIn_iff_mem.2 ⟨H l _ (by simp), H 0 _
          (by simp)⟩, by simp +contextual [hx .., sub_eq_add_neg, field, zero_add (_ : V) ▸ L ..]⟩ :
          ∃ W r, IsRegularOn r W ∧ LandsIn t W ∧ ∀ i, LandsIn (η i) W → r _ (η i) =
          (x i).bicharacter (torsionLift_mem ..) m)
        have F f g (h := by simp +contextual [v, bicharacter_neg_eq_swap]) (a : IsRegularOn f _ ∧
          IsRegularOn g (iInf W.uncurry) :=
          by simp +contextual [IsRegularOn, hr _ _ _]) := a.elim s₀.pointFn_ext h _ t (by simp [hW])
        refine ⟨fun s ↦ ⟨(r s · _ t), F _ 1, fun _ _ ↦ F _ (_ * _)⟩, fun s u ↦ F .., fun u s ↦
          exists_isSectionLift_coordSection _ _ fun l m B y a b ↦ ⟨⟨u.1 • l - s, by simp [N.5,
          landsIn_preimage.1 a, ↓H0_smul, smul_smul, AddChar.val_isUnit, IsUnit.map,
          -AddChar.coe_mk]⟩, fun j ↦ ?_⟩, fun s h ↦ H0_ext fun _ _ _ _ a ↦ s₁.pointFn_ext
          (hn.1 ..).1 (hn.1 ..).1 (by simp +contextual [hl .., thetaCoord_eq_of_mem_lagrangian _ s
          h]) _ _ a, by simpa using hT.map (preimage (t ≫ π)).hom,
          fun s h ↦ by simpa using! F (∑ l : D.lagrangian.addSubgroupOf D.T, r s l ^ 2) 0 (by
          simp +contextual [v]; exact fun i _ ↦ (((x i).bicharacter _ ^ 2).compAddMonoidHom
          (AddSubgroup.subtype _)).sum_eq_zero_iff_ne_zero.2
            (h ∘ (x i).mem_lagrangian_of_bicharacter_sq s ∘ DFunLike.congr_fun))⟩
        let f := translation (σ ⟨s, D.T_le_levelTorsion s.2⟩)
        have w := by simpa [f, ← h.translation_comp] using h.smul_id_comp u.1 =≫ f.1
        have R m := ((hr s m).pull A.hom).mul (hn.1 l (u.1 • (s + m))).1
        choose _ H using (x · |>.exists_thetaCoord_sign_smul u)
        simpa [↓H0_smul, ← hr _ _ _, hW, f, ← w, -comp_add] using! s₁.pointFn_ext ((R j).mono
          inf_le_left) (((R m).mul ((hn.1 ..).1.pull ((u.1 • 𝟙 A) ≫ f).1)).mono inf_le_right) (by
          simp +contextual [v, hl .., L, H, ← comp_left, field, f, hσ, ← map_zsmul, ← map_add])
          _ (y ≫ q.1) (by simp [f, ← w, LandsIn.comp, hW, -comp_add]; tauto)
    signature b _ s _ := Spec_stalkClosedPointTo_fromSpecStalk
      s ▸ by as_aux_lemma => simpa using (exists_isLieChart dim _).imp fun V ⟨z, m, J⟩ ↦ ⟨z, _,
      J rfl, .of_points (stalk_eq_zero_of_dense hη) (fun ⟨i, _, E⟩ ↦ (x (j i)).4.elim fun ε he ↦
      ((u _).hasSignature_iff (F := (x (j i)).intAction) (by simp
      [t, ← hA]) (J E) (hp _) (x (j i)).isPeriodMap.finrank_eq_abelianDim).2 (by
      use ε.symm ((1, 0), 0), ?_, ?_, Φ v₀ (star D.β.val - D.β) • .fst .. ∘ₗ .fst .. ∘ₗ ε.1 <;>
        simp +contextual [by simpa [← E] using ho (j i), ← ε.injective.eq_iff, D.emb_beta_eq_of_ne,
        fun a z ↦ by simpa using congr($(he a) (ε z)), Prod.ext_iff, sub_mul, map_smul])) _
      (.map _ (by simpa [← assoc] using hβ.map (preimage
        (S.fromSpecStalk (s (closedPoint _)) ≫ π)).hom))⟩
    eq_of_list_eq _ _ h b := hπ.ext (by simpa [← hσ'] using! congr(pi $(funext b))) (hd.1 _ _ h) },
    fun i ↦ ⟨⟨ho i, _, _, _, (t i).1, fun c w ↦ by simpa [*, intAction] using! ((L i).map_smul
    c (e i ((x i).Q w))), (by simpa [t] using! congr(L i $(hσ · i))), (t i).2.2.1⟩, rfl⟩⟩

end GRHLean
end


