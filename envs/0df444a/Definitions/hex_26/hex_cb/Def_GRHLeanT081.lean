-- Prove2me | Definitions.hex_26.hex_cb.Def_GRHLeanT081
-- name    : GRHLeanT081
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:53:41.361707+00:00
-- url     : https://prove2.me/theorems/26cb44dd-62ef-58f0-9955-c78e51702dc5
-- title:
--   Definitions bundle GRHLeanT081 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 14 declarations of that development: 1 definition, 1 instance and 12 theorems. The definitions and types are `GRHLean.pdQuotientMk`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.LocalDuality.RealPlaceSymbols`, `Lib.ClassField.Places.DecompositionLocal`, `Lib.PadicComparison.Crystalline.CrystallineTests`, `Lib.PadicHodge.PeriodRings.AmaxStructure`, `Lib.Shimura.CongruenceRelation.KernelReduction`, `Lib.Shimura.Uniformisation.ThetaCoords`.
--
--   **Imports.** It imports the bundles `GRHLeanT062`, `GRHLeanT063`, `GRHLeanT064`, `GRHLeanT070` and `GRHLeanT071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT099`, `GRHLeanT100`, `GRHLeanT108`, `GRHLeanT111` and `GRHLeanT116`; the proof of `GRHLean.DiscreteModule.local_duality_card_dvd`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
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
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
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
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SModEq.Basic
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
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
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
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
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
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_59.hex_53.Def_GRHLeanT062
import Definitions.hex_46.hex_3a.Def_GRHLeanT063
import Definitions.hex_e8.hex_31.Def_GRHLeanT064
import Definitions.hex_b4.hex_e0.Def_GRHLeanT070
import Definitions.hex_60.hex_e5.Def_GRHLeanT071

section
-- module Solutions.GRHLean.Lib.ClassField.Places.DecompositionLocal
attribute [-instance] _root_.GRHLean.FrobGal.galAct _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.actAmax _root_.GRHLean.actBPlus _root_.GRHLean.actOFlat _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureLocFieldVolume _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.mulActionSubgroupSelf _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplit _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.evalAt_locGL _root_.GRHLean.evalAt_locGL_of_ne _root_.GRHLean.finIdeleAbs_locIdele _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec _root_.GRHLean.volume_LocInt
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Places from p-adic embeddings; decomposition group is Galois group of the completion.
Decomposition field is local; normalised valuation; index equals e·f in towers. -/

open _root_.Valued _root_.Valuation _root_.MulSemiringAction _root_.Classical _root_.Fact

variable {K} [Field K] [EmbeddedNumberField K] (v : FinPlace K) (p) [f : Fact (Nat.Prime p)] (Γ)
  [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] (A : ClosurePlace)
  [a : Algebra (LocField v) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p)

variable {v p A}

variable {G R M} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M] (c : ∀ g k, x (g * k) = x g + a g • x k)
include c

omit c

namespace IsPlaceOver

open _root_.NumberField _root_.Pointwise _root_.Rat _root_.Units _root_.NumberField.Units _root_.GRHLean.DiscreteUnits _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHLean.WithZero _root_.WithZero _root_.IsLocalRing _root_.RingHom _root_.Valuation
variable (Γ : _) {K :
  _} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K] [MulSemiringAction Γ Ω]
  [IsProGalois Γ K Ω] {A : ClosurePlace} {v : FinPlace K} (h : IsPlaceOver A v)
include h

/-- Let A lie over v and F be the fixed field of its decomposition group D. Then D is the
absolute Galois group of the henselian local field F, whose residue field has N v elements,
and uniformisers of K at v remain uniformisers in F. -/
lemma decompGroup_spec : IsLocalGalois (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A ∧
  residueCard (fixedFieldOf (decompGroup Γ A)) A = v.q ∧ ∀ {π : Kˣ}, IsUniformiser A π.1 →
  IsUniformiser A (π.map (algebraMap K (fixedFieldOf (decompGroup Γ A))).1).1 := by
  let ⟨p, _, _, j, ⟨F⟩⟩ := h.exists_isCompletionEmb Γ
  let φ := comp F.ringEquivFixedPoints.symm.toRingHom (j.restrict (fixedFieldOf (decompGroup Γ A)) _
    fun _ e ↦ (by simp [← F.4, e ·]))
  have c x : φ (Algebra.cast x) = _ := RingHom.injective _ (.trans (by aesop) (F.map_algebraMap x))
  obtain ⟨O⟩ := (by ext; simpa [← F.comap_eq, φ] using! congr(φ _ ∈ $F.valRingBelow_eq) :
    valRingBelow _ A =
    (Valued.v.comap φ).valuationSubring), (⟨(v.valuation_exists_uniformizer K).imp'
    Algebra.cast (by simp_all [v_algebraMap_eq_valuation])⟩ : (Valued.v.comap φ).IsNontrivial)
  have s : ((residue _).comp (φ.restrict _ _ O.le) ·).Surjective := (algebraMap_ResField_surjective
    v).forall.2 (⟨⟨_, algebraMap_ringOfIntegers_mem _ ·⟩, congr(residue _ ⟨$(c _), _⟩)⟩)
  have q := ker_eq_maximalIdeal _ s ▸ (quotientKerEquivOfSurjective s).1
  use ⟨(·.2), O ▸ inferInstance, .of_equiv _ q.symm⟩, card_ResField v ▸ Nat.card_congr
    q, by simp; grind [isUniformiser_iff_of_isEquiv ((isEquiv_iff_valuationSubring ..).2 O),
    v_algebraMap_eq_valuation, comap_apply, isUniformiser_iff]

lemma exists_uniformiser : ∃ π : Kˣ, v.valuation K π = exp (-1) ∧ IsUniformiser A (π.map (algebraMap
  K (fixedFieldOf (decompGroup Γ A))).1).1 := have ⟨π, e⟩ := v.valuation_exists_uniformizer K
  ⟨mk0 π (by grind [exp_pos]), e, (h.decompGroup_spec Γ).2.2 (h.isUniformiser_iff.2 e)⟩

lemma exists_isFrob : ∃ φ : Γ, IsFrob A v.q φ :=
  (h.decompGroup_spec Γ).rec fun L e ↦ L.frobenius_spec.1.rec (⟨·, e.1 ▸ ·⟩)

end IsPlaceOver

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.LocalDuality.RealPlaceSymbols
attribute [-instance] _root_.GRHLean.FrobGal.galAct _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.actAmax _root_.GRHLean.actBPlus _root_.GRHLean.actOFlat _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles
(known result; see Lib.ClassField.LocalDuality.CrystallineDuality).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

This file: Invariant map Br(k) ≅ Q/Z of a henselian local field and its functoriality. Number of
Kummer cocycles; finiteness of local 1-cocycles of finite modules. The local Artin map sends
uniformisers to geometric Frobenius elements. Order bound for orthogonal cocycle groups, the
inequality for local Tate duality. Complex conjugations; symbol of a totally positive element dies
keeping real places real. -/

namespace IsLocalGalois

open _root_.Function _root_.GRHLean.DiscreteModule _root_.GRHLean.Subgroup _root_.Subgroup _root_.GRHLean.QZChar _root_.QuotientGroup _root_.GRHLean.QZ _root_.Classical _root_.GRHLean.DiscreteUnits _root_.AddMonoidHom
variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] (V : OpenSubgroup Γ) {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

attribute [-simp] map_smul

/-- For a local field k, the map c = `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is injective, and
the symbol (χ, w) equals n·c(χ(φ)) for unramified χ, any Frobenius φ and any Γ-invariant w
of order n. -/
lemma isClassOfInv_classOfInv : IsClassOfInv Γ k A (classOfInv Γ k A) := epsilon_spec (by
  have hp := L.exists_isUniformiser.choose_spec.ordRat_eq_one L; set p := ofBase (K := k) Γ Ω _
  choose c hc hu using existsUnique_unramified_char L.frobenius_spec.1.choose_spec
  have d {χ} (u : inertiaGroup Γ A ≤ QZChar.ker χ) w (n : ℤ) (e : ordRat k A w.1 = n) h :
    ↑(ker χ).index ∣ n := (((cyclicClass_spec χ).2 w).1 h).elim fun y h ↦
    (exists_ordRat_eq_intCast (y.2 ⟨·, u ·⟩)).imp fun j hj ↦ by qify; erw [← e, ← h, corestrictH0,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_card_nsmul (b := ↑j)] <;> simp [index,
    Fintype.card_eq_nat_card, ← hj, eq_iff, ↓L.ordRat_eq_zero, decompGroup.val_smul, L.4]
  use ((cyclicClass _).flip p).comp (.mk' c fun a b ↦ (hu _ _ (by simp_all)).symm),
    .of_ker _ fun r h ↦ (hc r).2 ▸ (index_eq_one.1 (Nat.dvd_one.1
    (mod_cast d (hc r).1 p 1 hp h))).ge ⟨⟩, fun χ u φ f w n hn ↦ ?_
  have s w := ((ofBase_bijective Γ).2 w).choose_spec ▸ ((cyclicClass_spec χ).1 _).2 ⟨_, rfl⟩
  obtain ⟨j, e⟩ :=
    mem_zmultiples_of_resH2_eq_zero _ (s p) (fun n _ ↦ by zify; simp [d u (n • p), *]) (s w)
  simp [← hu (χ.1 φ) χ ⟨u, (toHom χ).eq_iff.2 (u _ (f.inv_mul (choose_spec _)))⟩, ← e,
    ← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul]
  grw [addOrderOf_dvd_of_nsmul_eq_zero (index_smul_eq_zero_of_resH2 _ (s p)),
    d u (j • p - w)] <;> simp [*])

/-- Let k, k' be local, j : Ω → Ω' equivariant along φ : Γ' → Γ, j⁻¹A' = A, q' = q^f, and ord w
= 1, ord' j(w) = e for a Γ-fixed w. Then (φ, j) sends the class in H²(Γ, Ω^×) of invariant r
to that of invariant ef·r. -/
lemma pairMapH2_classOfInv {Γ' k' Ω' : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k'] [Field Ω']
  [Algebra k' Ω'] [MulSemiringAction Γ' Ω'] {A'} [L' : IsLocalGalois Γ' k' A'] (φ : Γ' →ₜ* Γ) (j :
  Ω →+* Ω') (hA : A'.comap j = A) (H : ∀ g x, j (φ g • x) = g • j x) {e f : ℕ} {w :
  (unitsModule Γ).H0} (he : ordRat k A w = 1 ∧ ordRat k' A' ((Units.map j).toAdditive w.1) =
  e) (hf : residueCard k' A' = residueCard k A ^ f) r : (pairMapH2 φ (Units.map
  j).toAdditive.toIntLinearMap) (classOfInv Γ k A r) = classOfInv _ k' A' ((e * f) • r) := by
  obtain ⟨rfl, ⟨_, s⟩, _, t⟩ := hA, L.frobenius_spec.1, L'.frobenius_spec.1
  obtain ⟨χ, ⟨⟨c, rfl⟩⟩⟩ := existsUnique_unramified_char s r
  rw [mul_smul, map_nsmul, ← (isClassOfInv_classOfInv.2 _ c _ s _ 1 he.1).trans (one_zsmul _)]
  convert! isClassOfInv_classOfInv.2 (comap φ χ) (fun _ ↦ c _ ∘ .map H) _ t ⟨_, _⟩ e he.2
  exacts [congr(⟦⟨fun _ ↦ $(map_zsmul ..), _⟩⟧), (map_pow ..).symm.trans ((toHom χ).eq_iff.2 (c _
    ((hf ▸ t.map H).inv_mul (s.pow f)))), fun g ↦ ext (H .. ▸ congr(j $(w.2 _).1):)]

/-- Restriction multiplies the invariant by the degree: for k local and V open in Γ with fixed
field k'', the Brauer class `classOfInv` of r ∈ ℚ/ℤ for k restricts to the class of
[Γ:V]·r for k''. -/
lemma _root_.GRHLean.resH2_classOfInv {r} : (unitsModule Γ).resH2 V (classOfInv Γ k A r) = classOfInv _
  (fixedFieldOf V.1) A (V.index • r) := have p :=
    L.exists_isUniformiser.choose_spec.ordRat_eq_one L; (of_finite V).rec fun _ ⟨⟨_, _,
  ⟨h, q, _⟩, _⟩, _⟩ ↦ h ▸ pairMapH2_classOfInv _ (.id _) rfl (by tauto) ⟨p, by simp [*]⟩ q _

lemma resH2_classOfInv_eq_zero {r} (h : V.index • r = 0) : (unitsModule Γ).resH2 V
    (classOfInv Γ k A r) = 0 := resH2_classOfInv V ▸ h ▸ map_zero _

/-- Brauer group of a local field, ℚ/ℤ ≅ Br(k): for a henselian local field k of characteristic
0 with absolute Galois group Γ, the map `classOfInv` from ℚ/ℤ to H²(Γ, Ω^×) is bijective.

Known result: Local class field theory: invariant of the Brauer group, Artin map, norms, tame
symbol. -/
lemma classOfInv_bijective : Bijective (classOfInv Γ k A) := ⟨isClassOfInv_classOfInv.1, Quot.ind
  fun ⟨_, c, q⟩ ↦ (exists_openNormalSubgroup_apply_eq (c.comp continuous_swap)).elim fun W w ↦
  (range _).zmultiples_le_of_mem ⟨@ofZMod W.index ⟨by simp⟩ 1, rfl⟩ (mem_zmultiples_of_resH2_eq_zero
  _ (resH2_classOfInv_eq_zero _ (by simp [← map_nsmul])) (by simp [← map_nsmul, map_eq_zero_iff,
  isClassOfInv_classOfInv.1, ZMod.natCast_eq_zero_iff]) ((Submodule.ker_mkQ
  _).ge ⟨_, continuous_const, fun g k ↦ (w k k.2 g).trans (by simpa using! q g 1 1)⟩))⟩

/-- For a local field k and an open subgroup V of its Galois group Γ, every class in H²(V, Ω^×)
is the restriction of the class in H²(Γ, Ω^×) with invariant r, for some r in ℚ/ℤ. -/
lemma exists_resH2_classOfInv_eq y : ∃ r, (unitsModule Γ).resH2 V (classOfInv Γ k A r) = y :=
  ((of_finite V).1.classOfInv_bijective.2.comp
  (DivisibleBy.surjective_smul _ ℤ (by simp)) y).imp fun _ ↦ (resH2_classOfInv V).trans

open _root_.GRHLean.Nat _root_.Nat _root_.HasEnoughRootsOfUnity _root_.NeZero _root_.GRHLean.LinearMap _root_.LinearMap _root_.CommGroup _root_.GRHLean.Ideal _root_.Ideal

end IsLocalGalois

open _root_.QuotientGroup _root_.Units _root_.GRHLean.QZChar _root_.Complex _root_.NeZero _root_.NumberField _root_.GRHLean.DiscreteUnits

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicComparison.Crystalline.CrystallineTests
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Divided power ideal, p-complete torsion-free algebras, reduction modulo divided
powers. -/


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Nat _root_.Nat _root_.GRHLean.Finset _root_.Finset
variable {p} [ThePrime p] (S) [CommRing.{0} S] {B k} [CommRing B] [CommRing k] (f : B →+* k)

/-- The quotient map S → S/𝔡(S), where 𝔡(S) = `pdIdeal` S is the ideal of the x with n!
dividing x^n for all n. -/
abbrev pdQuotientMk := Ideal.Quotient.mk (pdIdeal S)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.AmaxStructure
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Adic extension of linear maps; existence of (p,z)-adic topological bases with
coordinates. Subgroup of multiples of n in an abelian group; link with adic filtration. Separated
module of bounded rank with regular parameters over complete base is finite free. Coordinates of an
adic topological basis: approximation, submodule membership, separation. Colmez's A_max, B_max^+,
B_max with Frobenius, Galois action and θ. A_max modulo p is a polynomial ring; how A_inf lies in
A_max. -/

noncomputable section

section

attribute [-simp] sup_of_le_right sup_of_le_left

open _root_.Quot _root_.GRHLean.Ideal _root_.Ideal _root_.Submodule _root_.Finsupp _root_.AdicCompletion _root_.SModEq _root_.Function _root_.Module

attribute [local simp] Ideal.span_insert pow_succ' mul_smul sup_smul mem_sup span_smul_eq

end

attribute [-simp] map_smul isUnit_map_iff map_eq_zero Nat.cast_eq_zero IsUnit.dvd mul_eq_zero

open _root_.GRHLean.Ideal _root_.Ideal _root_.Polynomial _root_.AdjoinRoot _root_.nonZeroDivisors _root_.Localization _root_.IsScalarTower _root_.algebraMap
variable {p} [ThePrime p] (m : FrobGal) (a : Ainf) {R S} [CommRing R] [CommRing S] [Algebra R S]

open _root_.GRHLean.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction _root_.Quotient _root_.Ideal.Quotient _root_.Set

instance instAwayBPlusCastAinfMuBcris : Away (mu : BPlus) Bcris := isLocalization

attribute [local simp] IsUnit.pow smul_xi_mem_span NeZero.ne IsUnit.map

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.ThetaCoords
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFree𝔸f _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.G.mat_ofMat _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleNorm_algebraMap _root_.GRHLean.adeleNorm_star _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert. -/

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

open _root_.GRHLean.Nat _root_.Nat _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.AlgebraicGeometry _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.FractionalIdeal _root_.GRHLean.LinearMap _root_.LinearMap _root_.NumberField
  _root_.Submodule _root_.CategoryTheory.MonoidalCategory _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.LineBundle
section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

/-- For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
elements, where N(I) is the absolute norm and |n| the size of the index set. -/
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    .card (torsionBySet (𝓞 E) (_root_.GRHLean.AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n := by
  let J := (coeIdealHom (nonZeroDivisors _) E I)⁻¹.coeToSubmodule.subtype
  rw [← (torsionBySet ..).map_comap_eq_of_surjective frameTorsionClass_surjective,
    (_ : .comap .. = (J.compLeft n).range), ← range_comp,
    ← card_congr (quotKerEquivRange _).toEquiv, ker_comp, ker_frameTorsionClass_one]
  exact (index_pi fun _ ↦ (Submodule.comap J 1).toAddSubgroup).trans (Finset.prod_eq_pow_card fun _
    _ ↦ .trans (by simpa using! card_congr (quotientEquiv _ 1 1 _ (by aesop) (by simp [mem_inv_iff,
    *]) coeIdeal_le_one (by simpa) (by simpa)).toEquiv) ((relIndex_map_map_of_injective _ ⊤
    (AddSubgroupClass.subtype_injective _)).trans (relIndex_top_right _)))
  ext; simp [← map_smul_of_tower, ← mem_ker, ker_frameTorsionClass_one, J, range_compLeft,
    mem_inv_iff, *, Algebra.smul_def, mul_comm, @forall_comm n, -map_smul, -LinearMap.map_smulₛₗ]

end

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.CongruenceRelation.KernelReduction
attribute [-instance] _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
(known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Cartier's theorem; finite flat kernel is closure of its generic points. Arithmetic
consequences of a good prime: characteristic, uniformiser, coprimality. Reduced isogeny kernels on
one-dimensional torsion are cut by powers of one parameter. -/

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.DualNumber _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHLean.specOver _root_.CategoryTheory.Over
  _root_.Module

attribute [-simp] TensorProduct.algebraMap_apply

attribute [local simp] lift_apply_apply algebraMap_eq_inl' map_comp_assoc Commute.all

variable {V} [CommRing V] {A B : Over (Spec ⟨V⟩)} [AddObj A] [AddObj B]

/-- Cartier's theorem: let V embed in an algebraically closed field K of characteristic 0, and
Spec S, finite flat over V, be a subobject of a commutative group V-scheme stable under x −
y + z. Then V-algebra maps S → K detect non-zero elements. -/
lemma cartier K [Field.{0} K] [IsAlgClosed K] [CharZero K] [Algebra V K] [FaithfulSMul V K] {S}
  [CommRing S] [Algebra V S] [Module.Finite V S] [Flat V S] {ι : specOver V S ⟶ A} (_ : Mono ι)
  (h : ∀ {T} (x y z : T ⟶ _), ∃ w, w ≫ ι = x ≫ ι - y ≫ ι + z ≫ ι) {s} (n : s ≠ 0) :
  ∃ o : S →ₐ[V] K, o s ≠ 0 := (nullstellensatz_exists_le_ker ((Ideal.torsionOf_eq_top_iff ..).not.2
  ((map_ne_zero_iff _ (Flat.tensorProduct_mk_injective ..)).2 n))).imp'
  (liftEquivRight ..).symm fun c j z ↦ (exists_mem_colon_of_tangent rfl bot_le fun v l _ f ↦ by
  let t := (liftEquivRight V K S (K ⊗[V] S)[ε]).symm.trans (.ofBijective _ map_bijective)
  let μ := lift ⟨((ofId K K[ε]).comp c, ε), by simp⟩; let g := f - c f • 1
  choose ρ hz using (reindex_equiv t).2.1.1 (h (t (inlAlgHom ..)) (t ((ofId ..).comp c))
    (t ((lift ⟨(ofId .., ε), by simp⟩).comp v)))
  obtain ⟨⟨n, y, e⟩, H, G⟩ := (IsArtinianRing.of_finite K _).exists_pow_succ_smul_dvd g 1,
    map (fstHom ..) ≫= hz.trans (sub_add ..), specOver.map (μ.restrictScalars V) ≫= hz
  simp [t, μ, sub_eq_zero_of_eq, cancel_mono, map_bijective.1.eq_iff, AlgHom.ext_iff, *] at H G e
  simpa +zetaDelta [(by aesop : v = μ.comp ρ)] using (n.rec (by simp)
    fun n h s e ↦ by simpa [-nsmul_eq_mul] using h (n.succ •
    s * s * (ρ g).snd) (by grind [by simpa [by simpa using AlgHom.congr_fun (by aesop
    : (fstHom ..).comp ρ = 1)] using congr((ρ $e).snd)]) : ∀ s, s * g ^ n = 0 → c (s * (ρ g).snd) =
    0) (1 - g * y) (by grind)).choose_spec.elim (absurd <| j <| · ⟨_, z, rfl⟩)

/-- Let V be a valuation ring with fraction field ℂ, ψ: A → B a finite flat homomorphism over V,
B separated. If r: A → Y maps every torsion ℂ-point of ker ψ into a closed subscheme Z, it
maps every T-point of ker ψ into Z. -/
lemma ker_factors_of_points [ValuativeArc V] [IsSeparated B.hom] (ψ : A ⟶ B) [IsAdditive ψ]
  [IsFinite ψ.1] [Flat ψ.1] {Y Z j} [@IsClosedImmersion Z Y j] r (hr : ∀ s : specOver V ℂ ⟶ A,
  IsOfFinAddOrder s → s ≫ ψ = 0 → ∃ l, l ≫ j = s.1 ≫ r) ⦃T⦄ (z : T ⟶ A) (o : z ≫ ψ = 0) : ∃ l,
  l ≫ j = z.1 ≫ r := (exists_finite_kernel_ring ‹_›).elim fun _ ⟨ι, _, _, _, _, h⟩ ↦
  (h z o).elim fun z _ ↦ (exists_ideal_le_ker_iff_factors j (ι.1 ≫ r)).elim fun _ ⟨_, H⟩ ↦
  ((H (.id _)).1 fun _ s ↦ by_contra (cartier ℂ (mono_of_mono_left ι) (by aesop) · |>.choose_spec
  ((H _).2 (hr (specOver.map _ ≫ ι) (finite_multiples.1 ((Set.finite_range _).subset fun _
  ⟨_, e⟩ ↦ map_bijective.2.exists.1 (h _ (by aesop)))) (by simp [*])) s))).imp' (z.1 ≫ ·) (by aesop)

open _root_.GRHLean.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.CharP _root_.RingHom _root_.Algebra.RingHom _root_.Pointwise _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.CategoryTheory.Category _root_.Submodule
  _root_.CommRingCat _root_.GRHLean.Finset _root_.Finset _root_.CategoryTheory.AddMonObj Fint _root_.GRHLean.Matrix _root_.Matrix

attribute [local simp ←] Spec.map_comp Spec.map_comp_assoc map_smul Algebra.smul_def

attribute [local simp] algebraMap_eq_inl' cancel_mono Spec.map_inj CommRingCat.hom_ext_iff
  RingHom.ext_iff TrivSqZeroExt.ext_iff entrywise fst_sum snd_sum sub_eq_zero_of_eq vecMulVec
  Function.Embedding.punit specMap

end GRHLean
end


