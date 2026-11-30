-- Prove2me | Definitions.hex_37.hex_bb.Def_GRHLeanT142
-- name    : GRHLeanT142
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T20:23:33.528667+00:00
-- url     : https://prove2.me/theorems/37bb4480-9ca3-5063-99d3-56fda9317888
-- title:
--   Definitions bundle GRHLeanT142 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 21 declarations of that development: 3 definitions and 18 theorems. The definitions and types are `GRHLean.IsDerivedComplete`, `GRHLean.IsHodgeTateFrame`, `GRHLean.Lift.baseChangePairing`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.PadicComparison.Completion.RootSystems`, `Lib.PadicHodge.Crystalline.HodgeTateFrame`, `Lib.PadicHodge.WachKisin.HodgeFrame`, `Lib.Shimura.HeckeTower.WildType`, `Lib.Shimura.IntegralModel.NeatLevel`.
--
--   **Imports.** It imports the bundles `GRHLeanT118`, `GRHLeanT121`, `GRHLeanT122`, `GRHLeanT123` and `GRHLeanT126` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT160`, `GRHLeanT161`, `GRHLeanT164` and `GRHLeanT165`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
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
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Regular.Pi
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Torsor.Defs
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
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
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
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.CategoryTheory.Comma.Over.Pullback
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
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Products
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
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.SingleObj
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
import Mathlib.Data.FP.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Notation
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
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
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
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.RepresentationTheory.Coinduced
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Basic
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
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TotallySplit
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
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
import Mathlib.Topology.Basic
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
import Definitions.hex_18.hex_ee.Def_GRHLeanT118
import Definitions.hex_24.hex_bb.Def_GRHLeanT121
import Definitions.hex_54.hex_3d.Def_GRHLeanT122
import Definitions.hex_28.hex_b2.Def_GRHLeanT123
import Definitions.hex_c6.hex_0b.Def_GRHLeanT126

section
-- module Solutions.GRHLean.Lib.PadicComparison.Completion.RootSystems
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Derived completeness for a principal ideal, with Nakayama, finiteness and
completed base change. Only a principal ideal, modules and Ext groups are treated here, and
completeness is the bijectivity of x_n - a x_(n+1) on sequences. Base change is for modules of
finite rank over a discrete valuation ring, where bounded torsion is shown by hand. Source: Stacks
Project 091N, 091P, 0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L.
Positselski, Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.

This file: Derived completeness: Nakayama, retracts, cohomology, comparison mod a, completed base
change. Tilting preserves products of two p-adic tests; product-preserving functors keep bijective
pairs. Period pairs; period sheaf on p-adic tests is additive; p♭ kills coefficients modulo p.
Functor of root systems with generator acting through roots of unity. -/

noncomputable section

section


open _root_.GRHLean.CoeffAction _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHLean.H _root_.GRHLean.Finset _root_.Finset _root_.Fact
variable {C C'} [Category C] [Category C'] {S} [CommRing S] {N G : AbFunctor C} {N' G' : AbFunctor
  C'} {φ} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S} {Φ'} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶
  G} {p} [ThePrime p] {B} [CommRing B] [Algebra S B] {W} [CommRing W] {π : W} {X E Y F : Type*}
  [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E] [AddCommGroup Y]

variable (π X) in
/-- The W-module X is π-complete: the map (x_n) ↦ (x_n − π x_{n+1}) on sequences in X is
bijective. -/
abbrev IsDerivedComplete := Bijective (shiftDiff X π)

lemma IsDerivedComplete.exists_eq_of_approx (hD : IsDerivedComplete π X) (hF :
  IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X) (h : ∀ x, ∃ n y, g x = f n +
  π • g y) x : ∃ n, f n = g x := mem_range_of_approx (s := ⟨hF.2⟩) (i := ⟨hD.1⟩) f (by simp) g h x

attribute [local simp] shiftDiff smul_eq_push smul_sub funext_iff

open _root_.AdicCompletion _root_.Submodule.Quotient _root_.GRHLean.LinearMap _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHLean.Comparison _root_.LinearEquiv

end

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHLean.PadicTest _root_.Perfection _root_.Equiv _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.PreTilt _root_.CategoryTheory.SingleObj _root_.CategoryTheory.Limits.SingleObj

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.WachKisin.HodgeFrame
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDirectedOrderCoeffRing _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CoeffRing.norm_le_one _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.thetaPhiInv_smul _root_.GRHLean.Lift.thetaPhiInv_succ _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Hodge–Tate maps of distinct weights are independent; jumps read from a basis of them.
Breuil–Kisin ring W[[z]] inside A_inf: definition, Frobenius, coordinates, Weierstrass division.
Hodge frame: invariant B_dR basis adapted to filtration, giving de Rham implies Hodge–Tate. -/

noncomputable section

attribute [-simp] IsUnit.dvd Algebra.mul_smul_comm Algebra.smul_mul_assoc

open _root_.GRHLean.Matrix _root_.Matrix _root_.nonZeroDivisors _root_.GRHLean.BdRPlus _root_.IsDiscreteValuationRing _root_.IsScalarTower _root_.GRHLean.Finset _root_.Finset _root_.RingHom _root_.Function
  _root_.Units _root_.Filter _root_.algebraMap
variable {p} [ThePrime p] {ι} [Fintype ι] {A} [CommRing A] [Algebra A (PadicAlgCl p)]
  [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

/-- For square matrices N, P over C_p, integers k_i and g in G_p, the relation
N·gP·diag(χ(g)^k_i) = P. -/
abbrev IsHodgeTateFrame (N P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) g :=
  ∀ w, P *ᵥ (fun i ↦ (cyclotomicGp g ^ (-k i)).1 • g • w i) = N *ᵥ g • P *ᵥ w

attribute [local simp] hodgeMatrix smul_sum comp_def Matrix.mul_apply diagonal dotProduct mul_sum
  mulVec sum_mul mul_assoc Algebra.smul_def

/-- Let W be a matrix over B_dR^+, k_i integers, N a matrix over Q̄_p and g in G_p. If H =
W·diag(t^k_i) satisfies N·gH = H, then N·gθ(W)·diag(χ(g)^k_i) = θ(W) over C_p. -/
lemma isHodgeTateFrame_of_hodgeMatrix {W k} {N : Matrix ι ι A} {g} (h : N.map (↑) * g • hodgeMatrix
  W k = hodgeMatrix W k) : IsHodgeTateFrame (N.map ((↑) : A → PadicAlgCl p)) (W.map thetaBdR) k g :=
  fun _ ↦ by ext i; simpa [← (by simpa [algebraMap_apply A (PadicAlgCl p) BdR, smul_tUnit_zpow,
  ← mul_assoc, ← sum_mul, ← map_mul, ← map_sum, algebraMap_apply _ BdRPlus
                                   BdR, -val_zpow_eq_zpow_val] using congrFun₂ h i)] using! sum_comm

/-- Hodge frame: let j have open image, F be coarser than the near-1 filter, U in GL(B_dR) with
N(g)·gU = U for F-almost all g, N(g) over Q̄_p. Then UY = W·diag(t^k_i), again invariant,
with W in GL(B_dR^+) and Y in SL(Z̄_p) fixed for F-almost all g. -/
lemma exists_hodge_frame Γ [Group Γ] [OverGp Γ p] {F} (hF : nearOne Γ ≤ F) {U} {N : Γ → Matrix ι ι
  A} (hU : IsUnit U) (h : ∀ᶠ g in F, (N g).map ((↑) : A → BdR) * U.map (toGp g • ·) = U) : ∃ Y :
  SpecialLinearGroup ι _, ∃ W k, IsUnit W ∧ (∀ᶠ g in F, Y.1.map (toGp g) = Y) ∧ U * Y.1.map (↑) =
  hodgeMatrix W k ∧ (∀ᶠ g in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k) ∧
  ∀ i l, ‖Y i l‖ ≤ 1 := by
  choose b W hW using IsLocalization.exist_integer_multiples_of_finite BdRPlus⁰ U.uncurry
  have t := prime_tPeriod
  let ⟨d, u, hu⟩ := eq_unit_mul_pow_irreducible (ne_zero b.2) t.irreducible
  refine ((InvImage.wf det wellFounded_dvdNotUnit).has_min {W | ∃ Y k, Y.1 ∈ (intQpBar p).matrix ∧
    _ ∧ _} ⟨of (u.2 • W.curry), 1, -↑d, by
    have := t.1; simp [← ext_iff, *, tUnit, uncurry, field]⟩).elim
    fun W ⟨⟨Y, k, hY, hg, e⟩, hm⟩ ↦ ⟨Y, W, k, (fun H ↦ ⟨?_, hg, e, H, hY⟩) (h.mp (hg.mono
    fun g y h ↦ e ▸ .trans (by simp [← ext_iff]) congr($h * $(y).map _)))⟩
  simp [isUnit_iff_isUnit_det, thetaBdR.map_det, ← exists_mulVec_eq_zero_iff]
  refine fun _ ↦ mt (le_of_hodgeTate_stable ((nhds_one_le_map_nearOne Γ).trans (map_mono hF)) _
    (toLin' _).ker ⊥ (fun v y ↦ H.mono fun _ h ↦
    (isHodgeTateFrame_of_hodgeMatrix h v).trans (by aesop)) (fun a i z n _ _ f ↦ ?_) ·)
  choose V w using fun m ↦ associated_xi_tPeriod.dvd'.trans ((thetaBdR_eq_zero_iff (x :=
    (↑) ∘ a ⬝ᵥ W m)).1 (by simpa [mul_comm] using congr($z m)))
  have hd := (funext w ▸ det_updateCol_sum W i _).symm.trans (det_updateCol_smul ..)
  simp [*, mul_comm] at hd
  cases hm _ ⟨⟨Y * updateCol 1 i a, by simpa [← cramer_apply]⟩, k + Pi.single i 1,
    mul_mem hY (by simpa [updateCol_apply, ite_mem, one_apply] using! n ·),
    (hg.and (.all f)).mono (by simp_all [map_updateCol]), by
    simp [← mul_assoc]; ext _ l; by_cases l = i <;> simp [one_apply, zpow_add₀, *]
    erw [mul_rotate', ← map_mul, ← w]; simp [← IsScalarTower.algebraMap_apply]; grind⟩ ⟨((hU.map
    detMonoidHom).ne_zero <| by simpa [← map_det, ← mapMatrix_apply, ·, *] using congr(det $e)), _,
    t.2.1, mul_comm tPeriod _ ▸ hd⟩
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.Crystalline.HodgeTateFrame
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsDirectedOrderCoeffRing _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CoeffRing.norm_le_one _root_.GRHLean.IsClassFunction _root_.GRHLean.Lift.thetaPhiInv_smul _root_.GRHLean.Lift.thetaPhiInv_succ _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Base change of a bilinear pairing and its naturality. Admissibility passes to cyclotomic
twists, subgroups, images; basic rules of the period action. Potentially crystalline representations
are Hodge–Tate: frame over C_p and rank-many jumps. -/

open _root_.Module _root_.Filter _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.LinearMap _root_.LinearMap _root_.GRHLean.Matrix _root_.Matrix _root_.Multiplicative _root_.Submodule _root_.GRHLean.TensorProduct _root_.TensorProduct

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A'] (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

/-- The base change to A of a ℤ_p-bilinear map b : T × T' → T'': the A-bilinear map (A ⊗ T) × (A
⊗ T') → A ⊗ T'' extending b. -/
noncomputable def Lift.baseChangePairing := (baseChangeHom _ A .. ∘ₗ b).liftBaseChange A

lemma Lift.baseChangePairing_map {ψ : A →ₗ[ℤ_[p]] A'} {f f' f''} (h : ∀ t t', b (f t) (f' t') =
  f'' (b t t')) x y (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b := by simp) : baseChangePairing b
  (TensorProduct.map ψ f x) (TensorProduct.map ψ f' y) = TensorProduct.map ψ f'' (baseChangePairing
  b x y) := by induction x <;> induction y <;> simp_all [baseChangePairing, smul_tmul']

attribute [-simp] map_smul smul_assoc

attribute [local simp] mul_smul smul_tmul' tensorAction

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.IntegralModel.NeatLevel
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instCoeFunFormForallGComplex _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProbabilityMeasure_haarU _root_.GRHLean.isProper_pi _root_.GRHLean.measureSpaceU _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.Space.height_pos _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.norm_det _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.entryMask _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.expU_zero _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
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

variable {n 𝔑} (f : heckeAlgebra n ℂ 𝔑) (ω : _ → n → ℂ)

open _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.Multiset _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.AddMonoidHom _root_.Rat _root_.RingHom _root_.Algebra _root_.Ideal.Algebra

attribute [local simp] map_smul' IsIntegrallyClosed.isIntegral_iff mul_smul trace_mul_cycle

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] {x : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)} {ℓ' : Matrix n n ℂ}
  {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type _} [Fintype ι] {w : ι → FinPlace E}

/-- Neatness: let E⁺ ≠ ℚ, (x, ℓ) a frame, y ∈ GL_n(E) preserving ℓ, with x⁻¹yx an integral
similitude of unit multiplier congruent to 1 modulo J ⊂ Ô. If J ∩ O_E lies in an ideal I of
norm exceeding (2n)^{[E:ℚ]}, then y = 1. -/
lemma IsSignedFrameFor.eq_one_of_congr_large_norm (h : IsSignedFrameFor x ℓ β) {I} J (f :
  IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ 1) (k : x⁻¹ * toFinGL y * x ∈
  congruenceGL (.map (Algebra.linearMap (Ô E) _) J) id) (hℓ : ratConj y ℓ = ℓ)
  (b : (2 * card n) ^ finrank ℚ E < absNorm I) (c : under (𝓞 E) J ≤ I) : y = 1 := by
  obtain ⟨⟨q, H⟩, ⟨w, P⟩, ⟨_, A⟩, a, ⟨⟩⟩ := h.similitude_and_root_norm f hℓ,
    (exists_ne v₀).imp fun w ↦ (by simpa [·] using h.2 w), (by simp [map_trace] : Matrix.trace _ =
    ↑(y.1 - 1).trace).subst (sum_mem fun i _ ↦ k.2 i i)
  have := by simpa using congr($(norm_eq_zero_iff.1 (Int.eq_zero_of_abs_lt_dvd
    (absNorm_dvd_norm_of_mem (@c ⟨_, algebraMap_mem_Ô.1 A⟩ a)) (by
    rify at *; grw [← b]; erw [← cast_intCast, coe_norm_int, abs_norm_eq_prod_norm_sq,
      finrank_eq_two_mul_card_infinitePlace, pow_mul, ← Finset.prod_const]; gcongr; simp [map_trace]
    grw [trace_eq_sum_roots_charpoly, charpoly_map, norm_sub_le, norm_multiset_sum_le, two_mul,
      sum_map_le_sum_map _ 1 (by simpa using congr(√‖$(H _ · ·)‖).le)]
    simp [IsAlgClosed.card_roots_eq_natDegree]))).val)
  use Units.ext (map_injective (Φ w).injective (by simpa [kronecker_mulVec_vec,
    star_vec_dotProduct_vec, sub_mul, ← mul_assoc, ← map_conjTranspose_mul_mul, -vec_sub,
    P.det_pos.ne', ← map_trace,
    *] using (P.inv.transpose.kronecker P).dotProduct_mulVec_pos (x := vec (y.map (Φ w) - 1))))

omit [Nonempty n] Ψ

/-- Neatness, for E with at least two infinite places:
let w_i be distinct finite places with (2n)^[E:ℚ] < ∏ q_{w_i}, and K ⊂ G_f ∩
GL_n(Ô) a subgroup reducing to 1 modulo every w_i. Then Γ_f ∩ gKg⁻¹ is trivial for all g,
Γ_f the rational unitary group of the definite space I_n. -/
lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective) (b :
  (2 * card n) ^ finrank ℚ E < ∏ i, (w i).q) {K} (hK : K ≤ levelOf w ⊥) g :
  classAut (stdSpace E n).Γf K g = ⊥ := bot_unique (by
  rintro _ ⟨⟨γ, rfl⟩, k⟩; obtain ⟨⟨hk, h⟩, _ : CMBase E⟩ := mem_levelOf.1 (hK k),
    ⟨Classical.ofNonempty⟩
  simp [((isEmpty_or_nonempty n).rec (by subsingleton) fun _ ↦ Subtype.ext ((isSignedFrameFor_one
    g).eq_one_of_congr_large_norm (⨅ i, ker (reduceAt (w i))) (by simpa [← stdSpace_embFin]
    using mod_cast (isSignedFrameFor_one _).1) (stdSpace_embFin γ ▸ ⟨hk, (⟨_,
    mem_iInf.2 fun a ↦ intGL.map_eq_one.1 congr($h a) · ·, rfl⟩)⟩) _ (by rwa [map_prod]) _) :
    γ = 1), ratConj, IsConcreteLE.le_iff, mem_prod_finPlace_iff hw])
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.HeckeTower.WildType
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Space.hasFiniteType_of_isLevel _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.Space.isFiniteMeasure_quotMeasure _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureGVolume _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteGVolume _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isAdelic_Ô _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProbabilityMeasure_haarU _root_.GRHLean.isProper_pi _root_.GRHLean.measureSpaceU _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.G.mat_ofMat _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.coe_sqrtNegDInE _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.norm_det _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.genIndex_algebraMap _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower.
Here only a semigroup acts, and only far enough up the tower. The algebra is a subalgebra of the
group ring, and the cohomology theory is any linear functor for which the base is the invariants of
each cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971,
ch. 3 and 7–8.

Part of: Density of algebraic vectors, congruences to supercuspidal types; limits of eigensystems
(known result; see Lib.GaloisRep.WeightCongruence.WeightCongruence).

This file: Local GL_n at split places, spherical Hecke elements, commuting operators on base
cohomology. Existence of a wild supercuspidal-type character; principal level inside an open
subgroup. -/

noncomputable section

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.GRHLean.Set _root_.Set _root_.NumberField.Set _root_.Module _root_.Matrix.Module _root_.GRHLean.WithZero _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.Module.IsLocalRing _root_.GRHLean.Gf _root_.FiniteField
  _root_.IsDedekindDomain.HeightOneSpectrum _root_.QuotientAddGroup _root_.GRHLean.QZ _root_.Polynomial _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Fintype _root_.IsPrime _root_.Ideal.IsPrime

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type} [Fintype n]
  {𝔑 : NumberField.RingOfIntegers E} {d₀ : ℕ} [HasQuadSubfield d₀ E] {k W : Type} [CommRing.{0} k]
  [AddCommGroup.{0} W] [Module k W] {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E}
  (g : GL n (LocField w.1)) (s s' : SafePlace 𝔑 × ℕ) {x : W} (h : x ∈ levelSpace π (levelGU n 𝔑))

attribute [local simp] heckeSum cosetFn spanOn starRingEnd_apply Model.cosetSum mem_intGL

lemma evalAt_conjAtSplit_of_ne {u} : u ≠ w.1 → star u ≠ w → (conjAtSplit w g).map (evalAt u) = 1 :=
  (invTransposeGL.map_eq_one_iff.2 <| atPlace_atSplit_of_ne w.2 _ · ·)

lemma conj_conjAtSplit {g} : g ∈ GU E n → ∀ m, g * conjAtSplit w m * g⁻¹ =
  conjAtSplit w (dualComponent w g * m * (dualComponent w g)⁻¹) := fun ⟨c, l, _, e⟩ m ↦ by
  apply congrArg (·.1) (Gf.eq_of_supportedOn (S := {w.1}) (k := ⟨conjAtSplit w _, (entryConj _).2⟩)
      (g := U.conj g rfl ⟨_, by simp [U, by simpa [l.ne', map_smul'] using congr((c⁻¹ : E) • $e)]⟩)
    ..) <;> simp_all [Gf.atPlace, dualComponent, evalAt_conjAtSplit_of_ne]

/-- A unitary similitude g (an element of `GU`) whose component at the split place w
is 1 commutes with the image under `conjAtSplit` of every m in GL_n(E_w). -/
lemma commute_conjAtSplit {g} (h : g ∈ GU E n ⊓ (dualComponent w).ker) m :
  Commute g (conjAtSplit w m) := eq_mul_of_mul_inv_eq (by simp_all [conj_conjAtSplit])

lemma conjAtSplit_mem_intGL_iff {g} : conjAtSplit w g ∈ intGL n (Ô E) ↔
  g ∈ Kw .. := by erw [invTransposeGL_mem_intGL, atSplit_mem_Kf w.2]

/-- Let w be split, 𝔑 ∉ w̄, κ ∈ K(𝔑). Then c', the unitary element equal to κ at w and 1 away
from w, w̄, lies in K(𝔑), and c'⁻¹κ commutes with the whole image of `conjAtSplit` at w. -/
lemma conjAtSplit_dualComponent (h' : 𝔑 ∉ (star w.1).1) {κ} (hκ : κ ∈ levelGU n 𝔑) : conjAtSplit w
  (dualComponent w κ) ∈ levelGU n 𝔑 ∧ ∀ m, Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ)
  (conjAtSplit w m) := ⟨mem_levelGU_of_local (by simp) (conjAtSplit_mem_intGL_iff.2
  ((invTransposeGL_mem_intGL _).2 (mem_intGL_Ô.1 hκ.2.1 _))) ((and_forall_ne _).1 ⟨fun _ ↦ ⟨κ, hκ,
  evalAt_conjAtSplit _⟩, by grind [star_star, evalAt_conjAtSplit_of_ne, one_mem (levelGU n 𝔑)]⟩),
  commute_conjAtSplit ⟨mul_mem (by simp) hκ.1, by simp⟩⟩

lemma mem_heckeAlgebra (h' : 𝔑 ∉ (star w.1).1) {D b} (hb : b ∈ spanOn k D) (hr : ∀ g ∈ D,
  g ∈ GUPlus E n ∧ ∀ d, (∀ m, Commute d (conjAtSplit w m)) → Commute d g) (h : b ∈ fixedToEigen
  (levelGU n 𝔑) (conjAtSplit w)) : b ∈ heckeAlgebra n k 𝔑 := ⟨Submodule.span_mono (by aesop_cat) hb,
  fun _ _ _ π v l κ ↦ (conjAtSplit_dualComponent h' κ.2).elim fun c e ↦
  .trans (by simpa [l κ, l ⟨_, inv_mem c⟩] using congr(π.asAlgebraHom $(Commute.span_right
               (fun | _, ⟨_, i, rfl⟩ => ((hr _ i).2 _ e).map _) _ hb) v)) (h l ⟨_, c⟩)⟩

omit [IsCMField E] in
lemma commute_scalar_GL z (g : GL n (𝔸f E)) : Commute g (.scalar n z) := (g.scalar_commute z).symm

/-- Let K₀ be quadratic, x a finite idele of K₀, z the scalar matrix of the conjugate of x. Then
z is a unitary similitude, and a frame for c·1 if the rational c equals the module of the
norm of x to ℚ. -/
lemma centralScalar_mem_GU x : centralScalar x ∈ GU E n ∧ ∀ c : ℚ, c = finIdeleAbs
  (x.map (adeleNorm ℚ _)) → IsScalarFrame (centralScalar x : GL n (𝔸f E)) c := mem_GU _ (by
  simp [smul_one_eq_diagonal]
  intro; generalize x.1 = y; revert y
  exact denseRange_algebraMap_finAdele.eq (by simp [← map_mul, ← map_star_CM,
    ← norm_maximalRealSubfield_eq_mul_star, ← Algebra.norm_eq_of_ringEquiv
    (CMExtension.equivMaximalRealSubfield ℚ _), RingHom.ext_iff]))

lemma tau_mem_spanOn {j} : heckeSum n k w j ∈ spanOn k (range (heckeIsogeny w)) :=
  _root_.sum_mem (by aesop)

include h

lemma SafePlace.mem_levelSpace_conjAtSplit : x ∈ levelSpace (π.comp (conjAtSplit s.1)) (Kw n _) :=
  fun ⟨_, a⟩ ↦ h ⟨_, mem_levelGU_of_local (by simp) (conjAtSplit_mem_intGL_iff.2 a) fun _ _ ↦
  ⟨1, by simp (disch := grind [IsSafe, below_star, star_star]) [evalAt_conjAtSplit_of_ne]⟩⟩

lemma asAlgebraHom_tau : π.asAlgebraHom (heckeSum n k s.1 s.2) x =
  π (centralScalar (unifNorm s.1.1 ^ s.2)⁻¹) (heckeGL (π.comp (conjAtSplit s.1)) s.2
  x) := by simpa [heckeIsogeny,
  heckeGL_eq_sum (SafePlace.mem_levelSpace_conjAtSplit s h)] using by congr!; aesop

open _root_.GRHLean.LinearMap _root_.LinearMap _root_.Submodule

end

attribute [-instance] instCoeTCOfCoe

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

attribute [local simp] Matrix.single_apply
  expUnit_eq_one_iff adicCompletionIntegers.isUnit_iff_valued_eq_one
  Subgroup.ofDiv exists_eq_mul_iff_v_le Matrix.transvection funext_iff

/-- For N ≥ 1 and a finite place w, some character of 1 + ϖM_N(O_w) is nontrivial on every
unipotent radical (`IsCuspidalType`) and trivial on 1 + ϖ²M_N(O_w). -/
lemma exists_isCuspidalType N [NeZero N] : ∃ θ, IsCuspidalType (localCongruence (Fin N) w 0) θ ∧
    ∀ k, k.1 ∈ localCongruence _ w 1 → θ k = 1 := by
  obtain ⟨_, a, ha⟩ := Fact.mk (CharP.prime_ringChar (ResField w)),
    Set.mem_range.1 ⟨_, v_uniformizer w⟩
  let h := Field.powerBasisOfFiniteOfSeparable (ResField w) (Extension (ResField w) _ N)
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin N) _ (LocInt w), Irreducible (b.map (residue _)).charpoly :=
    h.finrank.symm.trans (finrank_extension ..) ▸ (residue_surjective.comp_left.comp_left _).imp fun
      _ _ ↦ by convert! charpoly_leftMulMatrix h ▸ minpoly.irreducible h.isIntegral_gen
  choose u hu using not_forall.1 (eq_zero_of_forall_hom_eq_zero (a :=
    mk' (v.leAddSubgroup (.exp (-2))) a).mt (by simp_all -dsimp +decide))
  have U {Z} h : u (b.map (·.1) * Z).trace = 0 := u.map_zero ▸ congrArg u ((eq_zero_iff _).2
    (sum_mem fun _ _ ↦ by simpa using! v_matrix_mul_le (b · · |>.2) h ..))
  use (Units.coeHom _).comp (expUnit.comp (.mk' (fun k ↦ .ofAdd (u (b.map (·.1) * (k.1 - 1)).trace))
    fun x y ↦ Multiplicative.ext ?_)), fun ε he _ _ ↦ ?_, fun _ ↦ (by simpa using U ·.2)
  simpa -dsimp [mul_sub, sub_mul, sub_eq_iff_eq_add, add_sub] using
    U (v_matrix_mul_le (A := _ - 1) x.2.2 y.2.2)
  obtain ⟨K, ⟨k, hk⟩, q, -, d, rfl⟩ := (isValuationPair_valuationSubring _).smith_normal_form ε
  rw [charpoly_map, ← charpoly_units_conj' k, ← charpoly_map] at hb
  let := Prop.linearOrder
  obtain ⟨j, i, ⟨⟩, _⟩ := by simpa [BlockTriangular] using (hb.2 <| BlockTriangular.charmatrix (b :=
    (d · = 0)) · |>.det_fintype.trans (prod_Prop _)).mt (by rintro ⟨⟩ <;> simp_all
    [← charmatrix_toSquareBlock, ← charpoly.eq_1, -det_classical,
    card_subtype, Pi.isUnit_iff, isUnit_iff_degree_eq_zero, IsIdempotentElem.iff_eq_one_of_isUnit])
  obtain ⟨t, rfl⟩ : (k⁻¹ * b * k) j i * d i ∣ a := IsUnit.dvd (by aesop)
  let s := Matrix.single i j t
  have : s * Matrix.diagonal d = 0 ∧ .single i j (d i * t) = Matrix.diagonal d * s := by aesop
  use ⟨_, mem_localCongruence_zero.2 ⟨_, reduceGL.normal_ker.conj_mem _
    (mem_localCongruence_zero.1 ⟨transvectionGL_mem_intGL (a := d i * t) (by
    lia : i ≠ j) (by simp_all +decide [v.mem_integer_iff]), by aesop⟩).2 ⟨_, k, hk⟩⟩⟩, q⁻¹ * s * K⁻¹
  simp [mul_add, add_mul, mul_sub, mul_assoc, ← s.mul_assoc, -coe_units_inv, *]
  simpa [s, ← hk, ← mul_assoc, trace_mul_cycle _ s, trace_mul_single, mul_apply, ← map_inv,
    Matrix.diagonal] using! hu

end

end GRHLean
end


