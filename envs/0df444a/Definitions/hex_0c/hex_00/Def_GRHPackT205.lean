-- Prove2me | Definitions.hex_0c.hex_00.Def_GRHPackT205
-- name    : GRHPackT205
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:48:41.513312+00:00
-- url     : https://prove2.me/theorems/0c00e6f2-aa5b-54f4-b1f8-8ae08ab0779d
-- title:
--   Definitions bundle GRHPackT205 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 10 declarations of that development: 2 definitions and 8 theorems. The definitions and types are `GRHPack.HodgeTatePair.cross`, `GRHPack.PairH.map`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Hodge.DepthVanishing`, `Lib.Cohomology.Hodge.PointClass`, `Lib.PadicComparison.Completion.RootSystems`, `Lib.PadicComparison.Crystalline.CrystallineEtale`, `Lib.PadicComparison.HodgeTate.HodgeTateMap`, `Lib.PadicHodge.WachKisin.PeriodMatrixBasis`.
--
--   **Imports.** It imports the bundles `GRHPackT176`, `GRHPackT177`, `GRHPackT178`, `GRHPackT179` and `GRHPackT182` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT226`, `GRHPackT228`, `GRHPackT229`, `GRHPackT230` and `GRHPackT231`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT205 (fc2372ec-05e5-5e33-a38b-0a9f3e2676d5).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Units.Hom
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
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Quantale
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
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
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
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
import Mathlib.Data.FP.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Intervals
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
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
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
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
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_14.hex_45.Def_GRHPackT176
import Definitions.hex_cf.hex_94.Def_GRHPackT177
import Definitions.hex_e8.hex_8d.Def_GRHPackT178
import Definitions.hex_97.hex_0a.Def_GRHPackT179
import Definitions.hex_40.hex_80.Def_GRHPackT182

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Completion.RootSystems
attribute [-instance] _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.EtaleChart.mono_pointMap _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.HasAtlas.isChartCovered _root_.GRHPack.HodgeTatePair.instActF _root_.GRHPack.IsChartCovered.prod _root_.GRHPack.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instNeZeroNatE _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instAlgebraWittFqWittCFlat _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHPack.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCoeffActionPadicTestGenericCoeff _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesCompAddCommGrpCat _root_.GRHPack.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHPack.instHasFlatValuesTateModule _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoFunctorAbProd _root_.GRHPack.instIsIsoOverSchemeTranslation _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSepFunctorTensorObjFunctorCommAlgType _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNormedSpaceComplexSubmoduleElem _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothCarrierR _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.normLength_natCast_mul _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.HodgeH.baseChange_map _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHPack.Lift.Chart.seriesEquiv_symm_z _root_.GRHPack.Lift.KummerChart.frobE_ne_zero _root_.GRHPack.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.Lift.tau_ne_zero _root_.GRHPack.Lift.thetaPhiInv_smul _root_.GRHPack.Lift.thetaPhiInv_succ _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TotalH.comp_id _root_.GRHPack.TotalH.map_of _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adicFiltration _root_.GRHPack.affineSpace.snoc _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.card_algHom_eq_finrank _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coefEnd_tmul _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.ellVal_ell _root_.GRHPack.ellVal_pow _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.expU_zero _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_map_structureMap _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.structureMap _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.tensorPush_comp _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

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

open _root_.GRHPack.CoeffAction _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHPack.Ideal _root_.Ideal _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHPack.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHPack.H _root_.GRHPack.Finset _root_.Finset _root_.Fact
variable {C C'} [Category C] [Category C'] {S} [CommRing S] {N G : AbFunctor C} {N' G' : AbFunctor
  C'} {φ} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S} {Φ'} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶
  G} {p} [ThePrime p] {B} [CommRing B] [Algebra S B] {W} [CommRing W] {π : W} {X E Y F : Type*}
  [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E] [AddCommGroup Y]

attribute [local simp] shiftDiff smul_eq_push smul_sub funext_iff

open _root_.AdicCompletion _root_.Submodule.Quotient _root_.GRHPack.LinearMap _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHPack.Comparison _root_.LinearEquiv

open _root_.FP in
/-- Let W (a DVR, uniformiser p), flat S, and values of Θ, X be p-torsion-free, p-complete; N of
flat base change; j: S⊗_W Θ → X bijective mod p. If each H^n(N,Θ) has finite rank once ker
H^n(j) is p-divisible, all H^n(j) are bijective.

Known result: Derived completeness for a principal ideal: Nakayama, finiteness, completed base
change. -/
lemma FP.isBijective_of_isReductionMod {Θ : C ⥤ CommAlg W} (hN : FP N) (hW : IsCompleteTorsionFree
  W) (hS : IsCompleteTorsionFree S) (hΘ : ∀ A, IsCompleteTorsionFree (Θ.obj A))
  [IsDomain W] [IsDiscreteValuationRing W] [Module.Flat W S] (h : Irreducible (p : W)) {X} (j : 𝟭
  _ ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X) (hf : ∀ n, Surjective ((p : S) • · :
  (pullₗ j (𝟙 N) n).ker → _) → Module.rank W (H N (moduleCoeff (asModules Θ)) n) < .aleph0) (hX :
  ∀ A, IsCompleteTorsionFree (X.obj A)) (hj : ∀ A {Y : Type} [AddCommGroup Y] (q : _ →+ Y),
  IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) : (ofModuleHom _ j).IsBijective (𝟙 N) := by
  let q := (asModules X).whiskerLeft ({app _ := ↟(Submodule.mkQ _)} :
    𝟭 _ ⟶ .mk _ (ofHom <| QuotSMulTop.map ↑p ·.1))
  have E {A} : IsReductionMod p (q A).1.toAddMonoidHom := ⟨Quot.exists_rep, by
    simpa [← Nat.cast_smul_eq_nsmul S] using! exact_lsmul_mkQ_smul_top _ _⟩
  use .of_mod (q := coeffMap (j ≫ q)) (q' := coeffMap q) (modShortExact_of_isReductionMod fun A ↦
    ⟨fun _ _ e ↦ (hΘ A).isSMulRegular_natCast.lTensor S (mod_cast e), hj A _ E⟩)
    (modShortExact_of_isReductionMod (⟨hX · |>.1, E⟩)) rfl (.congr (.ofBijective _ (hN ..)) <| by
    simpa using IsDerivedComplete.baseChange h (.cohomology (hΘ · |>.isDerivedComplete) ..)
      hW.isDerivedComplete (mod_cast hS.isDerivedComplete) <| hf · ·)
    (.cohomology (hX · |>.isDerivedComplete) _) (IsCohomEquiv.of_isIso _).bij

end

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.Hodge.DepthVanishing
attribute [-instance] _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesTateModule _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Local cohomology vanishes below the depth; Zariski descent for Hodge tests. -/

open _root_.Localization _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHPack.Function _root_.Function _root_.GRHPack.Ideal _root_.Ideal _root_.IsLocalizedModule _root_.GRHPack.LinearMap _root_.LinearMap _root_.MvPolynomial _root_.RingHom
  _root_.CategoryTheory.ConcreteCategory _root_.GRHPack.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.IsLocalization.Away _root_.RingTheory.Sequence

variable {k ι : Type} [CommRing k] {c : HodgeTest k} {n} [Fintype ι] {f : ι → c.baseAlg} {d}

/-- For a pair c = (R, M) over k and étale coordinates x_1, …, x_{2d} on R, the cohomology of
h_c with coefficients ⋀M and supports in the common zeros of the x_i − x_{d+i} vanishes in
degrees below d. -/
lemma hodge_vanishing_along_diagonal {x : _ → c.baseAlg} (hx : (polyEval x).Etale) (hn : n < d) :
  Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n) :=
  DepthVanishing.subsingleton_of_isWeaklyRegular _ (by simp [ofList, Set.range, algebraMap])
  (by simpa) (@.of_flat _ _ _ _ (_) (Flat.comp (.of_bijective (f := (bind₁ (append (X ∘ castAdd d
  - X ∘ natAdd d) (-X ∘ natAdd d))).1) (Involutive.bijective (by apply ·.induction_on <;> simp_all
  [forall_fin_add, -natAdd_eq_addNat]))) (Etale.iff_flat_and_formallyUnramified.1 hx).1)
  (.ofFn (X ∘ castAdd d)) ⟨fun i _ ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem ..).2 fun p h ↦ by
  rw [smul_eq_mul, mul_top, ofList, show {r | r ∈ _} = X '' castAdd d '' {j | j < i} by
    grind [List.mem_take_iff_getElem], mem_ideal_span_X_image] at *
  exact fun m _ ↦ (h (.single ⟨i, by grind⟩ 1 + m) (by simp_all)).imp (by simp; grind)⟩)

/-- Open covers are dense for Hodge cohomology: the coefficients (A,M) ↦ ⋀_A M satisfy Zariski
descent `HasZariskiDescent` for the rings A ⊕ M. -/
lemma hasZariskiDescent_hodgeCoeff : HasZariskiDescent (@HodgeTest.sqZeroExt k _ ⋙ forget₂ _ _)
  hodgeCoeff := fun Y U h X y ↦ ((span_eq_top_iff_finite _).1
  (ne_top_iff_exists_maximal.not_right.2 fun ⟨m, l, e⟩ ↦ (h X y m l).elim fun _ a ↦ a.1
  (e (subset_span a.2)))).elim fun s ⟨l, e⟩ ↦ (IsCohomDense.mono (U := someUnitLocus fun i : s ↦
  X.baseProj _) (fun _ g ↦ isCohomEquiv_someUnitLocus (by erw
  [← Set.image_eq_range (X.baseProj ≫ _), ← Ideal.map_span, e, Ideal.map_top])) fun _ _ ⟨i, u⟩ ↦
  l i.2 _ _ (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 u)).isCohomEquiv

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.Hodge.PointClass
attribute [-instance] _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesTateModule _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Class of a rational point in Hodge cohomology; independence of choices, excision,
sums. -/

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.Classical _root_.GRHPack.Function _root_.Function _root_.GRHPack.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.GRHPack.relFreeAb

seal H.map

attribute [local simp] Field.toIsField mem_offPoints_iff isOpenSub_offPoints ComesFromPoints

variable {k} [Field k] {X X' d e R R'} {U : Subfunctor X} {g m} {ξ :
  HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (.of k k)}

/-- For a chart with ring R and e coordinates, and f ∈ R^d, the universal point gives an
equivalence for Hodge coefficients from (h_{(R,R^e)}, locus where some f_i is a unit) to
(Spec R, locus where f generates the unit ideal). -/
lemma EtaleChart.isCohomEquiv_univPoint : ∃ μ : a.R ⟶ HodgeTest.sqZeroExt ⟨_, Fin e⟩,
  LeftInverse fst μ ∧ ∀ {d f S}, S = (@unimodular k _ d).preimage (pointMap ⟨f⟩) →
  ∃ h, IsCohomEquiv hodgeCoeff (map (U' := someUnitLocus (c := ⟨_, _⟩) f) (𝟙 _) h ≫ map (U :=
  S.whisker _) (pointMap ⟨μ⟩) le_rfl) := a.exists_univPoint.imp fun _ ⟨s, j⟩ ↦
  (forall_and.1 j).elim fun j _ ↦ ⟨s, @fun _ f _ e ↦ funext (s ∘' f) ▸ e ▸ ⟨fun _ _ ⟨i, h⟩ ↦
  projSpace.span_eq_top_of_isUnit i (isUnit_iff_isUnit_fst.2 h), Iff.mpr (IsCohomEquiv.comp_iff
  (isCohomEquiv_of_le _ (isCohomEquiv_someUnitLocus <| by apply unimodular.2 ·.baseProj ·.2)))
  (relFreeAb.excision _ .of_top_le (m := mono_of_app_injective j) rfl)⟩⟩

/-- Excision for Hodge cohomology: let u: X' → X be injective on points with open image, and let
every field-valued point outside the image lie in an open subfunctor contained in U. Then u
induces bijections Hdg^n(X, U) → Hdg^n(X', u⁻¹U) for all n. -/
lemma hodge_excision {u : X' ⟶ X} [Mono u] (ho : IsOpenSub (.range u)) (H : ∀ K, IsField K.1 →
  ∀ x ∉ Subfunctor.range u K, ∃ O, IsOpenSub O ∧ x ∈ O K ∧ O ≤ U) {U'} (e : U' = U.preimage u) :
  IsCohomEquiv hodgeCoeff (HodgeTest.sqZeroExt.whiskerLeft (map _ e.le)) := excision (U := U.whisker
  _) ((restrictAlong _).map u) (hasZariskiDescent_hodgeCoeff (isLocallyEverything_of_open_cover
  (byCases (by tauto) <| .imp (by tauto) ∘ H · · ·))) congr(.whisker $e _)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Crystalline.CrystallineEtale
attribute [-instance] _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instNeZeroNatE _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instAlgebraWittFqWittCFlat _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesTateModule _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.normLength_natCast_mul _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHPack.Lift.Chart.seriesEquiv_symm_z _root_.GRHPack.Lift.KummerChart.frobE_ne_zero _root_.GRHPack.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.Lift.tau_ne_zero _root_.GRHPack.Lift.thetaPhiInv_smul _root_.GRHPack.Lift.thetaPhiInv_succ _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.affineSpace.snoc _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.card_algHom_eq_finrank _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coefEnd_tmul _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.ellVal_ell _root_.GRHPack.ellVal_pow _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline (known
result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: A_max as Frobenius-twisted A_inf-algebra; map from O_C to A_max modulo divided powers.
Étale algebras lift along surjections; étale over perfect is perfect. Crystalline comparison is
bijective on algebras etale over a perfectoid torus. -/

noncomputable section

open _root_.GRHPack.Function _root_.Function _root_.Algebra _root_.RingHom _root_.Algebra.RingHom _root_.NeZero _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.Etale _root_.RingHom.Etale _root_.IsLocalization _root_.IsLocalization.Away
variable {p} [ThePrime p] (C D) [CommRing.{0} C] [CommRing.{0} D] [Algebra C D]

/-- Étale algebras lift along surjections: if C → D is onto with kernel I and B is étale over D,
there are an étale C-algebra T and a surjective C-algebra map T → B with kernel contained in
IT. -/
lemma exists_etale_lift B [CommRing B] [Algebra D B] [e : Etale D B] (s : Surjective
    (algebraMap C D)) : ∃ T : CommAlg C, Etale C T ∧ Nonempty (D ⊗[C] T ≃ₐ[D] B) := by
  algebraize [(algebraMap D B).comp (algebraMap C D)]
  simp [iff_isStandardSmoothOfRelativeDimension_zero] at *
  let ⟨_, _, _, _, P, d⟩ := e
  have : P.HasCoeffs C := ⟨by tauto⟩
  let Q := P.1.ofHasCoeffs C
  let e := P.tensorModelOfHasCoeffsEquiv C
  exact ⟨.of _ (Localization.Away Q.jacobian), ⟨_, _,
    _, .instSum, ⟨.comp (.localizationAway _ Q.jacobian) Q, by
      simp [algebraMap_isUnit, smul_def, -isUnit_map_iff]⟩,
    by simp_all +arith [Presentation.dimension]⟩, ⟨(tensorProductEquivTMulRight _ _ Q.jacobian
    _).trans (((atUnit _ _ _ (.of_map e (1 ⊗ₜ Q.jacobian) (@Q.jacobian_eq_jacobiMatrix_det .. ▸
    .mul (by simp) (P.aeval_jacobianOfHasCoeffs C ▸ P.2)))).symm.restrictScalars _).trans e)⟩⟩

/-- If C is a perfect ring with p = 0 and D is an étale C-algebra, then x ↦ x^p is bijective on
D. -/
lemma perfectRing_of_etale [Etale C D] [k : PerfectRing C p] (h : (p : C) = 0) : PerfectRing D p :=
  (k.pow ..).rec fun k ↦ pow_one p ▸ let := (frobPow (natCast_eq_zero_of_algebra h D) 1).toAlgebra
  let := @of_restrictScalars C D D _ _ _ _ (_) _ (by use by simp [smul_toAlgebra, smul_def, mul_pow,
    mul_assoc]) _ ((of_bijective k).stableUnderComposition (frobPow h 1) _ (etale_algebraMap.2 ‹_›))
  have := @Module.FaithfullyFlat.of_comap_surjective D D _ _ _ _ fun x ↦ ⟨x, by
    ext; exact x.2.pow_mem_iff_mem _ (pos _)⟩
  ⟨FaithfulSMul.algebraMap_injective .., fun _ ↦ (IsEffective.of_faithfullyFlat ..).1 (sub_eq_zero.2
    ((IsUnit.of_pow_eq_one (.trans congr($(show frobPow (natCast_eq_zero_of_algebra h _) 1 =
    (algebraMap D _).comp (lmul' D).1 by
    ext <;> simp <;> erw [← pow_one p, tmul_one_eq_one_tmul]; rfl) _)
    (by simp [lmul_elem, map_one])) out).mul_right_cancel (one_tmul_mul_elem _).symm))⟩

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.HodgeTate.HodgeTateMap
attribute [-instance] _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instNeZeroNatE _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instAlgebraWittFqWittCFlat _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesTateModule _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.normLength_natCast_mul _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHPack.Lift.Chart.seriesEquiv_symm_z _root_.GRHPack.Lift.KummerChart.frobE_ne_zero _root_.GRHPack.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.Lift.tau_ne_zero _root_.GRHPack.Lift.thetaPhiInv_smul _root_.GRHPack.Lift.thetaPhiInv_succ _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.affineSpace.snoc _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.card_algHom_eq_finrank _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coefEnd_tmul _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.ellVal_ell _root_.GRHPack.ellVal_pow _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.tensorPush_comp _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Hodge–Tate map in weight h: definition, naturality, scaling, multiplicativity. -/

open _root_.AddCommGrpCat _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.GRHPack.HodgeTatePair _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.TotalH _root_.GRHPack.TensorProduct _root_.TensorProduct

attribute [local simp] Functor.curryObj contractionPow H.smul_eq_push H.map H.push comp_assoc
  cup_comp_homClass_left

variable {p k} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)} {q h} (α :
  N' ⟶ N) (x : HodgeH N q) {n}

/-- For α: N' → N, the k-linear pull-back from total Ext(N∘B,F) to total Ext(N'∘B,F), where B is
(S,M) ↦ B_{S,M}. -/
noncomputable def PairH.map : PairH N →ₗ[k] PairH N' :=
  ⟨(pullbackAlong (pairAlg.whiskerLeft α)).toAddHom, comp_smul⟩

variable {a b} [HasFlatValues N] {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x :
  HodgeH N a) (y : HodgeH N' b) (e : b + a = n)

/-- For y in total Ext(L,F), the k-linear map x ↦ x × y from total Ext(M,F) to total Ext(M ⊗
L,F): external product followed by multiplication in F. -/
noncomputable def HodgeTatePair.cross (y : TotalH L scalarCoeff) :
  TotalH M scalarCoeff →ₗ[k] TotalH (abTensor M L) scalarCoeff := ⟨⟨(·.cup y |>.comp (.homClass
  (toTest.whiskerLeft (PadicTest.genericAlg ⋙ forget₂ ..).mulPairing))), by simp [TotalH.cup]⟩,
  by simp [smul_eq_comp]; intros; repeat erw [← homClass_comp]
     congr 2; exact abTensor_hom_ext fun _ _ _ ↦ congrArg _ (smul_mul_assoc ..)⟩

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicHodge.WachKisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.normLength_natCast_mul _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.KummerChart.frobE_ne_zero _root_.GRHPack.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHPack.PadicTest.ker_theta _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.card_algHom_eq_finrank _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coefEnd_tmul _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.ellVal_ell _root_.GRHPack.ellVal_pow _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Kisin lattice of a period matrix is free and dense up to p-powers. -/

attribute [-instance] Subalgebra.moduleLeft

namespace Lift

open _root_.GRHPack.Ainf _root_.GRHPack.BPlus _root_.Fintype _root_.RingHom _root_.Function _root_.Algebra _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Amax _root_.Fact _root_.GRHPack.Ideal _root_.Ideal
variable {p} [ThePrime p] {d : Type} (c : Chart) [Fintype d] (U : Matrix d d BPlus) (h : ℕ) (v :
  Ainfˣ)

namespace Chart

attribute [local simp] mul_assoc mul_pow funext_iff pow_add mulVec_sum smul_sub
attribute [local simp↓] mulVec_smul E_ne_zero dotProduct_smul extendToBPlus_ainfToBPlus
  extendToBPlus_mul mulVec_sub Units.smul_def

lemma exists_p_pow_mul_mem_amaxImage {e} (he : e ∣ mu) : ∃ k, ∀ {y w}, U *ᵥ y = e ^ h • w →
  (∀ i, y i ∈ amaxImage) → ∀ i, p ^ k * w i ∈ amaxImage :=
  (IsLocalization.exist_integer_multiples_of_finite (.powers (p : Amax)) U.uncurry).rec fun ⟨_, k,
  rfl⟩ hk ↦ ⟨_ + k, fun e hy i ↦ by simpa using amaxImage.p_pow_mul_mem_of_dvd_mu he (by
    erw [← mul_smul_comm, ← Pi.smul_apply, ← e, Finset.mul_sum]
    simpa [smul_def] using! sum_mem fun j _ ↦ mul_mem (hk (i, j)) (hy j))⟩

end Chart
end Lift

end GRHPack


