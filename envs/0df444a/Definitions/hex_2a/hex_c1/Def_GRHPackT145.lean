-- Prove2me | Definitions.hex_2a.hex_c1.Def_GRHPackT145
-- name    : GRHPackT145
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:36:19.699376+00:00
-- url     : https://prove2.me/theorems/2ac1a45a-9a23-5dc0-b0d3-e653e1fbf198
-- title:
--   Definitions bundle GRHPackT145 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 33 declarations of that development: 18 definitions, 1 instance and 14 theorems. The definitions and types are `GRHPack.Envelope`, `GRHPack.IsBijOnCompletion`, `GRHPack.IsLine`, `GRHPack.PadicTest.twist`, `GRHPack.RootSystemsAreLines`, `GRHPack.TimesBNat`, `GRHPack.TimesBNat.fst`, `GRHPack.TimesBNat.incl`, `GRHPack.TimesBNat.natWithShift`, `GRHPack.TimesBNat.shiftEnd`, `GRHPack.epsNonneg`, `GRHPack.frobModPd`, `GRHPack.moduleCompletion`, `GRHPack.preEnvelope`, `GRHPack.rootSystems`, `GRHPack.rootSystems.atOne`, `GRHPack.rootSystemsAt`, `GRHPack.underlyingSet`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.ProperBaseChange.ValuativeDensity`, `Lib.General.Algebra.TensorCohomology`, `Lib.General.Geometry.ProperSchemes`, `Lib.PadicComparison.Completion.RootSystems`, `Lib.PadicComparison.Crystalline.TestGenericFibre`, `Lib.PadicComparison.Descent.ReductionModP`, `Lib.PadicComparison.Descent.TestCover`.
--
--   **Imports.** It imports the bundles `GRHPackT121`, `GRHPackT126` and `GRHPackT127` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT164`, `GRHPackT165` and `GRHPackT185`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT145 (084d7dbd-b454-5556-82af-e57a51f584d7).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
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
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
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
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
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
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Functor
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Intervals
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.GaloisField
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
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.RootSystem.Defs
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
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_02.hex_c9.Def_GRHPackT121
import Definitions.hex_fd.hex_f8.Def_GRHPackT126
import Definitions.hex_39.hex_5c.Def_GRHPackT127

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Descent.ReductionModP
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraBcrisBdR _root_.GRHPack.instAlgebraBcrisOfBPlus _root_.GRHPack.instAlgebraBdROfBdRPlus _root_.GRHPack.instAlgebraPadicAlgClBdRPlus _root_.GRHPack.instAlgebraPadicBPlus _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAwayBPlusCastAinfMuBcris _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCharZeroAmax _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulAinfBPlus _root_.GRHPack.instFaithfulSMulBdRPlusOfBPlus _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsDiscreteValuationRingBdRPlus _root_.GRHPack.instIsDomainAmax _root_.GRHPack.instIsDomainBPlus _root_.GRHPack.instIsDomainBcris _root_.GRHPack.instIsDomainBdRPlus _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerBcrisBdR _root_.GRHPack.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHPack.instIsScalarTowerPadicIntPadicBPlus _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClassFrobGalAinfAmax _root_.GRHPack.instSMulDistribClassFrobGalAinfBPlus _root_.GRHPack.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHPack.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHPack.instSMulDistribClassGpBcrisBdR _root_.GRHPack.instSMulDistribClassGpBdR _root_.GRHPack.instSMulDistribClassGpBdRPlus _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isLocalGalois_padic _root_.GRHPack.isLocalizationAway_p_bPlus _root_.GRHPack.isOpen_ker_cycCharMod _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: p-adic tests, their tilts, Witt and completion functors, base change of coefficients.
Locally constant functions on Spec, flatness over Bezout domains, torsion-free tensors, Witt
vectors. -/

noncomputable section

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHPack.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.GRHPack.Ideal _root_.Ideal _root_.AdicCompletion _root_.WittVector _root_.ModuleCat _root_.GRHPack.H
variable {C C'} [Category C] [Category C'] {S : Type} [CommRing S] (p) [ThePrime p] (T M : Type)
  [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M]
  (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

variable {Φ}

variable (S) [Algebra Ainf T]

namespace PadicTest

variable {p} (c : PadicTest)

/-- For g in G_p, the endofunctor of p-adic tests that keeps the ring S and precomposes its
structure map O_C → S with the action of g. -/
def twist (g : Gp p) : PadicTest ⥤ PadicTest :=
  .mk (⟨_, _, ·.structureMap.comp (MulSemiringAction.toRingHom _ _ g)⟩) (⟨_, ·.2 ∘' _⟩)

end PadicTest

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.General.Algebra.TensorCohomology
attribute [-instance] _root_.GRHPack.EtaleChart.mono_pointMap _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHPack.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesCompAddCommGrpCat _root_.GRHPack.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHPack.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoFunctorAbProd _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.HodgeH.baseChange_map _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TotalH.comp_id _root_.GRHPack.TotalH.map_of _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Flat change of coefficients in Ext cohomology is a map of delta-functors. -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Function _root_.Module _root_.Module.Flat _root_.CategoryTheory.Abelian.Ext _root_.GRHPack.H _root_.GRHPack.Comparison _root_.GRHPack.LongExactSeq _root_.Functor _root_.GRHPack.CategoryTheory.Functor _root_.CategoryTheory.Functor
variable {C C'} [Category C] [Category C'] {S T M} [CommRing S] [CommRing T] [Algebra S T]
  [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M] {Φ : C ⥤ ModuleCat S} {Φ' φ}
  {N K : AbFunctor C} {N' : AbFunctor C'} {n} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

lemma baseChangeMap_pull x : baseChangeMap T M _ _ n ((pullₗ β α n).lTensor M x) = pullₗ
    (by exact whiskerRight β (tensorWith T M)) α n (baseChangeMap T M N Φ n x) := by
  induction x <;> simp_all; symm; apply pull_push ⟨φ, _⟩; rfl

lemma hasFlatBaseChange_reprFunctor (A : C) :
  FP (freeAb (reprBy A)) := by simp [FP, Ten.freeAb_reprBy]

variable {β α D} [Category D] {Ψ : C ⥤ D}

lemma Comparison.IsBijective.baseChangeMap_bijective_iff (H : (ofModuleHom φ β).IsBijective α) [Flat
  S M] (h : FP N) : AllBijective (baseChangeMap T M N' Φ' ·) ↔ CoeffCompBij β α (_root_.GRHPack.tensorWith T
  M) := forall_congr' fun n ↦ (bijective_iff_of_comm_sq (by apply baseChangeMap_pull)
  (map_bijective bijective_id (H n)) bijective_id).symm.trans ((h ..).of_comp_iff _)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.ProperBaseChange.ValuativeDensity
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHPack.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesCompAddCommGrpCat _root_.GRHPack.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoFunctorAbProd _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.HodgeH.baseChange_map _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TotalH.comp_id _root_.GRHPack.TotalH.map_of _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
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

section

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.Function _root_.FreeAbelianGroup _root_.AddCommGrpCat
variable (C) {C'} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'} {U}

/-- For a category C, the product category C × Bℕ, where Bℕ is the one-object category whose
endomorphism monoid is the additive natural numbers. -/
abbrev TimesBNat := C × SingleObj (Multiplicative ℕ)

/-- The projection functor from the product category C × Bℕ to its first factor C. -/
abbrev TimesBNat.fst : TimesBNat C ⥤ C := .mk (·.1) (·.1)

/-- The functor C → C × Bℕ sending an object A to (A, ∗) and a morphism f to (f, identity). -/
abbrev TimesBNat.incl : C ⥤ TimesBNat C := .mk (·, ⟨⟩) (·, 𝟙 _)

open _root_.GRHPack.TimesBNat _root_.CategoryTheory.Abelian.Ext _root_.GRHPack.Comparison _root_.GRHPack.freeAb _root_.CategoryTheory.ShortComplex _root_.GRHPack.LongExactSeq _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.CartesianMonoidalCategory _root_.AddChar
variable {C} (Y : TimesBNat C ⥤ Type 1)

/-- The functor on C × Bℕ represented in the factor Bℕ: the set ℕ, constant on C, with the
generator acting by the shift. -/
abbrev TimesBNat.natWithShift : TimesBNat C ⥤ Type 1 := .mk (·.2) (·.2) ⋙ uliftCoyoneda ⟨⟨⟩⟩

/-- For a set-valued functor Y on C × Bℕ and a natural number k, the endomorphism of the
restriction of Y to C given at A by Y(id_A, k). -/
def TimesBNat.shiftEnd : AddChar ℕ (End (incl C ⋙ Y)) :=
  toMonoidHomEquiv.2 ((Y.curryObj.flip.mapEnd _).comp (SingleObj.toEnd _).toMonoidHom)

variable {Y} (F) in /-- the cohomology of U is that of the homotopy quotient Y -/

abbrev IsLine (a : Y ⟶ TimesBNat.fst C ⋙ U) := IsBijective (.restrict _ F) (freeAbMap a)

/-- For a set-valued functor X on C, the projection X(A) × ℕ → X(A) induces bijections from
Hⁿ(X, F) to the cohomology of X × ℕ on C × Bℕ, ℕ acting by translation, with coefficients F
pulled back. -/
lemma TimesBNat.isBijective_induced {X} : IsLine F (SemiCartesianMonoidalCategory.fst (fst C ⋙ X)
  natWithShift) := HasUnivPoints.isBijective (⟨⟨·, ⟨⟩⟩, ⟨·, ⟨.zero⟩⟩, 𝟙 _, by aesop,
  fun _ _ f e ↦ ⟨(f, _), ⟨congr(($e.symm, _)), by simp⟩, by bound⟩, by simpa using! bijective_id⟩)

end

section

open _root_.Algebra.TensorProduct _root_.AddMonoidAlgebra _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CharP _root_.Fact _root_.Function _root_.GRHPack.Ideal _root_.Ideal _root_.PerfectClosure
  _root_.Polynomial _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.CategoryTheory.Limits _root_.Ideal.Quotient

attribute [-instance] instCharZeroOfIsSemireal instCoeTCOfCoe

variable {p} (S) [CommRing.{0} S]

variable {S}
  [ThePrime p]
  (h : (p : S) = 0)
  (B)
  [CommRing.{0} B]
  [Algebra S B]

/-- Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
constant term: S[T, T⁻¹] = S[T] + T⁻¹ S[T⁻¹], that is, H¹(ℙ¹, 𝒪) = 0. -/
lemma laurent_split : Surjective fun (P, Q) ↦ @toLaurent S _ P + LaurentPolynomial.invert
    (X * Q).toLaurent := (·.induction_on' (fun _ _ ⟨x, a⟩ ⟨y, b⟩ ↦ ⟨x + y, by grind⟩)
    (·.rec (⟨⟨monomial · ·, 0⟩, by simp⟩) (⟨⟨0, monomial · ·⟩, by simp [Int.negSucc_eq]⟩)))

end

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.General.Geometry.ProperSchemes
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A proper scheme has closed diagonal and valuative lifting from one affine atlas. -/

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.CommRingCat _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.terminal _root_.GRHPack.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.TopologicalSpace
  _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.Set _root_.CategoryTheory.Limits.Cofan.IsColimit _root_.AlgebraicGeometry.IsOpenImmersion _root_.Fintype _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod
variable {X R} (s : X ⟶ Spec R)

/-- For X proper over Spec R there is a morphism a: Spec T → X, locally of finite type, through
which every morphism Spec O → X factors, for all rings O satisfying `IsComparableRing`. -/
lemma exists_finiteType_atlas [IsProper s] : ∃ T a, @LocallyOfFiniteType _ X a ∧ ∀ O,
    IsComparableRing (@id (carrier O)) → ∀ z, ∃ u, @map T O u ≫ a = z :=
  let U := X.affineCover.finiteSubcover (H := QuasiCompact.compactSpace_of_compactSpace s)
  ⟨_, inv (toSpecΓ _) ≫ Sigma.desc U.f, locallyOfFiniteType_comp (hg :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc inferInstance) .., fun O h z ↦ by
  choose m M l using fun x : Spec O ↦ exists_le_maximal _ x.2.1
  choose g n k using (exists_range_iff.1 <| isTopologicalBasis_basic_opens.isOpen_iff.1
    (z ⁻¹ᵁ Hom.opensRange _).2 ⟨_, M · |>.isPrime⟩ (U.covers _))
  choose e n h d using (exists_idempotent_dvd_of_notMem h (M _) <| n ·)
  let C x : Clopens (Spec O) := isIdempotentElemEquivClopens ⟨_, h x⟩
  have ⟨t, _⟩ := finite_cover_nhds (C · |>.isOpen.mem_nhds (by tauto))
  choose g l _ D using exists_disjointed_le (t.restrict C)
  have ⟨c⟩ := nonempty_isColimit_cofanMk_of (Opens.ι <| g · |>.toOpens)
    (by simp_all [Clopens.ext_iff, iUnion_subtype]) (D.mono (by simp [← Opens.coe_disjoint]))
  use preimage (desc c (fun x ↦ lift _ (Opens.ι _ ≫ z) (range_subset_iff.2 (k _ <| l x ·.2 ∘
    mem_of_dvd _ (d x))) ≫ Sigma.ι ..) ≫ toSpecΓ _), hom_ext c _ _ (by simp [-cofan_mk_inj]; simp)⟩

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Completion.RootSystems
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.EtaleChart.mono_pointMap _root_.GRHPack.HasAtlas.isChartCovered _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHPack.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasFlatValuesCompAddCommGrpCat _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHPack.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoFunctorAbProd _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSepFunctorTensorObjFunctorCommAlgType _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothCarrierR _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.HodgeH.baseChange_map _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_map_structureMap _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.structureMap _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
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

lemma IsCompleteTorsionFree.isSMulRegular_natCast (h : IsCompleteTorsionFree B) :
  IsSMulRegular B (p : S) := fun _ _ e ↦ h.1 (mod_cast e)

open _root_.AdicCompletion _root_.Submodule.Quotient _root_.GRHPack.LinearMap _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHPack.Comparison _root_.LinearEquiv

/-- The map j: X → E is bijective modulo every p^k: each y is some j(x) modulo p^k E, and j(x) ∈
p^k E implies x ∈ p^k X. -/
abbrev IsBijOnCompletion (p : ℕ) (j : X →ₗ[W] E) := Bijective (map (span {↑p}) j)

section

omit [ThePrime p]

lemma IsBijOnCompletion.of_dvd_sub_of_pow_dvd {C} [CommRing C] [Algebra S C] (κ : B →ₐ[S] C) (h :
  ∀ y, ∃ x, ↑p ∣ y - κ x) (k : ∀
  n x, (p : C) ^ n ∣ κ x → (p : B) ^ n ∣ x) : IsBijOnCompletion p κ.toLinearMap := by
  use fun _ _ e ↦ AdicCompletion.ext fun n ↦ Function.Injective.of_ker
    (κ.toLinearMap.reduceModIdeal (span {(p : S)} ^ n)) ?_ (congrArg (·.1 n) e),
    map_surjective_of_mkQ_comp_surjective ?_ <;> rintro ⟨⟩ <;> simp_all [quot_mk_eq_mk,
    Submodule.Quotient.eq, span_singleton_pow, mem_span_singleton, dvd_sub_comm]

lemma isBijOnCompletion_completion :
  IsBijOnCompletion p (toAlgHom S B (PadicCompletion B p)).toLinearMap :=
  .of_dvd_sub_of_pow_dvd _ (by simpa using! exists_approx · 1) fun _ _ ↦ pow_dvd_iff.1

/-- Let the W-linear map j: X → E be bijective modulo every power of p, and let the W-module Y
be p-adically complete. Then every W-linear map X → Y extends uniquely along j to a W-linear
map E → Y. -/
lemma IsBijOnCompletion.linearMap_comp_bijective {j : X →ₗ[W] E} (h :
  IsBijOnCompletion p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
  Bijective (· ∘ₗ j : (E →ₗ[W] Y) → _) := bijective_iff_has_inverse.2 ⟨fun g ↦ (ofLinearEquiv
  ..).symm.1 ∘ₗ (AdicCompletion.map _ g ∘ₗ (ofBijective _ h).symm.1).restrictScalars _ ∘ₗ of .., by
  constructor <;> intro <;> ext <;> simp [← map_of, ← AdicCompletion.map_comp_apply, symm_apply_eq]⟩

/-- If an additive map q on the p-adic completion of a ring B is onto with kernel the multiples
of p, the same holds for its composite with the natural map from B. -/
lemma IsReductionMod.comp_algebraMap {q : PadicCompletion B p →+ X} (h : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B _).toAddMonoidHom) := ⟨h.1.forall.2
  (exists_approx · 1 |>.imp (by simp_all [dvd_def, sub_eq_iff_eq_add, IsReductionMod, Exact])),
  (by simpa [h.2 _, dvd_def, eq_comm] using @pow_dvd_iff _ _ ↑p 1 ·)⟩

end

variable (S p)

/-- The functor sending an S-module to its p-adic completion. -/
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  .mk _ (ofHom <| .restrictScalars _ <| map (span {↑p}) ·.1)

instance instAdditiveModuleCatModuleCompletion : (moduleCompletion S p).Additive := ⟨hom_ext (map_ext'' _ rfl)⟩

end

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHPack.PadicTest _root_.Perfection _root_.Equiv _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHPack.TimesBNat
  _root_.PreTilt _root_.CategoryTheory.SingleObj _root_.CategoryTheory.Limits.SingleObj

variable {p} [ThePrime p] {C} [Category C] (F : AbFunctor C) (ψ : C ⥤ CommAlg OC)

/-- The character s ↦ ε^s of ℚ≥0 with values in O^♭, the restriction of the chosen character
`epsPow` of ℚ. -/
abbrev epsNonneg := epsPow.comp NNRat.coeHom.toAddMonoidHom.toMultiplicative

/-- The functor sending a commutative O_C-algebra to its underlying set, lifted one universe. -/
abbrev underlyingSet := forget (CommAlg OC) ⋙ uliftFunctor

/-- The functor on O_C-algebras times Bℕ sending A to the characters ℚ≥0 → A; the map (f, k)
applies f, then multiplies by the k-th power of a ↦ (ε^a)^♯. -/
def rootSystems : TimesBNat (CommAlg OC) ⥤ Type 1 := by refine ⟨(ULift <| _ →* ·.1), fun f ↦
  ↾(⟨((algebraMap ..).1.comp (untilt.comp epsNonneg) * ·)^[f.2.toAdd] <| .comp f.1.hom ·.1⟩),
  ?_, ?_⟩ <;> intros <;> ext <;> simp [id_as_one, comp_as_mul, @toAdd_mul ℕ, pow_add]; ring

/-- The natural map, on O_C-algebras times Bℕ, sending a character ℚ≥0 → A to its value at 1. -/
def rootSystems.atOne : rootSystems ⟶ fst _ ⋙ underlyingSet := ⟨fun _ ↦ ↾(⟨·.1 (.ofAdd 1)⟩), by
  intros; ext; simp [rootSystems]; erw [ULift.up_inj, MonoidHom.mul_apply]; aesop⟩

/-- For y in ψ(A), the functor on C × Bℕ of pairs: a map f: A → B and a character r of ℚ≥0 in
ψ(B) with r(1) = ψ(f)(y). -/
abbrev rootSystemsAt {A} y := fibreProd ((ψ.prod (𝟭 _)).whiskerLeft rootSystems.atOne)
    ((fst C).whiskerLeft (@pointMap _ _ (ψ ⋙ _) A y))

/-- For every object A and unit y of ψ(A), the root systems of y (`rootSystemsAt`), modulo the
action of ℕ, have the cohomology of Hom(A, −) with coefficients F. -/
abbrev RootSystemsAreLines := ∀ A (y : (ψ ⋙ underlyingSet) A), IsUnit y.1 →
  IsLine F (Y := rootSystemsAt ψ y) (fibreProd.snd ..)
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Crystalline.TestGenericFibre
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.EtaleChart.mono_pointMap _root_.GRHPack.HasAtlas.isChartCovered _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSepFunctorTensorObjFunctorCommAlgType _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothCarrierR _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.HodgeH.baseChange_map _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_map_structureMap _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.structureMap _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Completed divided power envelope, its universal property, lifts from perfect rings and
Witt vectors. -/

noncomputable section

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.GRHPack.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHPack.Nat _root_.Nat _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Perfection
  _root_.WittVector _root_.IsScalarTower _root_.nonZeroDivisors _root_.AlgHom _root_.DFunLike
variable {p} [hp : ThePrime p] {S T} [CommRing S] [CommRing T] [Algebra S T] {x M} [CommMonoid M]
  [PerfectRing M p] (h : IsCompleteTorsionFree S) (E : CrysTest S)

/-- For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
the ideal of elements with divided powers. -/
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p := lift _ (.comp (frobenius
  ..) (mk _)) fun _ h ↦ (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' .refl).natCast.trans (h p))

omit [ThePrime p] in
/-- If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X). -/
lemma IsBijOnCompletion.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W) (c :
  IsBijOnCompletion p κ.hom.toLinearMap) (d : IsAdicComplete (span {(p : X)}) X) :
  Bijective (κ ≫ · : (W ⟶ X) → _) := have := isAdicComplete_over_base (S := S) d
  ⟨fun _ _ e ↦ hom_ext (toLinearMap_injective (c.linearMap_comp_bijective.1 congr($e.1))),
    (c.linearMap_comp_bijective.2 ·.1.toLinearMap |>.elim fun G
    e ↦ have m x := @c.linearMap_comp_bijective.1 (G ∘ₗ .mulLeft _ x) (G x •
    G); by simp [ext_iff] at *; use ofHom (.ofLinearMap G (by grind [e 1]) (m · fun t ↦
      by rw [mul_comm, m, mul_comm]; simp_all [← map_mul])), by bound)⟩

variable (S) (J : Set T)

/-- For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
x in J and n ≥ 0. -/
def preEnvelope := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n)}

/-- The divided power envelope of T along J: the p-adic completion of `preEnvelope`, as a
p-torsion-free p-complete S-algebra. -/
abbrev Envelope : CrysTest S := ⟨.of S (PadicCompletion (preEnvelope J) p),
  isCompleteTorsionFree_completion fun _ _ h ↦ Subtype.ext
  (((isUnit_of_invertible ↑p).map includeRight).mul_left_cancel (by simpa using congr($h.1)))⟩

/-- For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
lies in 𝔡(E): n! divides its n-th power for every n. -/
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) : algebraMap T (Envelope S J) x ∈ pdIdeal _ :=
  pdIdeal_le_comap (algebraMap (preEnvelope J) _)
  (⟨⟨_, subset_adjoin ⟨x, hx, ·, rfl⟩⟩, by ext; simp [natCast_def']⟩)

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicComparison.Descent.TestCover
attribute [-instance] _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraBcrisBdR _root_.GRHPack.instAlgebraBcrisOfBPlus _root_.GRHPack.instAlgebraBdROfBdRPlus _root_.GRHPack.instAlgebraPadicAlgClBdRPlus _root_.GRHPack.instAlgebraPadicBPlus _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAwayBPlusCastAinfMuBcris _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCharZeroAmax _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulAinfBPlus _root_.GRHPack.instFaithfulSMulBdRPlusOfBPlus _root_.GRHPack.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDirectedOrderCoeffRing _root_.GRHPack.instIsDiscreteValuationRingBdRPlus _root_.GRHPack.instIsDomainAmax _root_.GRHPack.instIsDomainBPlus _root_.GRHPack.instIsDomainBcris _root_.GRHPack.instIsDomainBdRPlus _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerBcrisBdR _root_.GRHPack.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHPack.instIsScalarTowerPadicIntPadicBPlus _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClassFrobGalAinfAmax _root_.GRHPack.instSMulDistribClassFrobGalAinfBPlus _root_.GRHPack.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHPack.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHPack.instSMulDistribClassGpBcrisBdR _root_.GRHPack.instSMulDistribClassGpBdR _root_.GRHPack.instSMulDistribClassGpBdRPlus _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isLocalizationAway_p_bPlus _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.BPlus.isUnit_p _root_.GRHPack.BPlus.iterate_frobEnd_algebraMap _root_.GRHPack.BdR.smul_algebraMap_qpBar _root_.GRHPack.BdRPlus.isUnit_iff _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.norm_le_one _root_.GRHPack.IsClassFunction _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.Lift.iterate_frobEnd_teichmuller _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.p_mul_X _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.thetaAmax_algebraMap _root_.GRHPack.thetaBPlus_ainf _root_.GRHPack.thetaBPlus_algebraMap_Amax _root_.GRHPack.thetaBdR_ainf _root_.GRHPack.thetaBdR_algebraMap_BPlus _root_.GRHPack.thetaBdR_algebraMap_qpBar _root_.GRHPack.thetaBdR_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: One test covers all points; dévissage from representables to affinely covered
functors. -/

open _root_.Function _root_.Pi _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.GRHPack.Envelope _root_.Filter _root_.GRHPack.Ideal _root_.Ideal _root_.IsLocalization _root_.Quot _root_.GRHPack.Ten _root_.GRHPack.PadicTest
  _root_.ValuationRing _root_.CategoryTheory.Limits _root_.CategoryTheory.ShortComplex _root_.GRHPack.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Ideal.Quotient

attribute [-simp] Nat.cast_eq_zero isUnit_map_iff

variable {p} [ThePrime p] {C} [Category C] {A} [CommRing A] {ι : C ⥤ CommAlg A} [ι.Full]

omit [ThePrime p] in
/-- If B is p-torsion-free and m is a prime ideal of B containing p, there are a cell W
(`IsCell`) and a ring map B → W sending every element of m to a non-unit. -/
lemma exists_cell_over {B} [CommRing.{0} B] {m} (_ : IsPrime m) (h : IsSMulRegular B p)
    (hp : ↑p ∈ m) : ∃ W, ∃ (_ : CommRing W) (_ : IsCell p W) (y : B →+* W),
  ∀ z ∈ m, ¬IsUnit (y z) := let L := Localization.AtPrime m
  have ⟨U, g, l⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap L (AlgebraicClosure
    (Classical.arbitrary (PrimeSpectrum (FractionRing L))).1.ResidueField))
  let G := (hyperfilter ℕ).Germ U
  let γ : _ →+* G := Germ.coeRingHom _
  have Q : Surjective γ := exists_rep
  have N z hz (u : γ _ ∣ 1) := (AtPrime.isUnit_to_map_iff L m z).1 (l.1 _ (isUnit_of_dvd_one
    ⟨_, (Germ.coe_eq.1 (Q.exists.1 u).choose_spec).exists.choose_spec⟩)) hz
  have : PreValuationRing G := ⟨Q.forall₂.2 fun _ _ ↦ (skolem.1 (.of_forall fun _ ↦
    cond _ _)).imp' γ fun _ ↦ .imp sound sound ∘ Ultrafilter.eventually_or.1⟩
  let π := algebraMap _ (PadicCompletion G p)
  have S : Surjective π := AdicCompletion.of_surjective_iff.2 (Set.pair_eq_singleton _ ▸ by
    apply isPrecomplete_of_shiftDiff_surjective <;> exact Q.comp_left.forall.2 fun c ↦ ⟨(γ fun k ↦
      List.Ico · k |>.foldr (c · k + p * ·) 0), funext fun n ↦ sound (Nat.hyperfilter_le_atTop
      ((eventually_gt_atTop n).mono (by simp_all [List.Ico.eq_cons])))⟩)
  have r := @isSMulRegular_completion G _ G _ _ p (Q.forall₂.2 fun _ _ e ↦
    sound ((Germ.coe_eq.1 e).mono fun _ e ↦ Subtype.ext (((map_units (FractionRing L) ⟨_,
    map_nonZeroDivisors_le m.primeCompl L ⟨_, by simpa [mem_nonZeroDivisors_iff_left] using
    (@h · 0), rfl⟩⟩).map (algebraMap ..)).mul_left_cancel (by simpa using congr($e.1)))))
  have := S.preValuationRing π.toMulHom
  have := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨⟨or_iff_not_imp_right.2 ∘ fun e h ↦
    eq_zero_of_forall_pow_dvd fun n ↦ (dvd_total ..).resolve_right fun ⟨_, d⟩ ↦ h (r.pow n
    (by simp_all [mul_right_comm]))⟩, _ ^ 1, π 1, (N p hp <| by simpa using pow_dvd_iff.1 ·.dvd)⟩
  ⟨_, _, @.mk _ _ _ _ ⟨⟩ isAdicComplete (((IsTest.pi).of_surjective Q).of_surjective S)
    (r.ne one_ne_zero ∘ by simp), π.comp (γ.comp
    (.pi fun _ ↦ .comp (.codRestrict _ _ g) _)), (N · · <| S.isLocalHom.1 _ · |>.dvd)⟩

end GRHPack


