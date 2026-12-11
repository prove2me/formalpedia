-- Prove2me | Definitions.hex_91.hex_cd.Def_GRHPackT134
-- name    : GRHPackT134
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:35:08.021022+00:00
-- url     : https://prove2.me/theorems/91cdc625-a509-57a1-8c08-ccea1e3ba10c
-- title:
--   Definitions bundle GRHPackT134 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 24 declarations of that development: 1 definition and 23 theorems. The definitions and types are `GRHPack.idelesPowAt`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.Global.Avatars`, `Lib.ClassField.Global.NormTheorems`.
--
--   **Imports.** It imports the bundles `GRHPackT117` and `GRHPackT118` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT151`, `GRHPackT153`, `GRHPackT154`, `GRHPackT157`, `GRHPackT158` and `GRHPackT171`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT134 (59e52211-3562-5ae5-b7e5-6d1f2a819245).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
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
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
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
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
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
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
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
import Mathlib.MeasureTheory.Group.FundamentalDomain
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
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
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
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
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
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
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
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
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
import Definitions.hex_ea.hex_c6.Def_GRHPackT117
import Definitions.hex_92.hex_d8.Def_GRHPackT118

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.QuadField.instNumberFieldSubtypeComplexMemIntermediateFieldRat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.block_val _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Global class field theory, covering Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, real places are handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, and the auxiliary character is chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

Analytic second inequality for norm index; primes of degree one in every coset. Global Artin map as
product of local symbols: continuity, norm compatibility, splitting of places.
Albert–Brauer–Hasse–Noether: locally trivial Brauer classes vanish; Artin symbol kills norms. -/

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.AddChar _root_.GRHPack.QZChar _root_.DFunLike _root_.GRHPack.DiscreteModule _root_.GRHPack.Finset _root_.Finset Fint _root_.Function _root_.IsGalois
  _root_.Module _root_.MulSemiringAction _root_.NeZero _root_.QuotientGroup _root_.GRHPack.SUnit _root_.GRHPack.Subgroup _root_.Subgroup _root_.IsDedekindDomain.HeightOneSpectrum

variable {K L} [Field K] [Field L] [NumberField K] [NumberField L] {W : Subgroup (𝔸f K)ˣ}

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K] {A :
  ClosurePlace} {v : FinPlace K} (χ : QZChar Γ) {L : Type*} [Field L] [EmbeddedNumberField L]
  [Algebra K L] (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (U :
  Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

variable {U}

/-- For A lying over v and a character χ of Γ, the image of K_v^× under χ∘Art_v equals the image
under χ of the decomposition group of A. -/
lemma IsPlaceOver.range_abelianLift_artinAt : ((abelianLift χ).comp (artinAt Γ v)).range =
  (decompGroup Γ A).map (toHom χ) :=
  le_antisymm (fun _ ⟨_, e⟩ ↦ e ▸ ⟨_, by simp, congr(abelianLift χ $((h.artinAt_eq_of_localArtin_eq
  (Quot.out_eq _).symm).symm))⟩) (Set.forall_mem_image.2 (h.denseRange_localArtin.exists_mem_open
  ((continuous_abelianLift _).1 {_} ⟨⟩) ⟨⟦⟨·, ·⟩⟧, rfl⟩ |>.imp (h.abelianLift_artinAt χ · ▸ ·)))

lemma IsPlaceOver.artinAt_trivial_iff_decompGroup_le : (∀ x, abelianLift χ (artinAt Γ v x) = 1) ↔
  decompGroup Γ A ≤ ker χ := by
  simp [← Subgroup.map_eq_bot_iff, ← h.range_abelianLift_artinAt, SetLike.ext'_iff]

/-- Let A lie over v, χ be trivial on the inertia group of A and φ an arithmetic Frobenius at A.
Then χ(Art_v x) = −ord_v(x)·χ(φ) for x ∈ K^×. -/
lemma IsPlaceOver.abelianLift_artinAt_of_unramified (c : inertiaGroup Γ A ≤ ker χ) {φ} (hφ :
  IsFrob A v.q φ) x : abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) =
  .ofAdd (-(-(v.valuation K x).log • χ.1 φ)) := (h.exists_localArtin_eq (inv_inv φ ▸ hφ) 1).elim
  fun z F ↦ by simpa [h.artinAt_eq_of_localArtin_eq F.2, mul_inv_eq_one] using
  ((h.artinAt_units_trivial_iff_unramified χ).2 c (_ * z ^ (_ : ℤ))
    (by simp_all [ideleAt, WithZero.exp_neg]))

omit h

open _root_.Set in
lemma QZChar.eventually_artinAt_eq_one : ∀ᶠ a in nhds 1, a ∈ idelesUnitOff ∅ ∧ ∀ v,
  abelianLift χ (artinAt Γ v (ideleAt v a)) = 1 := .mono (((isOpen_idelesUnitOff _).inter
  (Finite.isOpen_biInter (finite_ramified (isOpen_ker χ)) fun v _ ↦ (continuous_iff_isOpen_ker.1
  (continuous_hom_locField_units _) χ).preimage_of_continuous)).mem_nhds (by simp)) fun a ⟨h, H⟩ ↦
  ⟨h, fun v ↦ by_cases (fun n ↦ (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_unramified χ).2
  (n _ v.isPlaceOver_placeOver) _ (mem_idelesUnitOff.1 h _ id)) (mem_iInter₂.1 H _)⟩

attribute [local simp] _root_.GRHPack.abelianLift_artinMap_eq_finprod

/-- The global Artin map from the finite ideles of K to the abelianisation of Γ is continuous. -/
@[fun_prop] lemma continuous_artinMap : Continuous (artinMap Γ) := continuous_iff_isOpen_ker.2
  fun χ ↦ isOpen_of_mem_nhds _ ((nhds 1).3 (eventually_artinAt_eq_one χ) (by aesop_cat))

attribute [local simp] _root_.GRHPack.abelianLift_artinMap_eq_finprod
/-- The global Artin map sends the idele with the single component x at v to the local Artin
symbol Art_v x. -/
@[simp] lemma artinMap_locIdele v x : artinMap Γ (locIdele v x) = artinAt Γ v x :=
  abelianization_ext (by simp_all [finprod_eq_single _ v])

omit [MulSemiringAction Γ Ω] G

/-- Norm compatibility: let j: Ω → Ω extend K → L, and g ∈ Gal(Ω/K), g' ∈ Gal(Ω/L) satisfy jg =
g'j. If Art_L y is the class of g', then Art_K of the norm of y is the class of g. -/
lemma artinMap_adeleNorm {L} [Field L] [EmbeddedNumberField L] [Algebra K L] [MulSemiringAction Γ Ω]
  [G : IsProGalois Γ K Ω] {Γ'} [Group Γ'] [TopologicalSpace Γ'] [MulSemiringAction Γ' Ω]
  [IsProGalois Γ' L Ω] {y} {g : Γ} {g' : Γ'} (hy : artinMap Γ' y = g') (j : Ω →+* Ω := 1) (hj : ∀ x,
  j (algebraMap K Ω x) = algebraMap L Ω (algebraMap K L x) := by simp) (h : ∀ z, j (g • z) =
  g' • j z := by tauto) : artinMap Γ (y.map (adeleNorm K L)) = g := (exists_galois_restrict ..).elim
  fun φ hφ ↦ G.faithful.1 (j.injective <| h _ ▸ hφ _ ·) ▸ abelianization_ext fun χ ↦ .trans
  (mem_of_locIdele_mem (H := ((abelianLift χ).comp (.comp ..)).eqLocus ((abelianLift (QZChar.comap φ
  _)).comp _)) (by apply isClosed_eq <;> simp <;> fun_prop) (FinPlace.isPlaceOver_placeOver · |>
  fun h ↦ congr(id $(by simpa [adeleNorm_locIdele, h.artinAt_eq_of_localArtin_eq (Quotient.out_eq
  _).symm] using! (congrArg _ (IsPlaceOver.artinAt_eq_of_localArtin_eq (by simp [hj ·,
  val_comap_lt_one, ← h _]) ((h.localArtin_adeleNorm _ j hφ hj).1 (by simp)))))))) (congrArg _ hy)

@[local simp] lemma map_adeleNorm_principalIdele {K L : Type} [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L] x : (principalIdele x).map (adeleNorm K L) =
  principalIdele (x.map (Algebra.norm K)) := by aesop

lemma adeleNorm_mem_closure {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {y v} : adeleNorm K L y v ∈ _root_.closure (.range (algebraMap K _ <| Algebra.norm K
    (S := L) ·)) := map_mem_closure ((continuous_evalAt v).comp (by fun_prop))
  (denseRange_algebraMap_finAdele y) (by aesop)

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]

/-- Let the continuous character χ : Γ → ℚ/ℤ cut out the finite extension L of K. If u ∈ K_v^×
is a limit in K_v of norms from L to K, then χ vanishes on the local Artin symbol Art_v(u). -/
lemma abelianLift_artinAt_of_mem_closure {v : FinPlace K} {u} (h : u.1 ∈ _root_.closure
    (.range (algebraMap K _ <| Algebra.norm K (S := L) ·)) := by exact adeleNorm_mem_closure) :
  abelianLift χ (artinAt Γ v u) = 1 := Units.isOpenMap_val.preimage_closure_subset_closure_preimage
  h _ ⟨⟨((continuous_abelianLift χ).comp (continuous_hom_locField_units _)).1 {1}ᶜ ⟨⟩⟩, fun w ⟨z,
  e⟩ ↦ (Units.ext e : ideleAt v (principalIdele (.map (Algebra.norm K) (.mk0 z (by simpa [·] using
  e.symm)))) = w) ▸ v.isPlaceOver_placeOver.abelianLift_artinAt_eq_one_iff.2
  (congrArg _ ((cyclicClass_eq_zero_iff_norm _).2 ⟨_, rfl⟩))⟩

@[simp] lemma abelianLift_artinMap_adeleNorm y :
  abelianLift χ (artinMap Γ (.map (adeleNorm K L) y)) = 1 := abelianLift_artinMap_eq_finprod χ _
  ▸ finprod_eq_one_of_forall_eq_one fun _ ↦ abelianLift_artinAt_of_mem_closure

/-- Let L be the field cut out by the character χ, w a finite place of L above v. Every x in
K_v^× with χ(Art_v x) trivial is the local norm of an element of L_w^×. -/
lemma exists_localNorm_of_abelianLift_artinAt {w : FinPlace L} {x} (hx : abelianLift χ (artinAt Γ _
  x) = 1) : ∃ y, localNorm K w y = x := w.isPlaceOver_placeOver.localArtin_adeleNorm (ker χ).subtype
  (hj := IsScalarTower.algebraMap_apply K L Ω).2 (by aesop)
  (w.isPlaceOver_placeOver.isPlaceOver_below.abelianLift_artinAt χ x ▸ hx)

/-- Let f : E → G be a homomorphism to a commutative group, J, N subgroups of G with f(E)·J = G,
and U = f⁻¹J. Then [G : f(E)(N ∩ J)] · [U : U ∩ f⁻¹N] = [J : J ∩ N]. -/
lemma relIndex_mul_index_sup {E G} [Group E] [CommGroup G] {f : E →* G} {J N U} (h :
  f.range ⊔ J = ⊤) (e : ∀ {x}, f x ∈ J ↔ x ∈ U) : (N.comap f).relIndex U * (f.range ⊔ N ⊓ J).index =
  N.relIndex J := by simpa [sup_inf_assoc_of_le, h, ← J.relIndex_sup_left (_ ⊔ _),
  sup_assoc, sup_comm f.range, ← relIndex_comap, ← map_comap_eq, (J.comap f).ext @e, N.comap_inf,
  inf_relIndex_right, inf_sup_self] using (N ⊓ J).relIndex_inf_mul_relIndex (N ⊓ J ⊔ f.range) J

/-- Albert–Brauer–Hasse–Noether: a class in Br(K) = H²(Γ, Ω^×), K a number field, is zero if it
dies on every decomposition group at a finite place and on some open subgroup containing all
complex conjugations.

Known result: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence,
norms. -/
lemma albert_brauer_hasse_noether α (h : ∀ {A : ClosurePlace} {v : FinPlace K}, IsPlaceOver A v →
  (unitsModule Γ).resH2 (decompGroup Γ A) α = 0)
  (U : OpenSubgroup Γ) (c : ∀ c, IsComplexConj c → c ∈ U) (e : resH2 _ U α = 0) : α = 0 := by
  wlog H : U.Normal ∧ Fact U.index.Prime
  · exact mem_of_prime_step ⊥ (W := ⟨_, have := U.finiteIndex_of_finite_quotient
      isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ U.isClosed)⟩) (α.ind' (fun _ ↦
    (pairMapH2 (.mk (inclusion U.normalCore_le)) .id).congr_arg) e) fun U V _ _ i p _ z ↦
    (⟨_, z, this _ (z ▸ by simpa using! resH2_swap <| congrArg _ <| h ·.isPlaceOver_below) V (fun _
      ⟨j, _⟩ ↦ i fun b ↦ c _ ⟨j.comp (toRingHom _ _ b⁻¹), by simp [mul_smul]; bound⟩) · ⟨‹_›, ⟨p⟩⟩⟩)
  obtain ⟨_, l⟩ := finrank_fixedFieldOf U.1 ▸ H
  obtain ⟨⟨⟩, χ, rfl⟩ := U,
    exists_ker_eq_of_isCyclic U (isCyclic_of_prime_card (finrank_fixedFieldOf _).symm)
  set L := fixedFieldOf (ker χ)
  obtain ⟨⟨x, ⟨⟩⟩, d, g₂⟩ := ((cyclicClass_spec χ).1 _).1 e, @exists_idele_classGroup_hom L ..
  obtain ⟨S, F, g, _, G⟩ := exists_sup_idelesUnitOff_eq_top (((Set.finite_iUnion fun c ↦
    finite_idele_val_ne_one (.map (adeleNorm K L) (invFun d c))).union (finite_ramified ‹_›)).union
    (finite_idele_val_ne_one (principalIdele x)))
  have m v := by simpa using (@g v).mt
  have T := by simpa using tendsto_place_comap_cofinite (algebraMap K L) F.compl_mem_cofinite
  have vK {w : FinPlace L} (h : w.below K ∉ S) := by
    simpa [(w.isPlaceOver_placeOver.isPlaceOver_below.ramification_in_tower _
      w.isPlaceOver_placeOver).2.1 ((m _ h).1.2 _ w.isPlaceOver_placeOver.isPlaceOver_below),
      (w.comap _).3,
    Ideal.ramificationIdx'_eq_ramificationIdx] using (w.below K).valuation_liesOver L (K := K) w
  let t := MonoidHom.pi fun v : S ↦
    ((abelianLift χ).comp (artinAt Γ v.1)).rangeRestrict.comp (ideleAt _)
  have N y : t (.map (adeleNorm K L) y) = 1 := by ext; use abelianLift_artinAt_of_mem_closure
  obtain ⟨⟨S, rfl⟩, ⟨_, eT⟩, ⟨_, eS⟩, C⟩ := F.exists_finset_coe, dirichlet_unit_theorem T,
    dirichlet_unit_theorem F, second_inequality L ((principalIdele.range ⊔ t.ker ⊓ idelesUnitOff
    S).isOpen_of_mem_nhds ((eventually_artinAt_eq_one χ).mono fun _ h ↦ mem_sup_right
    ⟨by ext; apply h.2, by simp_all⟩)) (fun _ _ ↦ mem_sup_left ⟨_, rfl⟩) fun y ↦ by
    refine mem_comap.1 ((comap_map_eq_self (g₂ ▸ sup_le ?_ ?_)).le ⟨_, ?_, apply_invFun_apply⟩) <;>
      simp +contextual [*, LE.le, mem_sup_left, mem_sup_right, v_adeleNorm_eq_one]
  have key := by simpa [cokerKerIndex_eq_pow_finrank, ne] using
    (tate_index_formula_norm _ rfl ((FinPlace.comap (algebraMap K L) ⁻¹' S).unit
    L) ((SetLike.coe S).unit K) (by ext; simp +contextual [Set.unit, vK, (FinPlace.comap_surjective
    (algebraMap K L)).forall]) (fun g y hy w h ↦ by
    erw [← v_algebraMap_eq_valuation, ← locMap_algebraMap g.toRingHom rfl,
      v_locMap_eq_of_surjective _ _ g.surjective, v_algebraMap_eq_valuation, hy]
    rwa [← g.toAlgHom.comp_algebraMap] at h) fun z hz ↦ (exists_idele_eq_uniformizer_zpow _
    ((finite_idele_val_ne_one (principalIdele (z.map (Algebra.norm K)))).subset fun v ↦
    mt (congr($(·).log / Nat.card Gal(L/K)).trans (by simp)))).elim fun a ha ↦
    (exists_valuation_eq_of_mem_sup (G ▸ mem_top a)).imp fun x hx w h ↦ by simp [← vK h,
    hx _ h, vK h, ha, Algebra.norm_eq_prod_automorphisms, (by simpa [div_eq_iff] using hz · w h)])
  norm_cast at *
  have E := le_of_mul_le_mul_right (((pow_left_inj l.1.pred_pos.ne').1 (mul_right_cancel₀ out (by
    erw [mul_pow, mul_mul_mul_comm, key, pow_right_comm, pow_sub_one_mul l.1.ne_zero, ← pow_succ,
    eS, ← pow_succ, eT, relIndex_ker, Nat.card_congr (.subtypeUnivEquiv fun a ↦
      pi_mem_of_mulSingle_mem a fun v ↦ (a v).2.imp' (locIdele _) (by
      simp +contextual [← and_forall_ne v.1, t, Pi.mulSingle, eq_update_iff]; bound)), Nat.card_pi,
      (⟨comap_surjective.forall.2 fun ⟨_, _, rfl⟩ ↦ isUnramified_iff.2 ((isReal_or_isComplex
      _).imp_left fun r ↦ (exists_smul_emb_eq Γ _ (star _) (isReal_mk_iff.1 r).symm).elim fun g h ↦
      ⟨_, isReal_comp_algebraMap (c := (⟨g, c _ ⟨_, h⟩⟩ : ker χ)) h,
    rfl⟩)⟩ : IsUnramifiedAtInfinitePlaces K L).card_infinitePlace, pow_add, pow_add, pow_mul', ←
    mul_assoc, ← Nat.card_coe_set_eq, card_preimage_eq_sum_card_image_eq fun _ _ ↦ T.subset (by
    aesop_cat), ← sum_attach, ← prod_pow, ← prod_pow_eq_pow_sum, univ_eq_attach, ← prod_mul_distrib,
    prod_eq_pow_card fun v _ ↦ ?_, card_attach]
    rw [v.1.isPlaceOver_placeOver.range_abelianLift_artinAt, ← relIndex_ker,
      ← v.1.isPlaceOver_placeOver.ncard_above_mul_relIndex (ker χ)] at *
    cases Nat.prime_mul_iff.1 l.1 <;> simp [*, L, Nat.Prime.pos, ← Set.coe_ofPred _]))).trans_le
    (relIndex_mul_index_sup G principalIdele_mem_idelesUnitOff ▸ mul_le_mul_right C.2.1 _)) l.1.pos
  exact (cyclicClass_eq_zero_iff_norm _).2 ((not_and_not_right.1 (E.not_gt <|
    @index_strictAnti _ _ _ _ · ⟨(by simp [relIndex, ·, l.1.one_lt, ne'] at key)⟩)
    (comap_mono (by simp [LE.le, ← map_adeleNorm_principalIdele, N])) (x := ⟨x, (m · · |>.2)⟩) (by
    ext v; apply v.1.isPlaceOver_placeOver.abelianLift_artinAt_eq_one_iff.2
      (h v.1.isPlaceOver_placeOver))).elim (⟨·, ·.2⟩))

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.QuadField.instNumberFieldSubtypeComplexMemIntermediateFieldRat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.block_val _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Artin reciprocity law on principal finite ideles, via cyclotomic characters; sign law. -/

open _root_.GRHPack.Nat _root_.Nat _root_.Set _root_.GRHPack.QZChar _root_.IsCyclotomicExtension _root_.MulSemiringAction _root_.NumberField _root_.Polynomial _root_.GRHPack.QZ _root_.Valuation _root_.ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- Artin reciprocity for K(μ_q), q an odd prime: some continuous character χ has the same
kernel as the cyclotomic character modulo q, and for x ∈ K^×, χ(Art x) = 0 exactly when
N_{K/ℚ} x > 0. -/
lemma artin_reciprocity_cyclotomic {q : ℕ} [P : Fact q.Prime] (hq : Fact (2 < q)) :
    ∃ χ, ker χ = (cycCharMod Ω q).ker ∧ ∀ x,
  abelianLift χ (artinMap Γ (principalIdele x)) = 1 ↔ 0 < Algebra.norm ℚ x.1 := by
  obtain ⟨⟨ξ, h⟩, ⟨v, ⟨⟨⟩, o⟩, π, -⟩, O, n, ζ, z⟩ := exists_ker_eq_of_isCyclic ⟨cycloGalGroup q,
    isOpen_ker_cycCharMod.1⟩ (isCyclic_of_injective _ (QuotientGroup.kerLift_injective _)),
    exists_rat_place_of_prime P.1, @FinPlace.isPlaceOver_placeOver ℚ, sub_ne_zero_of_lt hq.1.le,
    @HasEnoughRootsOfUnity.prim Ω _ q _
  let F := (abelianLift ξ).comp ((artinMap _).comp principalIdele)
  let A := placeOver v
  obtain ⟨⟨ε, e⟩, π, f⟩ := (Rat.associated_zeta_sub_one_pow_prime _ z).map ((algebraMap
    ..).codRestrict A (algebraMap_ringOfIntegers_mem A)), (O v).isUniformiser_iff.2 π,
    (O · |>.exists_isFrob Gal(Ω/ℚ) |>.choose_spec)
  let ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ε.1.1 n.bot_lt
  have T (k : ℤ) {g u} hu hx : abelianLift ξ (artinAt _ v u) = toHom ξ g ↔ k =
    (cycCharMod Ω v.q g).1 := ((O v).exists_inertia_eq_localArtin hu).rec fun s ⟨hs, E⟩ ↦
    ((O v).artinAt_eq_of_localArtin_eq E).substr (by
    erw [(toHom ξ).eq_iff, ← ker, h, ← (cycCharMod ..).eq_iff, Units.ext_iff, Eq.congr_left]
    simpa [← intCast_eq_intCast_iff_dvd_sub, ↓Algebra.norm_algebraMap, RingOfIntegers.rank] using
      (Ideal.absNorm_dvd_norm_of_mem ((O v (algebraMap ℤ _ (k - .ofNat _))).1 (by
      simpa [geom_sum_eq, z.ne_one hq.1.le, ← Finset.sum_mul, -natCast_val, mul_div_mul_comm,
      smul_sub, cycCharMod_spec s.1 z.1] using map_sub_lt _ (A.valuation.map_sum_lt' one_pos (s :=
      .range (cycCharMod Ω v.q s.1).1.val) fun i _ ↦ A.principalUnitGroup.mul_mem (pow_mem (x :=
      ↑z.toRootsOfUnity) ((pow_lt_one_iff n).1 (by simpa using congr(A $e.1).trans_lt π.val_lt_one))
        i) (y := .mk0 _ (by simpa [n] using congr( $hw = 0))) (valuation_smul_div_sub_one_lt_one hs
        (by simpa [n] using congr(A $hw))) :) (((O v).localArtin_tame_symbol π
      hu E (x := k) ((mul_pow (ζ - 1) w _).trans (hw ▸ congr($e.1)))).1 hx))) :))
  have u w := (O w).valuationVia_eq_one_iff.2 ∘ o w
  have V w n := (O w).abelianLift_artinAt_of_unramified ξ (h.ge <|
    cycCharMod_of_mem_inertiaGroup (σ := ·) · (u w n)) (f w)
  have S w y (a : ∀ u ≠ w, u.valuation ℚ y = 1) : F y = ∏ u ∈ {w, v}, _ :=
    (abelianLift_artinMap_eq_finprod ..
    ).trans (finprod_eq_prod_of_mulSupport_subset _ (by simp_all [not_imp_comm]))
  have N : ∀ (n : ℕ) h, F (.mk0 n h) = 1 := recOnMul nofun (by simp) (fun p r t ↦ ?_) (by simp_all)
  obtain ⟨w, ⟨⟨⟩, o'⟩, π⟩ := exists_rat_place_of_prime r
  obtain ⟨⟨⟨⟩⟩ | n, E⟩ := eq_or_ne w v, S w (.mk0 _ t) o'
  simpa [E] using abelianLift_artinAt_of_mem_closure (subset_closure (h ▸ ⟨_, congrArg _
    (norm_zeta_sub_one_of_prime_ne_two _ (cyclotomic.irreducible_rat r.pos) hq.1.ne')⟩))
  simpa [*, inv_mul_eq_iff_eq_mul] using! (T w.q (by erw [v_algebraMap_eq_valuation, o' v n.symm])
    (by simp [ideleAt])).2 (by simp [(f w).cycCharMod_eq (u w n)])
  have M y := by simpa [↓N, ↓F.map_mul, apply_ite, S v, ideleAt,
    principalIdele, by simpa [neg_one_ne_one]
    using (@T (-1) 1 (-1))] using congrArg (F · = 1) (show y * .mk0 y.1.den (by simp) = ite (0 <
    y.1) 1 (-1) * .mk0 y.1.num.natAbs (by simp) by ext; split <;> simp_all [abs, le_of_lt])
  use QZChar.comap ⟨toAlgAut .., continuous_of_equivariant_emb 1⟩ ξ, congrArg (Subgroup.comap _) h,
    fun x ↦ (artinMap Γ _).out_eq' ▸ congr(abelianLift ξ $((artinMap_adeleNorm (Quot.out_eq
    _).symm).symm.trans (congrArg _ (map_adeleNorm_principalIdele x)))).congr_left.trans (M _)

/-- Artin's reciprocity law: if the symbol (ξ, x), x ∈ K^×, restricts to zero on some open
subgroup containing all complex conjugations, then ξ kills the Artin image of the principal
finite idele of x. -/
lemma artin_reciprocity {ξ x} (U : OpenSubgroup Γ) (c : ∀ c, IsComplexConj c → c ∈ U)
    (e : (unitsModule Γ).resH2 U (cyclicClass _ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0) :
  abelianLift ξ (artinMap Γ (principalIdele x)) = 1 := by
  choose σ hσ using fun v : FinPlace K ↦ v.isPlaceOver_placeOver.exists_isFrob Γ
  let n v := orderOf (abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x))))
  let H (i : Σ _, ℕ) := (Submodule.torsion' ℤ _ (Submonoid.mk ⟨i.2.Coprime, .mul_right⟩
    i.2.gcd_one_right)).toAddSubgroup.comap (.mk' (n i.1 • ·.1.1 (σ i.1) : (AddSubgroup.pi (range
    (artinMap Γ ∘ principalIdele)) ⊥).comap
    (.mk' (abelianLift · · |>.toAdd) (by intros; ext ⟨⟩; rfl)) → _) (by simp))
  refine (abelianLift_artinMap_eq_finprod ..).trans ((em' _).elim finprod_of_infinite_mulSupport
    fun s ↦ (nonempty_compl.2 ((@AddSubgroup.exists_finiteIndex_of_leftCoset_cover _ _ _ H 0
    (s.toFinset.sigma (primeFactors ∘ n))).mt fun ⟨⟨v, l⟩, hl, ⟨i⟩⟩ ↦ ?_)).elim fun χ f ↦
    (((cyclicClass_spec χ.1).1 _).1 (albert_brauer_hasse_noether _ (fun {A w} o ↦ ?_) (U.comap _
    (subgroupIncl _).2) (c ·) (DiscreteModule.resH2_swap (congrArg _ e) :))).elim fun y E ↦
    .trans (finprod_congr (have h := FinPlace.isPlaceOver_placeOver ·
    (h.decompGroup_spec Γ).1.isClassOfInv_classOfInv.1 (by erw [h.abelianLift_artinAt_principal, E,
      h.abelianLift_artinAt_principal])))
    ((abelianLift_artinMap_eq_finprod ..).symm.trans (χ.2 _ ⟨y, rfl⟩)))
  simp at hl
  obtain ⟨g, N, hl⟩ := one_lt_mul l.add_one_pos hl.2.1.one_lt,
    one_lt_pow (mul_ne_zero (mul_ne_zero two_ne_zero i) hl.2.2.2) v.one_lt_q, hl.2.1
  obtain ⟨q, p, d⟩ := exists_prime_and_dvd ((sub_one_lt_natAbs_cyclotomic_eval g
    N.ne').trans_le' (by omega)).ne'
  obtain ⟨_, _, o⟩ := Fact.mk p, NeZero.of_not_dvd (ZMod q) (not_dvd_ordCompl p g.ne_bot),
    ordCompl_pos q g.ne_bot
  have y := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.1 ((cyclotomic.eval_apply _ _
    (algebraMap ℤ (ZMod q))).trans (by rwa [eq_intCast, intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd, ordProj_mul_ordCompl_eq_self]))
  have z := y.eq_orderOf ▸ orderOf_lt p.one_lt _
  have u := dvd_ordCompl_of_dvd_not_dvd (dvd_mul_left l l.succ) fun e ↦ (le_of_dvd hl.pos
    e).not_gt ((le_of_dvd o (dvd_ordCompl_of_dvd_not_dvd (dvd_mul_right ..)
    (by simpa [p.ne_one] using dvd_sub · e))).trans z.le)
  exact (artin_reciprocity_cyclotomic (q := q) ⟨by grw [hl.two_le, le_of_dvd o u, z]⟩).elim
    fun χ ⟨E, A⟩ ↦ ((H ⟨v, l⟩).nsmul_index_mem ⟨χ + χ, fun _ ⟨x, k⟩ ↦ k ▸ by
    simpa [map_add] using! A (x * x)⟩).elim fun m _ ↦ hl.coprime_iff_not_dvd.1 m.2 (u.trans
    (y.2 _ (by simpa [Units.ext_iff, (hσ v).cycCharMod_eq (((isUnit_iff_coprime _ q).1 (by
    simpa [*] using y.isUnit o.ne')).valuation_eq_one v.isPlaceOver_placeOver.valuation_q_lt_one)]
    using (E.le (by simpa [pow_mul, sq] : (σ v ^ _) ^ m.1 ∈ _)))))
  refine (unitsModule ..).resH2_swap (V := decompGroup ..) <| (LinearMap.ker _).neg_mem_iff.1
    ((o.isPlaceOver_below.abelianLift_artinAt_principal ..).subst
    ((o.isPlaceOver_below.decompGroup_spec Γ).1.resH2_classOfInv_eq_zero
    ⟨_, (isOpen_ker _).preimage_val⟩ (addOrderOf_dvd_iff_nsmul_eq_zero.1 ?_)))
  have ⟨b, a, c, hb, d⟩ := (n (w.below K)).exists_coprime ((ker χ.1).relIndex (decompGroup Γ A))
  exact by_contra fun h ↦ f (mem_iUnion₂.2 ⟨⟨_, b.minFac⟩, by simpa [n] using ⟨(h <| by simp [·]),
    (h <| by simpa [·, gcd_eq_left_iff_dvd] using! hb.symm), b.minFac_dvd.trans ⟨_, hb⟩,
    isAddTorsion _⟩, _,
    ⟨⟨a, c.of_dvd_left b.minFac_dvd⟩, (smul_smul a ..).trans (orderOf_dvd_iff_pow_eq_one.1
    ((Subgroup.orderOf_dvd_natCard _ (((FinPlace.isPlaceOver_placeOver _).range_abelianLift_artinAt
    _).ge ⟨_, (hσ _).1, rfl⟩)).trans (by grw [o.isPlaceOver_below.range_abelianLift_artinAt,
    ← Subgroup.relIndex_ker, d, gcd_dvd_left])))⟩, by simp⟩)

/-- Artin reciprocity: if χ kills all complex conjugations, then χ kills the Artin image of the
principal finite idele of every x ∈ K^×.

Known result: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence,
norms. -/
lemma char_artinMap_principalIdele_eq_one χ x (h : ∀ c, IsComplexConj c → χ.1 c = 0) :
    abelianLift χ (artinMap Γ (principalIdele x)) = 1 :=
  artin_reciprocity _ h (((cyclicClass_spec χ).1 _).2 ⟨x, rfl⟩)

/-- The global Artin map kills the principal finite idele of every totally positive x ∈ K^×. -/
lemma artinMap_principalIdele {x} (h : IsTotallyPositive x.1) :
    artinMap Γ (principalIdele x) = 1 := abelianization_ext fun _ ↦
  (h.exists_resH2_cyclicClass_eq_zero.choose_spec.elim (artin_reciprocity _)).trans (by simp)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Global.NormTheorems
attribute [-instance] _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.QuadField.instNumberFieldSubtypeComplexMemIntermediateFieldRat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Surjectivity of Artin map, cyclic norm group, Hasse norm theorem for totally positive
elements. -/

open _root_.GRHPack.Subgroup _root_.Subgroup _root_.GRHPack.QZChar _root_.QuotientGroup _root_.Set _root_.Module _root_.Function _root_.IsScalarTower _root_.Algebra _root_.IsScalarTower.Algebra
variable (Γ : Type) {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] (χ :
  QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

/-- The global Artin map from the finite ideles of the number field K to the abelianisation of
its absolute Galois group Γ is surjective. -/
lemma artinMap_surjective : Surjective (artinMap Γ) :=
  Quot.ind (let H := idelesUnitOff ∅ ⊔ (artinMap Γ).ker
  have := finiteIndex_idele_subgroup_of_isOpen H (isOpen_mono le_sup_left (isOpen_idelesUnitOff _))
    fun _ ↦ mem_sup_right ∘ artinMap_principalIdele
  mem_of_forall_abelianLift (H :=
    (artinMap Γ).range) (image_univ.subst (by simpa [H, univ_eq_iUnion_smul H,
    image_iUnion, image_smul_distrib, ← coe_map, Subgroup.map_sup] using! (isCompact_iUnion fun _ ↦
    (isCompact_idelesUnitOff_empty.image_auto _).smul _).isClosed)) ⟦·⟧ fun ψ e ↦ let U := ker ψ
    (U.index_eq_one.1 (by
      rcases (@hasPrimeDensity_const K _ _ U.index).re_le_re (hasPrimeDensity_card_degree_one
        (fixedFieldOf U) 1), (have O := FinPlace.isPlaceOver_placeOver ·
        have D := (O.artinAt_trivial_iff_decompGroup_le ψ).1 (by simp [e, ← artinMap_locIdele])
        And.intro (O.split_completely D) (relIndex_eq_one.2 D ▸ O.ncard_above_mul_relIndex U))
      simp_all [U, ← finrank_fixedFieldOf, and_iff_left_of_imp, finrank_pos.ne',
        le_iff_lt_or_eq])).ge ⟨⟩)

variable {Γ} [IsScalarTower K L Ω] [J : IsProGalois (ker χ) L Ω] [IsGalois K L]

omit [IsGalois K L] in
lemma index_ker_char_artinMap : ((abelianLift χ).comp (artinMap Γ)).ker.index = finrank K L :=
  eq_fixingSubgroup_of_isProGalois (J := J).2 ▸ ((abelianLift χ).ker.index_comap_of_surjective
  (artinMap_surjective _)).trans (index_comap_of_surjective _ (mk'_surjective _)).symm

/-- Let L/K be the extension cut out by the character χ. A finite idele a has χ(Art a) trivial
exactly when a is a totally positive element of K^× times the norm of a finite idele of L. -/
lemma char_artinMap_eq_one_iff a : abelianLift χ (artinMap Γ a) = 1 ↔ ∃ x y, IsTotallyPositive x.1 ∧
  a = principalIdele x * .map (adeleNorm K L) y := (second_inequality L (isOpen_of_mem_nhds ((⨅ φ :
  K →+* ℝ, (Units.posSubgroup ℝ).comap (Units.map φ)).map principalIdele ⊔ _)
  ((eventually_artinAt_eq_one χ).mono fun a ⟨m, t⟩ ↦ mem_sup_right (map_le_range _ _
  (mem_of_locIdele_mem (isCompact_idelesUnitOff_empty.image_auto _).isClosed
  ((FinPlace.comap_surjective _).forall.2
  ((exists_localNorm_of_abelianLift_artinAt (t _)).imp' _ fun y e ↦ ⟨locIdele_mem_idelesUnitOff
  (by simpa [mem_idelesUnitOff.1 m, ideleAt, le_antisymm_iff] using congr(‖$e.1‖ = 1)), e ▸
  adeleNorm_locIdele · y⟩)))))) (mem_sup_left ⟨·, mem_iInf.2 ·, rfl⟩) (mem_sup_right ⟨·, rfl⟩)).rec
  fun _ k ↦ by simpa [mem_sup, eq_comm] using! (congr(a ∈ $(eq_of_le_of_not_lt
  (by simpa [LE.le] using (by simp [artinMap_principalIdele (x := ·) ·]))
  (((index_ker_char_artinMap ..).trans_ge k.1).not_gt <| index_strictAnti ·))))

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Global.Avatars
attribute [-instance] _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_sum _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Existence theorem of class field theory for totally complex fields, by Kummer counting.
p-adic avatar of algebraic Hecke characters over totally complex fields; values off p. -/

open _root_.Function _root_.GRHPack.Nat _root_.Nat _root_.Set _root_.GRHPack.QZChar _root_.Fact Fint _root_.NumberField _root_.Pi _root_.GRHPack.QZ _root_.QuotientGroup _root_.GRHPack.Subgroup _root_.Subgroup _root_.GRHPack.DiscreteUnits

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S :
  Set (FinPlace K)) {L M} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M] (n' : ℕ)

@[simp] lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y :=
  denseRange_algebraMap_finAdele.eq (by simp [Algebra.norm_norm])

/-- The group of finite ideles of K whose component at every place v in S is an n-th power in
K_v^×. -/
noncomputable abbrev idelesPowAt := ⨅ v : S, (powMonoidHom n').range.comap (ideleAt v.1)

lemma index_range_pow_eq {Y} [CommGroup Y] {n t : ℕ} (h : let q := cokerKerIndex (n : Module.End ℤ
    (Additive Y)); q ≠ 0 ∧ q = t) : let f := @powMonoidHom Y _ n; f.range.index ≠ 0 ∧ f.range.index
    = t * .card f.ker := (div_ne_zero_iff.1 h.1).imp (by tauto) (mod_cast div_eq_iff · |>.1 h.2)

end GRHPack


