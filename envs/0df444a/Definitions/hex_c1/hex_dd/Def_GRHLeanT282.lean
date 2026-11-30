-- Prove2me | Definitions.hex_c1.hex_dd.Def_GRHLeanT282
-- name    : GRHLeanT282
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T22:35:36.139844+00:00
-- url     : https://prove2.me/theorems/c1dd02cc-f952-55fe-9363-bd1bc38b0a22
-- title:
--   Definitions bundle GRHLeanT282 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 1 declaration of that development: 1 theorem.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.PadicHodge.Comparison.CrystallineLimit`.
--
--   **Imports.** It imports the bundles `GRHLeanT260`, `GRHLeanT261` and `GRHLeanT264` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHLeanT297`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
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
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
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
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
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
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.MonoidLocalization.Finite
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
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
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
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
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
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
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
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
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
import Mathlib.RingTheory.WittVector.Frobenius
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
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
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
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_e8.hex_dc.Def_GRHLeanT260
import Definitions.hex_97.hex_99.Def_GRHLeanT261
import Definitions.hex_b7.hex_9a.Def_GRHLeanT264

section
-- module Solutions.GRHLean.Lib.PadicHodge.Comparison.CrystallineLimit
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instCategory _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PadicTest.isAdicComplete_prodRing _root_.GRHLean.PadicTest.isLocalization_generic _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.exists_padicTest_cover _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHLean.instAlgebraPadicComplex_solutions _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instAlgebraZModCFlat _root_.GRHLean.instAlgebraZModOFlat _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeSortCrysTestType _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatAmaxBcris _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHLean.instFullPadicTestCommAlgOFlatTilt _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsCellOC _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHLean.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPerfectRingCarrierObjCommAlg _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.perfectRing_locConstAlg
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PadicTest.ker_theta _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.charTwist_comp_evalZero _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.cycChar_conjGal _root_.GRHLean.entryMask _root_.GRHLean.evalZero_comp _root_.GRHLean.index_pPowMultiples _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Dwork's trick, as an integral crystalline comparison with a uniform denominator. The statement
here is integral over A_max. It uses one multiplier, invertible in B_max, that depends only on the
field and the range of weights, and not on the lattice or its rank. Source: M. Kisin, Crystalline
representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6; M. Kisin, Potentially
semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt, P. Scholze, Prismatic F-crystals
and crystalline Galois representations (2023), proofs of Prop. 5.3 and Thm 7.9.

Part of: Limits of crystalline representations with bounded weights are crystalline (known result;
see Lib.PadicHodge.Limit.LocalLimit).

This file: Dwork's trick: after Frobenius the frame is constant basis times unit over A_max. Uniform
denominator for the integral crystalline comparison over A_max, independent of rank. Limit of
crystalline representations of bounded weights is crystalline (Liu), group-ring form. -/

namespace Lift.Chart

open _root_.GRHLean.BPlus _root_.GRHLean.Matrix _root_.Matrix _root_.Algebra _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.WittVector _root_.GRHLean.Ideal _root_.Ideal _root_.Function _root_.NeZero _root_.RingHom _root_.Algebra.RingHom _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.Nat _root_.Nat _root_.Finset.Nat
variable {p} [ThePrime p] {c : Chart} {d : Type} [Fintype d] {t} (hΛ : c.FixesThetaZ t)

attribute [-simp] isUnit_map_iff smul_of algebraMap_smul RingHom.coe_pow map_smul
  LinearMap.map_smul_of_tower

attribute [local simp] C_eq_algebraMap Subalgebra.algebraMap_def pow_mem extendToBPlus_mul
  extendedCoord_oneIndex_eq_self ite_mem sub_mul Associated.dvd associated_E_xi

include hΛ

/-- Radius lemma. Let t fix Λ, tz = [ε]z, Z'Z = E^h, Z over S_B, tZ = ZG with G over A_inf, 3e ≤
p^l. Then φ^lZ = φ^l(E)^b·CV, V ∈ GL_d(A), C fixed by the fixer of Λ; if eA ≤ p^lδ, the y ∈
S^d with Vy ∈ ℕ^d + E^A(B^+)^d span p^{4δ}S^d at least.

Known result: Dwork's trick: integral crystalline comparison with a uniform denominator. -/
lemma radius_lemma (ht : t • c.z = teichmuller p epsTilt * c.z.1) {Z Z' : Matrix d d BPlus} {h}
  (hZ : ∀ i j, Z i j ∈ c.bicommutant) (e : Z' * Z = c.E ^ h • 1) {G} (hG : t • Z =
  Z * Matrix.map G ainfToBPlus) {l} (hl : 3 * c.e ≤ p ^ l) b : ∃ (V : (Matrix d d Amax)ˣ) (C :
  Matrix d d _), (∀ g : Gp p, FixesLambda c.f g → g • C = C) ∧ Z.map frobEnd^[l] =
  (c.frobE l).1 ^ b • (C * V.1.map (algebraMap ..)) ∧ ∀ A δ, c.e * A ≤ p ^ l * δ → ∀ x : d
  → c.S, p ^ (4 * δ) • x ∈ Submodule.span c.S {y | ∃ r : d → ℕ, ∀ i, ainfToBPlus c.E ^ A ∣ (V.1.map
  (algebraMap _ BPlus) *ᵥ fun i ↦ ainfToBPlus (y i)) i - r i} := by
  have P {n N} (h : c.e * n ≤ N) : ∃ y, ainfToBPlus c.z ^ N = p ^ n * ofId _ _ y :=
    ((pow_dvd_pow_of_dvd (by
    simpa [(c.unitSeries.isUnit.map _).map] using dvd_trans ⟨_, p_mul_X.symm⟩ (map_dvd _ c.7.dvd'))
    n).trans (by grw [← pow_mul, h])).imp fun y e ↦ by simpa using! congr(ofId _ BPlus $e)
  obtain ⟨⟨T, _⟩, hp, ⟨r, hr⟩, ⟨u, hu, U⟩, q, hq⟩ := P (mul_comm 3 _ ▸ hl), isUnit_p.pow,
    c.z_dvd_E_sub_p, c.exists_bicommutant_mul_p_eq_one,
    c.z_dvd_E_sub_p.trans (sub_dvd_pow_sub_pow _ _ h)
  have ⟨ev₀, h₀⟩ := exists_algHom_X_eq c.S (mem_span_singleton.2 (dvd_mul_right ↑p T))
  let ev := (algHom _ _ BPlus).comp ev₀
  have hX : ainfToBPlus c.z ^ p ^ l = p ^ 2 * ev X := by simp [ev, algHom, *]; ring
  choose m w y hy f using (u ^ h * Z' · · |> c.extendedCoord_mem_bicommutant c.oneIndex |>
    c.eventually_exists_pow_mul_eq_add_z_mul |>.exists)
  let B := of ((u ^ m · ·) * (ainfToBPlus <| ofId _ _ <| w · ·))
  have H (g : Gp p) := by simpa [mul_assoc, mul_eq_one_symm U] using congr(g • $U * u)
  let W := (u ^ h * ainfToBPlus q) • 1 - of ((u ^ m · ·) * y) * Z
  have hW : B * Z = 1 + ainfToBPlus c.z • W := by
    ext i j; linear_combination (norm := (simp +zetaDelta [mul_apply, ← sub_eq_of_eq_add (f ..),
      mul_sub, mul_add, ← mul_assoc, ← mul_pow, U, mul_sum, hu, hZ, mul_comm (Z' ..),
      smul_def (A := BPlus), mul_right_comm _ (Z ..)]; split <;> ring_nf))
      congr(u ^ h * (c.extendedCoord c.oneIndex ($e i j) + ainfToBPlus ($hq) * row 1 i j))
  have hY : t • (B * Z) = B * Z * G.map ainfToBPlus := (by simp [↓mul_assoc, ← hG, B, entrywise,
    smul_sum, H, hΛ])
  have hG i j : tau * c.z ∣ (G - 1) i j := pow_one c.z ▸ tau_mul_z_pow_dvd (by
    simpa [mul_sub, ← mul_assoc, *, smul_def (A := BPlus), apply_ite] using show _ ∣
    (Z' * (t • Z - Z)) i j from dvd_sum fun k _ ↦ (tau_mul_z_dvd_smul_sub hΛ (hZ k j)).mul_left _)
  have := IsHausdorff.mk fun x h ↦ c.eq_zero_of_z_pow_dvd (by grw [(hp 2).dvd_mul_left.1
    ((dvd_pow_self _ out).trans hX.dvd), smodEq_span_pow_iff_dvd.1 <| h ·, sub_zero])
  -- the entries of `φ ^ l (B Z)` are values of power series, by successive approximation
  choose F hF using fun i j ↦ mem_range_of_approx ev.toAddMonoidHom (ev.toSemilinearMap.2 X)
    (X := {x : ℕ × (d → _) // ∃ q : ℕ, ∃ A : d → _, ∀ j, x.2 j ∈ c.bicommutant ∧ ainfToBPlus (A j) =
    q • (B * Z) i j - ainfToBPlus c.z ^ x.1.succ * x.2 j}) (fun ⟨(n, W), _⟩ ↦
    p ^ (n - padicValNat p n ! + 2) * (frobEnd ^ l) (W j)) (fun ⟨(n, W), q, A, e⟩ ↦ by
    have ⟨α, β, f⟩ := c.exists_tau_mul_E_eq_mul_epsTilt_pow_sub n.succ_ne_zero
    set v := padicValNat p n.succ
    let a := n.succ - padicValNat p n.succ !
    choose s W' hW' H using fun j ↦ show ∃ s : c.S, ∃ W' ∈ c.bicommutant, ainfToBPlus s =
      p ^ v.succ * W j - ainfToBPlus c.z * W' from ((univ.dvd_sum fun l _ ↦
      (map_dvd ainfToBPlus (hG l j)).mul_left (W l)).sub ((tau_mul_z_dvd_smul_sub hΛ
      (e j).1).mul_left (ainfToBPlus (mu + 1) ^ n.succ))).rec fun D hD ↦
      have hV : ainfToBPlus (c.E ^ 0 * (α * (∑ l, A l * G l j - t • A j))) = ainfToBPlus (tau *
        c.z ^ n.succ) * (p ^ v.succ • W j - ainfToBPlus c.z * (ainfToBPlus α * D + -ainfToBPlus (p ^
        v • r + β * c.E) * W j)) := by linear_combination (norm :=
        (simp [← smul_algebraMap_eq_algebraMap_smul t (A _), smul_sub, e, ht, mu, mul_sub,
        mul_assoc, mul_apply, ← mul_sum]; ring)) -ainfToBPlus c.z ^ n.succ * (ainfToBPlus α * hD
        + W j * congr(ainfToBPlus ($f - p ^ v • tau * $hr))) - ainfToBPlus α * congr(q • $hY i j)
      (tau_mul_z_pow_dvd ⟨_, hV⟩).rec fun x hx ↦ ⟨_, _, c.extendedCoord_mem_bicommutant _ _, by
        simp [hx, ne_zero_of_map c.theta_z_ne_zero] at hV
        simpa [e, extendToBPlus_ainfToBPlus, -map_add] using congr(c.extendedCoord c.oneIndex $hV)⟩
    use C (p ^ a * (c.φ ^ l) (s j)), ⟨(n.succ, W'), p ^ v.succ * q, p ^ v.succ • A + (c.z.1 ^
      n.succ * s ·), by simp; grind⟩
    simp [show n - padicValNat p n ! + 2 = a + v + 1 by clear * -; grind [padicValNat_factorial_le,
      factorial, padicValNat.mul], ← frobEnd_pow_ainfToBPlus, hX, H]; ring) ⟨(0, W i), 1, row 1
    i, by simp (maxDischargeDepth := 5) [↓hW, W, mul_apply, sub_mem, _root_.sum_mem, mul_mem, *]⟩
  have ⟨⟨V, hV⟩, ε, hε⟩ : IsUnit (1 + @X c.S _ • of F) ∧ IsUnit (1 + X * C (p * (c.φ ^ l) r))
    := by simp [isUnit_iff_isUnit_det, det_one_add_smul X, isUnit_iff_constantCoeff]
  have hD := Matrix.map_mul.symm.trans (show (B * Z).map (frobEnd ^ l) = ev.mapMatrix V by
    ext; simp [hW, hV, hX, by simpa using hF]; ring)
  obtain ⟨⟨D, e⟩, V, rfl⟩ := (isUnit_of_mul_isUnit_left (hD ▸ V.isUnit.map _)).smul
    (hp b).unit, MulAction.surjective (ε ^ b) V
  refine ⟨V.map ev₀.mapMatrix.1.1, _, fun g hg ↦ congrArg (·⁻¹.1) (show
    D.map (MulSemiringAction.toRingHom ..).mapMatrix.1 = D by ext; simp [B, *,
    coe_pow, Commute.iterate_right (smul_frobEnd g) l _]), by
    erw [← mul_smul_comm, D.eq_inv_mul_iff_mul_eq, e, smul_mul_assoc, hD]; ext
    simp [frobE, hε, hX, eq_add_of_sub_eq' hr, ← mul_pow, ← mul_assoc, smul_def (A := BPlus),
      Units.smul_def, ← frobEnd_pow_ainfToBPlus]; ring!, fun A δ hA x ↦
    Submodule.mem_span.2 fun T hT ↦ (P hA).rec fun y hy ↦ ?_⟩
  -- a unit over `S⟦X⟧`, evaluated at `X = z ^ p ^ l / p ^ 2`, is nearly a matrix over `S`
  choose s G' e using fun D G ↦ show ∃ s : c.S, ∃ G', p ^ (2 * D) * ev G =
    ainfToBPlus s + ainfToBPlus c.z ^ (p ^ l
    * D) * ev G' from D.rec ⟨0, by simp⟩ fun D ⟨s, G', e⟩ ↦ ⟨p ^ 2 * (s + constantCoeff G' * c.z ^
    (p ^ l * D)), .mk _, by rw [G'.eq_X_mul_shift_add_const] at e
                            linear_combination (norm := (simp [pow_mul, hX]; ring)) p ^ 2 * e⟩
  choose a _ k using fun G ↦
    c.exists_pow_mul_extendedCoord_eq_add c.E ⟨0, by simp⟩ (y * ev₀ (G' δ G)) A
  let f := ((Ideal.Quotient.mk (span {ainfToBPlus c.E ^ A})).comp ev.1).mapMatrix (m := d)
  let g := f.comp C.mapMatrix
  choose N H using fun F ↦ show ∃ N, g N = p ^ (2 * δ) • f F from ⟨F.map (s δ + a), ext fun i j ↦
    Ideal.Quotient.eq.2 (have k := k (F i j)
    by erw [map_mul, ← map_p_pow_mul, ← mul_assoc, ← hy, extendToBPlus_mul, fun G ↦
      (sub_eq_zero.1 (c.eq_zero_of_z_pow_dvd fun n ↦ by
      grw [Nat.le_mul_of_pos_left n (pos (p ^ l)), ← (hp (2 * n)).dvd_mul_left]
      simp [mul_sub, ← map_p_pow_mul, e, _root_.dvd_sub]) :
      c.extendToBPlus _ (ev G) = ev G)] at k <;> simp [mem_span_singleton, e, k])⟩
  have K N (r : ℕ) (h : f V * g N = r) := (range_mulVecLin N).trans_le (T.span_le.2 fun
    | _, ⟨k, rfl⟩ => hT ⟨col r k, (by simpa +zetaDelta [entrywise,
      Matrix.natCast_apply, apply_ite, ← Quotient.eq_zero_iff_dvd] using! congr($h · k))⟩)
  convert add_mem (K (p ^ (4 * δ) • 1 - N V⁻¹ * N V) 0 ?_ ⟨x, rfl⟩)
    (K (N V⁻¹) (p ^ (2 * δ)) ?_ ⟨N V *ᵥ x, rfl⟩) <;>
    simp [H, ← f.map_mul, -nsmul_eq_mul, ← nsmul_one, smul_smul, ← pow_add, ← add_mul]

end Lift.Chart

open _root_.GRHLean.TensorProduct _root_.TensorProduct _root_.GRHLean.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.MulSemiringAction _root_.Function _root_.algebraMap _root_.MonoidAlgebra
  _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.LinearMap _root_.LinearMap _root_.Algebra _root_.TensorProduct.Algebra _root_.GRHLean.Lift _root_.GRHLean.nsmulRange _root_.NeZero _root_.ContinuousMap _root_.GRHLean.Set _root_.Set _root_.Metric _root_.IsLocalRing _root_.Module.IsLocalRing _root_.PadicInt
  _root_.WittVector


attribute [-simp] map_eq_zero

attribute [-instance] LieRinehartAlgebra.toIsScalarTower

end GRHLean
end


