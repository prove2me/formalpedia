-- Prove2me | Definitions.hex_4c.hex_f4.Def_GRHPackT152
-- name    : GRHPackT152
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:39:53.394947+00:00
-- url     : https://prove2.me/theorems/4cf4901a-14bb-539d-8405-fa3c4399fe67
-- title:
--   Definitions bundle GRHPackT152 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 33 declarations of that development: 17 definitions, 1 instance and 15 theorems. The definitions and types are `GRHPack.Space.IsRatInvariant`, `GRHPack.Space.IsThetaFunctional`, `GRHPack.Space.dataInner`, `GRHPack.Space.finHeisOp`, `GRHPack.Space.heisRep`, `GRHPack.Space.ratMap`, `GRHPack.Space.ratVectors`, `GRHPack.Space.vacElem`, `GRHPack.Space.ω`, `GRHPack.Space.ϱ`, `GRHPack.adelicAction`, `GRHPack.finAction`, `GRHPack.finVec`, `GRHPack.mixedWeight`, `GRHPack.realCoord`, `GRHPack.realVec`, `GRHPack.𝒮`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.GLn.Dual.MixedCartan`, `Lib.Weil.Construction.PairDefs`, `Lib.Weil.Construction.ThetaFunctional`.
--
--   **Imports.** It imports the bundles `GRHPackT135` and `GRHPackT136` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT172`, `GRHPackT173` and `GRHPackT175`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT152 (61a3e6f3-5bb6-5ea6-b535-8ba2cae3db80).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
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
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.VectorField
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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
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
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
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
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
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
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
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
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_d6.hex_b4.Def_GRHPackT135
import Definitions.hex_7d.hex_34.Def_GRHPackT136

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.GLn.Dual.MixedCartan
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

This file: Integral isometric Cartan component of a Weyl module tensor a dual Weyl module. -/

open _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.Matrix _root_.Matrix _root_.Kronecker _root_.Fintype _root_.GRHPack.PolyRep MatMul
variable {Φ} (n) [Fintype Φ] [Fintype n] (kp km l : Φ → ℕ → ℕ)

/-- The column multiplicity function sending (τ,i) to kp_τ(i) + km_τ(|n|−i), with truncated
subtraction of natural numbers. -/
abbrev mixedWeight τ i := kp τ i + km τ (card n - i)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Weil.Construction.ThetaFunctional
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.hasFiniteType_of_isLevel _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGpPadicComplex _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instInvertibleMatrixComplexComplexLinearPart _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProbabilityMeasure_haarU _root_.GRHPack.isProper_pi _root_.GRHPack.measureSpaceU _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.FinPlace.mem_comap _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.Matrix.IsAccretive.conjTranspose_mul_mul _root_.GRHPack.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.QuadField.star_c₀ _root_.GRHPack.Space.firstMinimum_le_one _root_.GRHPack.Space.height_pos _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.below_comap _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dsCoeff_neg _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.fockMatrixCoeff _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isAccretive_blockDiagPart_inv_mul _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_localNorm _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.skewColumnEquiv_spec _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: The finite-adelic cocycle of the Weil operators written as a finite Gauss sum. Finite
cocycle is trivial: metaplectic cover splits over the finite-adelic unitary group. Adelic
multiplier, vacuum measure; the cocycle is trivial on the adelic unitary group. Existence and
uniqueness of the invariant theta functional; Poisson-type sum over rational points. -/

noncomputable section

open _root_.GRHPack.Set _root_.Set _root_.Function _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.Submodule _root_.Complex _root_.Function.Complex _root_.ComplexOrder _root_.GRHPack.Gf _root_.GRHPack.Heisenberg.IsVacuum
variable {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]

/-- The finite cocycle as a Gauss sum: c(g,s)Δ_f(s⁻¹)Δ_f(gs) = Δ_f(g)∑_{q∈Q} χ(γ(q)) for some finite
Ô-module Q and function γ with χ(γ(tq)) = χ(t̄tγ(q)) for t in Ô, where t kills Q whenever ts⁻¹ is
integral; χ is `stdLattice.psi₀`. -/
lemma stdLattice.exists_gauss_sum_finProjAction (g s : Gf E ι) : ∃ (Q : ModuleCat.{max u_1 u_2} (Ô
  E)) (_ : Fintype Q) (γ : Q → _), finProjAction.1 g s * finMultiplier s⁻¹ * finMultiplier (g * s) =
  (∑ q, psi₀ E (γ q)) * finMultiplier g ∧ ∀ (t : Ô E) q, psi₀ E
  (γ (t • q)) = psi₀ E (Star.star ↑t * t * γ q) ∧ (t.1 • s⁻¹.1.1 ∈ (Ô E).matrix → t • q = 0) := by
  let L := intVectors (Ô E) ι
  let M := L.comap (.coprod 1 1) ⊓ (L.comap (s.1.1 • .id)).prod (L.comap ((g * s).1 • .id))
  have := AddSubgroup.fintypeOfIndexNeZero (IsCompact.relIndex_ne_zero_add
    (K := M.toAddSubgroup) (H := (L.prod L).toAddSubgroup) ?k ?o)
  refine ⟨.of _ (M ⧸ submoduleOf _ M), this, _, by
    dsimp [finProjAction]; erw [integral_integral (((IsCompact.integrableOn ?k _ ((@continuous_psi₀
      E).comp _)).integrable_indicator ?m).congr ?r), ← integral_congr_ae ?r, integral_indicator ?m,
      setIntegral_eq_finsum ?k ?o ?p, inter_comm, inter_assoc, inter_eq_right.2 fun _ ↦ (·.2.rec
      add_mem), prod_inter_prod, measureReal_prod_prod, latticeMeasure_inter_eq_glMultiplier,
      latticeMeasure_inter_eq_glMultiplier]
    simp [↓← finMultiplier.eq_1, ↓finMultiplier_inv, ← Complex.mul_conj']
    field_simp [finMultiplier_ne_zero]; rfl
    rotate_right; filter_upwards with p
    simp only [uncurry, HSMul.hSMul, SMul.smul, finVac, indicator, star_mulVec_dot_mulVec,
      ← semichar.eq_1]
    simp [↓ite_mul, ← ite_and, semichar_add]; congr! with ⟨h⟩
    rw [mul_assoc, semichar_mul_self h, mul_one]
    exacts [fun ⟨_, e, a, b⟩ ⟨_, l, i, j⟩ ⟨m, n⟩ ↦ psi₀_congr 0 (mul_mem
      (star_mem_Ô traceOneAdele_mem) (add_mem (sub_mem (dot_mem m l) (star_mulVec_dot_mulVec s .. ▸
      dot_mem (sub_mem i a :) i)) (sub_mem (dot_mem e n) (star_mulVec_dot_mulVec (g * _) .. ▸
      dot_mem b (sub_mem j b :))))) (by simp; ring), by fun_prop,
      (?k).measurableSet], fun t q ↦ ⟨by exact (?p (t • q.out) (t • q).out ((Submodule.Quotient.eq'
    (submoduleOf (prod ..) M)).1 (by simp))).trans (by simp [Subring.smul_def]; ac_rfl),
    q.inductionOn fun x h ↦ (ker_mkQ _).ge ⟨?h, (add_mem_cancel_left ?h).1 (t • x).2.1⟩⟩⟩
  simpa using! IsIntMatrix.mulVec h x.2.2.1
  exacts [.inter_left (.prod (isCompact_stdLattice.preimage_smul s.1)
    (isCompact_stdLattice.preimage_smul (g * _).1)) (isCompact_stdLattice.isClosed.preimage
    continuous_add), isOpen_stdLattice.prod isOpen_stdLattice]

variable {E ι : Type _} [Field E] [CMType E] [Fintype ι]
  [WeilData E] ⦃s : Gf E ι⦄

lemma stdLattice.finProjAction_cocycle_eq_one_of_mem (hs : s ∈ Kf E ι) g :
  finProjAction.1 g s = 1 := by
  choose M _ γ e h k using exists_gauss_sum_finProjAction g s
  apply mul_right_cancel₀ (finMultiplier_ne_zero g)
  simpa [↓finMultiplier_eq_one_of_mem, *, finMultiplier, ← glMultiplier_mul_of_mem g (one_mem _) hs,
    Fintype.sum_eq_single _ (absurd <| by
    simpa using k 1 · (by simpa using! hs.isIntMatrix_inv)), by simpa using h 0] using e

/-- Triviality of the finite cocycle: every s in G_f lies in the subgroup
`Heisenberg.IsVacuum.cocycleRadical` for the action `stdLattice.finProjAction` on the finite vacuum,
that is, c(g,s) = 1 for all g in G_f. -/
lemma stdLattice.mem_cocycleRadical :
  s ∈ cocycleRadical finProjAction.2 (finProjAction_cocycle_eq_one_of_mem (by simp)) :=
  s.mem_of_Kf_le_of_supportedOn_le finProjAction_cocycle_eq_one_of_mem fun w s hs ↦ by
  wlog! h : w.IsSplit → (s⁻¹.atPlace w).1 ∈ (LocInt w).matrix generalizing s
  exact (mul_mem_cancel_left (this _ (atSplit_mem_supportedOn h.1 _⁻¹)
    (by simp_all; exact ((saturatingElem s⁻¹.1).2.map_evalAt w).1))).1 (this _
    (mul_mem (by simp) hs) (by simpa [h] using! ((saturatingElem s⁻¹.1).2.map_evalAt _).2.1))
  intro g; obtain ⟨⟨M, _, γ, e, c⟩, N, a, _, R, hb, rfl, -⟩ :=
    exists_gauss_sum_finProjAction g s, congr((fun v ↦ √‖modelInner v v‖) ($(weilOp_triple
    finProjAction.2 g s) isVacuum_finVac.vacElem)).symm, g.exists_supportedOn_mul_trivialOn {w}
  have := @finMultiplier_ne_zero E ι
  simp [← (commute_supportedOn_trivialOn hs hb).right_comm, *, mul_mem, field,
    finProjAction_cocycle_eq_one_of_mem, -weilOp,
    isVacuum_finVac.2, show finMultiplier (_ * R) =
    finMultiplier _ * finMultiplier _ from glMultiplier_mul (atPlace_eq_one_or _ hb)] at e N
  let t := Subtype.mk _ (idem_mem_Ô (star {w})ᶜ)
  have k q := (c t q).2 (idem_mul_mem_Ô.2 fun u n ↦ (by
    clear c; by_cases u = w <;> aesop : (s⁻¹.atPlace u).1 ∈ (LocInt u).matrix) · ·)
  by_cases! hw : w.IsSplit
  apply N ▸ eq_coe_norm_of_nonneg
  simp [by simpa [sub_smul, k, (by ext1; simp [t, idem_apply]; grind : (1 - star t.1) *
    (1 - t) = 0)] using c (1 - t), finMultiplier_eq_of_supportedOn (S := {w}), mul_mem, *, chiFin,
    chiAdelic, field, by simpa [← eq_div_iff, finMultiplier_ne_zero] using e]; bound
  obtain ⟨⟨r, e', _⟩, i, _, _⟩ := StablyUnram.exists_sq_eq_q_of_inert hw, ‹WeilData E›.exists_i_c₀
  have d t (m : t ∈ supportedOn ι {w}) := by simpa [WeilData.υ_inert, hw, ← e',
    ← finMultiplier.eq_1] using (glMultiplier_eq_pow_of_local
    (mem_supportedOn.1 m · · (by grind [star_star])) ((saturatingElem _).2.map_evalAt _))
  apply eq_one_of_orbits (algebraMap _ (Ô E) i • ·) (psi₀ E ∘ γ) (-r) (by grind [Int.ModEq])
    (by simpa using c 0) (fun q ↦ ⟨isOfFinOrder_ψf _, ?_⟩) N (by
    simpa [*, IsSelfAdjoint, AddChar.map_neg_eq_inv, inv_eq_conj] using
      Weil.normNegOne (E := E).isUnit
      |>.smul_bijective.sum_comp (psi₀ E ∘ γ)) (by simpa [*, mul_mem, mul_assoc, ← pow_add] using e)
  simpa [*, ← map_mul, ← coe_star_ringOfIntegers, smul_smul, sub_smul] using (isUnit_Ô.2 fun u ↦ by
    by_cases u = w <;> norm_num [t, star_injective.eq_iff' hw, *]
    simpa [map_ofNat] using
      v_algebraMap_eq_one (u.2.notMem_of_isCoprime_of_mem (Odd.coprime_two_right (by
    grind)).cast u.1.absNorm_mem) : IsUnit (t - 1 - 1)).smul_eq_zero (x := q)

/-- The matrix action of the finite adelic unitary group on the finite Heisenberg datum with
multiplier Δ_f, packaged with the fact that its cocycle is identically 1. -/
def finAction : (stdLattice.finHeis E ι).MultiplierAction (latticeMeasure ..) stdLattice.finVac
  (Gf E ι) := {stdLattice.finProjAction.2 with cocycle g _ := stdLattice.mem_cocycleRadical g}

open _root_.GRHPack.Matrix _root_.Matrix _root_.Measure _root_.MeasureTheory.Measure _root_.GRHPack.U _root_.GRHPack.Heisenberg _root_.GRHPack.G _root_.GRHPack.WeilData _root_.ComplexConjugate _root_.GRHPack.Heisenberg.IsVacuum
variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*}
  [Fintype n] {s : n → _} (g : G E s)

set_option synthInstance.maxSize 999

/-- The continuous, β- and measure-preserving action of the adelic unitary group on 𝔸^n by matrices,
with multiplier Δ and trivial cocycle: Δ(g)Δ(h)·conj Δ(gh) times the vacuum integral is 1.

Known result: Adelic Weil representation of a unitary group and the invariant theta functional. -/
@[simps Δ] def adelicAction : (adelicHeis E s).MultiplierAction vacuumMeasure vacuumFn (G E s) := by
  have hΔ : ∀ g : USign (realSigns E s), (realAction (realSigns E s)).Δ g = realMultiplier g := fun _ ↦ rfl
  use ?_, fun g ↦ .of_semiconj ⟨by fun_prop, rfl⟩ (.prod ((realAction _).2 _) (finAction.2 _))
    (mat_mulVec_adelicSum g · |>.symm) (by fun_prop), weilMultiplier,
    .mul (by fun_prop [realMultiplier]) finAction.4.snd', ?_, ?_, fun g h ↦ (by
    simpa only [weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv, smul_eq_mat_mulVec,
      ← map_add, OrthogonalSum.beta_equiv, hΔ, (adelicSum E s).integral_eq_integral_prod,
      mat_mulVec_adelicSum, OrthogonalSum.vac_equiv, ← integral_prod_mul, mul_mul_mul_comm _ _
      (_ * _), mul_mul_mul_comm _ (realVac _), mul_mul_mul_comm _ (realMultiplier _)] using!
      Submonoid.mul_mem ⊥ ((realAction _).7 (blockU g.1) (blockU h.1)) (finAction.7 g.2 _)) <;>
    simp [adelicHeis, mat, ↓form_mulVec_mulVec, weilMultiplier, realMultiplier,
    finMultiplier_eq_one_of_mem, finMultiplier_inv, ← principalMinor_coe_inv]

namespace Space

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type _} [Fintype n] {s : n → ℤˣ}
  (V : Space E n s) (ℓ ℓ' θ : Model (adelicHeis E s) →L[ℂ] ℂ)

/-- The rational points of V: the additive subgroup of 𝔸^n of vectors x⁻¹y, y in E^n, with x the
adelic frame of V. -/
def ratVectors := V.vecAtPoint.toAddMonoidHom.range

omit [WeilData E] in
lemma mem_ratVectors_iff {y} : y ∈ V.ratVectors ↔ V.x *ᵥ y ∈ _root_.GRHPack.ratVectors E n :=
  exists_congr fun _ ↦ inv_smul_eq_iff (g := V.x)

instance instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors : CompactSpace (_ ⧸ V.ratVectors) := (Homeomorph.Quotient.congr (.smul V.x⁻¹) (by simp
  [QuotientAddGroup.leftRel_eq, mem_ratVectors_iff, mulVec_neg, Units.smul_def])).compactSpace (X :=
  _ ⧸ _root_.GRHPack.ratVectors ..)

attribute [local simp↓] add_left add_right modelInner_heisOp_vacElem

lemma beta_vecAtPoint_eq_one x y : (adelicHeis E s).β (V.vecAtPoint x)
  (V.vecAtPoint y) = 1 := by simp [adelicHeis, stdForm_vecAtPoint, ← map_mul]

/-- A bounded functional ℓ on 𝒮(V) is invariant under the rational Heisenberg operators:
ℓ(ϱ(γ)v) = ℓ(v) for all v and all γ in `Space.ratVectors`. -/
def IsRatInvariant := ∀ᵉ (γ ∈ V.ratVectors) (v), ℓ (heisOp γ v) = ℓ v

/-- A theta functional of V: a bounded θ on 𝒮(V), invariant under the rational Heisenberg
operators, with |θ(ϱ(x)vac)|² of mean 1 over 𝔸^n modulo rational points. -/
def IsThetaFunctional := V.IsRatInvariant θ ∧
  quotMean V.ratVectors (fun x ↦ θ (heisOp x _root_.GRHPack.Heisenberg.IsVacuum.vacElem) * conj (θ (heisOp x _root_.GRHPack.Heisenberg.IsVacuum.vacElem))) = 1

variable {V ℓ ℓ' θ}
  (h : V.IsThetaFunctional θ)
  (h' : V.IsRatInvariant ℓ')
  (hℓ : V.IsRatInvariant ℓ)
  {c : ℂ}
  (hc : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x _root_.GRHPack.Heisenberg.IsVacuum.vacElem) * conj (ℓ' (heisOp x _root_.GRHPack.Heisenberg.IsVacuum.vacElem))) = c)
  (f' f : Model (adelicHeis E s))

lemma isDualFamily_beta_sq : IsDualFamily V.ratVectors fun γ x ↦
  (adelicHeis E s).β x (V.vecAtPoint γ) ^ 2 := by
  use fun _ ↦ ⟨(adelicHeis E s).6.curry_left.pow 2, ?_⟩, ?_, ?_, ?_, fun x h ↦
    V.mem_ratVectors_iff.2 (mem_ratVectors.2 fun i ↦ mem_ratAdeles_of_psi fun a ↦
    cast ?_ (h (V.J⁻¹ *ᵥ Pi.single i (star (j⁻¹ * a))))), fun x h ↦ V.vecAtPoint_injective
    (star_injective (.trans (dotProduct_eq_zero _ fun w ↦ eq_zero_of_forall_stdAddChar_eq_one
    fun u ↦ cast ?_ (h (stdForm E s *ᵥ toAdele (j⁻¹ : E) • u • w))) (by simp)))
  iterate 4 simp [ratVectors, beta_vecAtPoint_eq_one, mul_pow]
  repeat simp [-Pi.single_apply, adelicHeis, sq, vecAtPoint, comp_def, Circle.ext_iff, ← map_add,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← add_mul, ← map_mul, ← mul_assoc (toAdele j),
    j_ne_zero, mul_assoc, map_J_inv, star_mulVec_dotProduct, RingHom.map_mulVec,
    -mulVec_single, -single_vecMul, Pi.apply_single fun _ ↦ @toAdele E ..]

lemma summable_modelInner : Summable fun γ ↦ modelInner f' (heisOp (V.vecAtPoint γ) f) :=
  (wiener_bound (modelInner f') (u := _root_.GRHPack.Heisenberg.IsVacuum.vacElem) (by simp [vacuumFn]) (.id _) f'.2.1 id
  (by simp [← conj_modelInner])).elim fun _ ⟨k, _, h⟩ ↦ .of_enorm
  ((h V.vecAtPoint.toAddMonoidHom f).trans_lt ((isCovolOneLattice_ratVectors.finite_preimage
  (k.preimage_smul V.x⁻¹)).cast_ncard_eq ▸ by tauto)).ne

namespace IsRatInvariant

include h' hℓ

lemma isContPeriodic : IsContPeriodic V.ratVectors fun x ↦
  ℓ (heisOp x f) * conj (ℓ' (heisOp x f')) := ⟨by fun_prop,
  fun _ g x ↦ by simp [← h' _ g (heisOp x _), ← hℓ _ g (heisOp x _), mul_mul_mul_comm]⟩

include hc

lemma quotMean_eq : quotMean V.ratVectors (fun x ↦ ℓ (heisOp x f) * conj (ℓ' (heisOp x f'))) =
  c * modelInner f' f := hc ▸ integral_form_eq_mul_modelInner (fun _ ↦
  (innerSL ℂ).bilinearComp (ℓ' ∘L _) (ℓ ∘L _)) (h'.isContPeriodic hℓ · · |>.integrable_out)
  (by simpa [mul_mul_mul_comm] using! fun _ _ _ ↦ quotMean_translate (h'.isContPeriodic hℓ ..) _) ..

lemma hasSum_modelInner : HasSum (fun γ ↦ c * modelInner f' (heisOp (V.vecAtPoint γ) f)) (ℓ f * conj
  (ℓ' f')) := by simpa using isDualFamily_beta_sq.fourier_inversion (h'.isContPeriodic hℓ ..)
                   ((summable_modelInner ..).mul_left c) (fun γ ↦ by
  simp [← h'.quotMean_eq hℓ hc]; congr with x
  simp [← hℓ _ ⟨γ, rfl⟩ (heisOp x _), add_comm, field, mul_assoc]) 0

end IsRatInvariant

namespace IsThetaFunctional

include h

lemma injective_apply_heisOp : Injective fun f x ↦ θ (heisOp x f) := fun _ _ e ↦
  sub_eq_zero.1 (eq_zero_of_modelInner_self
  (by simp [← (h.1.quotMean_eq h.1 h.2 ..).trans (one_mul _), congrFun e]))
end IsThetaFunctional
end Space
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Weil.Construction.PairDefs
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.hasFiniteType_of_isLevel _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGpPadicComplex _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instInvertibleMatrixComplexComplexLinearPart _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.firstMinimum_le_one _root_.GRHPack.Space.height_pos _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Space of data, Heisenberg and Weil operators, vacuum, theta functional, projections.
Heisenberg law, unitarity, continuity, vacuum coefficients, theta product formula for the Weil
representation. Space of maps between hermitian spaces, Weil action of the pair, theta kernel. -/

noncomputable section

open _root_.Circle _root_.Classical _root_.Complex _root_.Equiv _root_.GRHPack.Heisenberg _root_.GRHPack.Matrix _root_.Matrix _root_.NumberField _root_.GRHPack.Space _root_.GRHPack.WeilData _root_.GRHPack.Heisenberg.IsVacuum _root_.Kronecker
variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type _}
  [Fintype n] {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E) {n' : Type _} [Fintype n']
  {s' : n' → ℤˣ}

/-- The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
under the L¹ norm; it depends only on the signs of V. -/
def 𝒮 (_ : Space E n s) := Model (adelicHeis E s) deriving NormedAddCommGroup, NormedSpace ℂ,
  CompleteSpace

/-- The additive map from ℂ^{places × n} to 𝔸^n that multiplies the coordinates at τ by (2π Im
τȷ)^(−1/2) and puts zero at the finite places. -/
def realVec : (InfinitePlace E × n → ℂ) →+ n → 𝔸 E :=
  .mk' (fun y i ↦ ((scaleIdele E).1.1 * (y ⟨·, i⟩), 0)) (by simp [mul_add, funext_iff])

/-- The archimedean part of an adelic vector y in Fock coordinates: the complex numbers (2π Im
τ(ȷ))^{1/2}·y_{i,τ}, indexed by infinite places τ and coordinates i. -/
def realCoord (p : _ × _) := (y p.2).1 p.1 / (scaleIdele E).1.1 p.1

/-- The adelic vector with finite part αx and zero real part, for a finite adelic vector x. -/
def finVec (x : n → _) i := ((0, α.1 * x i) : 𝔸 E)

attribute [local simp] Finset.mul_sum Space.vecAtPoint adelicSum dotProduct realCoord realVec

@[simp] lemma adelicSum_real_eq_realVec s y : (adelicSum E (n := n) s).equiv (y, 0) =
  realVec y := by bound

lemma adelicHeis_beta_eq_prod : (adelicHeis E s).β x y = ∏ i, (adelicHeis E fun _ : Unit ↦
  s i).β (fun _ ↦ x i) fun _ ↦ y i := by simp [adelicHeis, stdForm]; erw
  [← map_prod (coeHom.comp (stdAddChar E).toMonoidHom)]; rfl'

lemma vacuumFn_eq_prod : vacuumFn x = ∏ i, vacuumFn fun _ : Unit ↦ x i := by
  simp [vacuumFn, Finset.prod_ite_zero, ← exp_sum]
  congr; erw [← map_prod (coeHom.comp (ψf E).toMonoidHom)]; rfl'

namespace Space

lemma IsThetaFunctional.comp {V₁ : Space E _ s'} {θ σ} [RingHomIsometric σ] [RingHomInvPair σ σ]
  (h : V.IsThetaFunctional θ) (T : _ →SL[σ] _) (φ : _ ≃ₜ+ _) (hφ : ∀ x ∈ V₁.ratVectors,
  φ x ∈ V.ratVectors) (hρ : ∀ x v, T (heisOp x v) = heisOp (φ x) (T v)) (h1 :
  modelInner (T IsVacuum.vacElem) (T IsVacuum.vacElem) = 1) : V₁.IsThetaFunctional
  (σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL θ ∘SL T) := ⟨by simp_all [IsRatInvariant,
  IsThetaFunctional], by rw [← (one_mul _).trans h1, ← h.1.quotMean_eq _ h.2, ← quotMean_comp _
  (.mk' φ _) _ hφ φ.surjective] <;> simp [*, mul_conj', ↓IsRatInvariant.isContPeriodic, h.1]⟩

/-- The Heisenberg representation y ↦ ϱ(y) of (𝔸^n, β) on the Banach space 𝒮(V). -/
def heisRep : (adelicHeis E s).Rep (𝒮 V) := IsVacuum.heisRep

/-- For an adelic vector y, the Heisenberg operator ϱ(y) on 𝒮(V): the bounded operator sending c
to x ↦ β(y,x)c(x−y). -/
abbrev ϱ := V.heisRep.ρ y

/-- The Weil representation: the homomorphism from the adelic unitary group G to bounded
operators on 𝒮(V) given by ω(g)c = Δ(g) ∫ c(y) ϱ(gy)vac dy. -/
def ω : G E s →* 𝒮 V →L[ℂ] 𝒮 V := weilRep adelicAction

/-- The bounded sesquilinear form ⟨c, c′⟩ = ∫ c̄ c′ over 𝔸^n on 𝒮(V), conjugate-linear in the
first variable. -/
def dataInner : 𝒮 V →L⋆[ℂ] 𝒮 V →L[ℂ] ℂ := modelInner

/-- The vacuum: the function e (Gaussian times twisted lattice indicator) as an element of 𝒮(V). -/
def vacElem : 𝒮 V := IsVacuum.vacElem

/-- For a finite adelic vector x, the operator ψ(½c₀ȷαᾱ x*x) ϱ(αx) on 𝒮(V). -/
def finHeisOp x := stdLattice.semichar x • V.ϱ (finVec x)

/-- For a matrix i over E and spaces V, V' with adelic frames x, x', the adelic matrix x⁻¹ i x'. -/
def ratMap (V' : Space E _ s') (i : Matrix n n' _) := V.x⁻¹.1 * i.map (toAdele (E := E)) * V'.x.1

open _root_.ComplexConjugate _root_.GRHPack.Heisenberg.IsVacuum

attribute [simp] Prod.mk_one_one
  Circle.norm_coe WeilData.j_ne_zero v_uniformizer U.norm_det

end Space

end

end GRHPack


