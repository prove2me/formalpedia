-- Prove2me | Definitions.hex_1e.hex_21.Def_GRHLeanT097
-- name    : GRHLeanT097
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T19:29:13.164389+00:00
-- url     : https://prove2.me/theorems/1e2119ec-ec94-5636-bc10-87825e1f4084
-- title:
--   Definitions bundle GRHLeanT097 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 34 declarations of that development: 9 definitions, 1 inductive type or structure, 1 instance and 23 theorems. The definitions and types are `GRHLean.Gauge.floorConst`, `GRHLean.Gauge.positionsOfSize`, `GRHLean.HasLabel`, `GRHLean.HeckeSizes`, `GRHLean.IsRealFiltration`, `GRHLean.Level.pivotModulus`, `GRHLean.Level.selfNorm`, `GRHLean.TwistingData.deepForms`, `GRHLean.TwistingData.excessCond`, `GRHLean.TwistingData.translatesIn`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Unitary.CongruenceLevel`, `Lib.DiscreteSeries.Bruhat.BigCell`, `Lib.Weil.Unramified.HeckeGL`, `Lib.Weil.Unramified.SphericalHecke`, `New.RealPlace.FlatCharts`, `New.RealPlace.FloorKernels`, `New.RealPlace.LevelGauge`, `New.RealPlace.WeightPlancherel`, `New.TwistedHecke.Counting`, `New.TwistedHecke.RootLemma`, `New.TwistedHecke.TwistingData`.
--
--   **Imports.** It imports the bundles `GRHLeanT066`, `GRHLeanT074`, `GRHLeanT076`, `GRHLeanT077` and `GRHLeanT078` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT114` and `GRHLeanT116`; the statements `GRHLean.TwistingData.exists_depth_factorization`, `GRHLean.TwistingData.exists_le_weight_of_mem_deepForms`, `GRHLean.TwistingData.exists_projector`, `GRHLean.TwistingData.finrank_excessCond_le_volume`, `GRHLean.TwistingData.hasType_twisted_hecke`, `GRHLean.TwistingData.index_mul_finrank_excessCond_le`, `GRHLean.TwistingData.of_pairing` and `GRHLean.exists_line_orbit_sums`; the proofs of `GRHLean.IsExponent.eq_zero_of_eq_zero_on_spherical`, `GRHLean.TwistingData.exists_depth_factorization`, `GRHLean.TwistingData.exists_le_weight_of_mem_deepForms`, `GRHLean.TwistingData.hasType_twisted_hecke`, `GRHLean.TwistingData.index_mul_finrank_excessCond_le`, `GRHLean.TwistingData.of_pairing` and `GRHLean.exists_line_orbit_sums`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Instances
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
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Rify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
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
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Definitions.hex_86.hex_24.Def_GRHLeanT066
import Definitions.hex_a3.hex_23.Def_GRHLeanT074
import Definitions.hex_7d.hex_74.Def_GRHLeanT076
import Definitions.hex_91.hex_70.Def_GRHLeanT077
import Definitions.hex_e8.hex_24.Def_GRHLeanT078

section
-- module Solutions.GRHLean.Lib.Adelic.Unitary.CongruenceLevel
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.discreteTopology_Gamma _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.G.mat_neg _root_.GRHLean.G.mat_reindex _root_.GRHLean.G.mat_sum _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.finIdeleAbs_locIdele _root_.GRHLean.ideleAt_locIdele _root_.GRHLean.ideleAt_locIdele_of_ne _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isBiInvariant_basicDoubleCoset _root_.GRHLean.iwahoriDegree _root_.GRHLean.locIdele_of_ne _root_.GRHLean.locIdele_same _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_idelesUnitOff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOrZero_eq_zero _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: congruence subgroups and level structures of adelic groups. Here levels are taken
in the unitary group of the identity form. They are preimages of subgroups of the reductions at
finitely many split places, or principal levels of a global modulus. Source: V. Platonov, A.
Rapinchuk, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.

Known result: the Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Row operations write every element as unitriangular times monomial times an element
of the pro-p Iwahori group, and that group factors into upper and lower parts. Only existence is
proved, with no double cosets of the Iwahori group and no uniqueness. Source: Iwahori–Matsumoto,
Publ. IHES 25 (1965); Casselman, Introduction to admissible representations of p-adic groups: GL_n
(notes), §13.

Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Reduction maps, principal levels, levels cut out by reductions at split places; index.
Parahoric and pro-p Iwahori groups, dominant cone, exponents, multiplicativity of U-operators.
Principal congruence subgroups: neighbourhood basis, index bound, quotients of profinite
integers. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

section

open _root_.Function _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.IsLocalRing _root_.GRHLean.Subgroup _root_.Subgroup _root_.GRHLean.Kf _root_.GRHLean.Gf _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Valued _root_.algebraMap
variable {n ι R S E : Type*} [Fintype n] [CommRing R] [CommRing S] [Field E] [NumberField E]
  {w : FinPlace E} {a b : 𝓞 E}

variable [IsCMField E] (n a) {f : Ô E →+* S}

variable {n a k} (hk : k ∈ principalLevel n a) {k : Kf E n}

variable (w : ι → FinPlace E) (H : Subgroup (∀ i, GL n (ResField (w i))))

variable {w H}

variable [Finite ι]

variable [h : IsConjApart w]

/-- Known result: Congruence subgroups and level structures of adelic groups. -/
lemma relIndex_levelOf : (levelOf w H).relIndex (Kf ..) = H.index := (congrArg _ (comap_map_eq_self
  (by simp))).trans (H.index_comap_of_surjective (exists_reduceFamily_eq · |>.imp (by simp)))

end

section

open _root_.GRHLean.Finset _root_.Finset _root_.Equiv _root_.IsLocalRing _root_.GRHLean.Matrix _root_.Matrix _root_.Valued _root_.GRHLean.WithZero _root_.WithZero

attribute [-simp] _root_.map_add _root_.map_sub

variable {n R : Type*} [Fintype n] [CommRing R]

attribute [local simp] Perm.inv_def BlockTriangular diagonal_apply Matrix.single transvection
  PEquiv.mul_toMatrix_toPEquiv PEquiv.toMatrix_mul_apply Units.val_inj mem_intGL_iff_det zero_lt_iff

attribute [simp] Representation.inv_apply_eq_iff

variable (σ : Perm n) {i j : n} (h : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

attribute [local grind .] Valuation.zero_iff mul_lt_of_lt_of_le_one one_pos zero_le zero_lt_iff

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

variable {P : GL n F → Prop} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) {t : n →
  Fˣ}

instance instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric {N b} : CompactSpace (@blockParahoric F _ _ N b) := isCompact_residuePreimage.compactSpace

end

attribute [-simp] IsUnit.dvd

open _root_.GRHLean.Nat _root_.Nat _root_.Circle _root_.NumberField _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHLean.Subgroup _root_.Subgroup _root_.GRHLean.Kf _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap
variable {E} [Field E] [NumberField E] {n} [Fintype n] {a b : 𝓞 E} (h : a ≠ 0) {ι} [Fintype ι]
  {w : ι → FinPlace E}

attribute [local simp] Subtype.ext_iff map_eq_one mem_span_singleton dvd_def principalLevel

lemma card_GL_le R [CommRing R] [Finite R] : Nat.card (GL n R) ≤ .card R ^ Fintype.card n ^ 2 :=
  (card_le_card_of_injective _ Units.val_injective).trans (by simp [Matrix, card_pi, sq, pow_mul])

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.Bruhat.BigCell
attribute [-instance] _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpace𝔸f _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.measureSpaceU _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_snd _root_.GRHLean.G.mat_sum _root_.GRHLean.Gauge.one_le_Lambda _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.floorWeight_mul_left _root_.GRHLean.Level.floorWeight_ne_zero_and_ne_top _root_.GRHLean.Level.invWeight_mul _root_.GRHLean.Level.isNear_mul_iff _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Level.volume_floorValues_ne_zero_ne_top _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.U.norm_det _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.compactMean_eq_self _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.skewColumnEquiv_spec _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of measure and integration (textbook or folklore).

Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
(known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).

This file: Product integrals, measurability, and L² bounds of integral operators multiply over
products. The unipotent character written as a trace against a matrix. Heisenberg floors, their
measures, quadric charts and convolution towers over an abstract place. Open Bruhat cell of a
unitary group: existence from nonzero minors, and uniqueness. -/

noncomputable section

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fin _root_.Classical _root_.Fintype
variable {V Y X I A} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace X] [Monoid A] (c : Aˣ)

seal CStarMatrix

open _root_.GRHLean.Matrix _root_.Matrix _root_.Sum _root_.Function _root_.ENNReal _root_.Filter _root_.GRHLean.TraceOne _root_.GRHLean.Place _root_.GRHLean.U _root_.GRHLean.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l}

attribute [local simp ↓] star_form mconv_dirac dirac_mconv lintegral_prod lintegral_map comp_def

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι : Type) [Fintype ι] (T : 𝔰.Form A)
  (m : ℕ) {n k Z : Type} [Fintype n] [Fintype k]

attribute [local simp ←] Matrix.ext_iff

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν] (σ : ℕ →
  Measure T.G) [∀ l, SFinite (σ l)] {i j} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

variable {σ}

lemma descConv_succ i : descConv σ 0 (i + 1) =
  σ i ∗ₘ descConv σ 0 i := by simp [↓descConv_add, descConv]

variable [H : IsHermUnit T.splitGram]

lemma ascConv_heisenbergMeasure_succ : (ascConv heisenbergMeasure (j + 1) : Measure T.G) =
  heisenbergMeasure j ∗ₘ ascConv heisenbergMeasure j :=
  (mconv_comm_of_ae (ae_mem_floorUnipotent.mono (ascConv_heisenbergMeasure_dirac_comm · ·.1))).symm

lemma ascConv_heisenbergMeasure_invariant : s ∈ unipotentBelow
  j → let α := ascConv heisenbergMeasure j; α ∗ₘ dirac s = α ∧ dirac s ∗ₘ α = α := by
  apply unipotentBelow_induction; simp; grind [ascConv, ascConv_heisenbergMeasure_succ,
    _=_ mconv_assoc, =_ dirac_mconv_dirac, → heisenbergMeasure_mconv_dirac]

lemma ae_ascConv_mem_unipotentBelow : ∀ᵐ x ∂ascConv heisenbergMeasure j, x ∈ T.unipotentBelow j :=
  j.rec (by simp [ascConv]) fun _ h ↦ ae_mem_mconv (h.mono (by grind)) (ae_mem_floorUnipotent.mono
  fun _ ↦ (·.2)) (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Cosets of minuscule Hecke operators of GL_n indexed by residue subspaces; local
congruence groups. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

open _root_.GRHLean.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.GRHLean.DoubleCoset _root_.DoubleCoset _root_.GRHLean.Set _root_.Set _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset _root_.GRHLean.WithZero _root_.WithZero _root_.Projectivization


variable (n : Type*) {A W E : Type*} [Fintype n] [Field E] [NumberField E] (w :
  FinPlace E) [CommRing A] [AddCommGroup W] [Module A W]

attribute [local simp] WithZero.exp_neg

variable {n w π j g i g' m} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w)) (hg : g ∈ basicDoubleCoset n w j)

/-- Lifting the exponent in GL_n(E_w): if the natural number q lies in the prime 𝔭 of w and g ≡
1 mod 𝔭, then g^(q^k) ≡ 1 mod 𝔭^(k+1). -/
lemma pow_pow_mem_localCongruence {q : ℕ} (hq : ↑q ∈ w.1) (h : g ∈ localCongruence n w 0) k :
    g ^ q ^ k ∈ localCongruence n w k := k.rec (by simpa) fun k ih ↦ ⟨pow_mem h.1 _, by
  erw [pow_mul, ← mul_geom_sum]
  use v_matrix_mul_le (d := exp (-1)) ih.2
    (by simpa using! (v.leSubmodule _).matrix.add_mem (sum_mem (t := range q) fun _ _ ↦
    (pow_mem (pow_mem h _) _).2) (y := q) (by erw [diagonal_mem_matrix_iff] <;> simp_all
    [← lt_mul_exp_iff_le, ← w.intValuation_lt_one_iff_mem, ← v_algebraMap_eq_intValuation]))⟩

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Unramified.SphericalHecke
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Spherical Hecke operators at split places commute, are adjoint, and are simultaneously
diagonalisable. Weights, Hecke polynomials, eigenforms, labels and expected Hodge-Tate jumps. Hecke
polynomial at a split place, as operator; spherical eigenvectors. Lifts of finite reductions to K;
action of normalising finite group on level vectors. -/

section

open _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.GRHLean.Gf _root_.GRHLean.Set _root_.Set _root_.NumberField.Set _root_.RingHom _root_.Polynomial
variable {n A W W' E : Type*} [Fintype n] [Field E] [NumberField E] [IsCMField E] [CommRing A]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {w u : FinPlace E}
  (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W} (hw : w.IsSplit)
  (hu : _ ≠ u) (i : ℕ) (j : ℕ)

variable {π} {σ : A →+* A} {Z : Type _} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z)
  {v' : W'} (hv : v ∈ sphericalAt π w)

include hv

omit hv

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] (f : Gf E n → M → ℂ)

/-- At the split place w, GL_n(O_w) translates f through GL_n(k_w), and the element Σ Ξ̄(x) x of
the group algebra does not kill f. -/
def HasLabel {w} (hw : _ ≠ w) (Ξ : _ → ℂ) :=
  (∀ k, reduceGL k = 1 → rightRegular ℂ _ _ (atSplit hw k.1) f = f) ∧ ∑ᶠ x,
  star (Ξ x) • rightRegular ℂ _ _ (atSplit hw (Function.surjInv reduceGL_surjective x).1) f ≠ 0

end

variable {n ι A W E : Type*} [Fintype n] [Field E] [NumberField E] [NumberField.IsCMField E]
  {w : ι → FinPlace E} [CommRing A] [AddCommGroup W] [Module A W] {π : Representation A (Gf E n) W}
  {H : Subgroup (∀ i, GL n (ResField (w i)))} {χ : H →* A}

variable [Finite ι] [IsConjApart w] (s : ∀ i, GL n (ResField (w i)))

attribute [local grind] _root_.GRHLean.liftResidue
lemma liftResidue_mem_supportedOn : (liftResidue s).1 ∈ Gf.supportedOn n (.range w) := by grind

open _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Polynomial _root_.Classical _root_.NumberField

attribute [local simp] heckeGL heckePolyOp heckePolyEval IsSphericalWith mul_smul

end GRHLean
end

section
-- module Solutions.GRHLean.New.RealPlace.LevelGauge
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousStar𝔸f _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAddHaarMeasureLocFieldVolume _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAddHaarMeasure𝔸fVolume _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpace𝔸f _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSigmaFinite𝔸Volume _root_.GRHLean.instSigmaFinite𝔸fVolume _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_𝔸 _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.measureSpaceU _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_snd _root_.GRHLean.G.mat_sum _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.Level.floorWeight_mul_left _root_.GRHLean.Level.floorWeight_ne_zero_and_ne_top _root_.GRHLean.Level.invWeight_mul _root_.GRHLean.Level.isNear_mul_iff _root_.GRHLean.Level.volume_floorValues_ne_zero_ne_top _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.U.norm_det _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.compactMean_eq_self _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.skewColumnEquiv_spec _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: general results applied to the objects of this proof.

Part of: Tower method: pairings of kernels bounded floor by floor (see New.RealPlace.LocalTheorem).

This file: Invariant measure as a tower of big cells; definitions of level, gauge, weights,
pairing kernels.

Letters: H_l is `Shape.Form.GT`, Q_l is `Shape.Form.unitriGroup`, 𝒩_{<l} is
`Shape.Form.unipotentBelow`, η_l is `Place.heisenbergMeasure`, w_p is `weylElem`, f is the frame
(e₁, …, e_ϱ, z); the module md, the character ψ and the Plancherel constant c are fields of
`Place`. -/

noncomputable section


open _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHLean.FI _root_.ENNReal _root_.Fintype _root_.GRHLean.Place _root_.GRHLean.TraceOne _root_.Function _root_.Filter
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] (ι)
  [Fintype ι] {𝔰 : Shape} (T : 𝔰.Form A) (m) [IsHermUnit T.splitGram] {l i j}

variable {ι T m} {ν ρ} [SFinite ν] [SFinite ρ] {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞}
  (F : Level ι T m) (b : Fin 𝔰.n)

namespace Level

variable {F}

lemma descConv_floorMeasure_succ (h : l < 𝔰.ϱ) : descConv F.floorMeasure l (i + 1) = (weylLaw l ∗ₘ
  descConv F.floorMeasure (l + 1) i) ∗ₘ heisenbergMeasure l := by rw [descConv, floorMeasure,
  ite_eq_left h, ← mconv_assoc, mconv_comm_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono fun s k
  ↦ by simp (disch := first | fun_prop | lia) [dirac_mconv, mconv_dirac, Measure.map_map,
  comp_def, floorWeyl, (commute_weylOn _ k).inv_left.eq])]

/-- For j ≤ ϱ and measurable Φ ≥ 0, ∫ Φ(w_q⁻¹w_p x) dθ(x) = ∏_{a=1}^{j}
md(p_a/q_a)^{|κ|+2(ϱ−a+1)} ∫ Φ dθ, where θ = θ_{ϱ+1} ∗ ⋯ ∗ θ₀ and w_p, w_q have length j. -/
lemma lintegral_weylRatio_mul {p q} : j ≤ 𝔰.ϱ → Measurable Φ → ∫⁻ x, Φ (weylRatio j p q *
  x) ∂F.upperMeasure 0 = (∏ a ∈ .range j, md (p a / q a).1 ^ (𝔰.k + 2 * (𝔰.ϱ - a))) * ∫⁻ x,
  Φ x ∂F.upperMeasure 0 := j.rec (by simp [weylRatio]) fun j ih hj _ ↦ by
  rw [Finset.prod_range_succ_comm, mul_assoc, ← ih, upperMeasure, (by lia : _ - 0 =
    j + (𝔰.ϱ - j + 2)), descConv_add, descConv_floorMeasure_succ, mconv_assoc, mconv_assoc]
  repeat rw [lintegral_mconv, lintegral_map, lintegral_withDensity_eq_lintegral_mul]
  rw [lintegral_eq_mul_lintegral_map (map_mul_volume (p j / q j)), lintegral_map,
    ← lintegral_const_mul, ← lintegral_const_mul, lintegral_congr_of_ae_imp ae_isUnit]
  all_goals first | fun_prop | lia | simp [mul_pow, ← mul_assoc]
  congr! 5; grind [=_ pow_succ']; ext
  simp [coe_weylRatio, floorWeyl, weylOn, division_def, Ring.mul_inverse_rev]
  grind [Units.inv_mul, =_ star_mul, oppositeIndex_spec]

lemma ae_stackMeasure_mem : ∀ᵐ x ∂F.stackMeasure l i, x ∈ GT l :=
  ae_descConv_mem (ae_mem_mconv (eventually_and.1 ae_mem_floorUnipotent).1 ae_floorMeasure_mem)

/-- The measure 𝗆_j = (η_{j−1}∗θ_{j−1}) ∗ ⋯ ∗ (η₀∗θ₀) equals η_{<j} ∗ θ_{[0,j−1]}, where
θ_{[0,j−1]} = θ_{j−1} ∗ ⋯ ∗ θ₀. -/
lemma stackMeasure_zero_eq : F.stackMeasure 0 j =
  ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := j.rec (by simp! [descConv])
  (by grind [descConv_succ, ascConv_heisenbergMeasure_succ, _=_ mconv_assoc,
  mconv_comm_of_ae (F.ae_floorMeasure_mem.mono ascConv_heisenbergMeasure_dirac_comm)])

variable [F.groupMeasure.IsHaarMeasure]

variable (F) (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

/-- The integral ∫ |k_{j+1}(σg, σy)| dθ_j(σ), with k_{j+1} the averaged kernel
`Level.upperPairing`. -/
def pivotModulus := ∫⁻ σ, ‖F.upperPairing (j + 1) k (σ * g) (σ * y)‖ₑ ∂F.floorMeasure j

/-- The integral 𝖹_j(x) = ∫ 𝖻_j dθ_{[0,j−1]} of `Level.weightedSquareSum` at the position x, where
θ_{[0,j−1]} = θ_{j−1} ∗ ⋯ ∗ θ₀. -/
def selfNorm := ∫⁻ g, F.weightedSquareSum k x j g ∂descConv F.floorMeasure 0 j

end Level

/-- The set of positions x in Cm such that (x − 1)/g has size 1, g the unit of the level. -/
def Gauge.positionsOfSize (Γ : Gauge F) :=
  {x ∈ F.positions | Γ.HasMatSize 1 (F.g⁻¹.1 • (x.1.1 - 1))}
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.RealPlace.FlatCharts
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGpPadicComplex _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpace𝔸f _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpace𝔸f _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.measureSpaceU _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.U.norm_det _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.skewColumnEquiv_spec _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Gauge estimates: flat charts, fibre masses, nearness, supports and weights on floors. -/

open _root_.GRHLean.Finset _root_.Finset _root_.Sum _root_.GRHLean.HyperbolicBasis _root_.ENNReal _root_.Function _root_.GRHLean.Level _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.GRHLean.Place _root_.Set _root_.GRHLean.Size _root_.GRHLean.TraceOne
  _root_.MeasureTheory.Measure

attribute [local simp] mul_eq_top Fintype.card_subtype IsUnit.pow fromBlocks_mulVec mulVec_sub
  vecsOfSize Size.neg_star_mem_ofSize Size.zero_one_mem_ofSize inclMatrix ite_mem mul_assoc mul_sub
  smul_sub sub_mul

variable {A ι} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A]
  [Fintype ι] {C K M m i j p q} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x y σ ξ : T.G} (h : ξ ∈ unitriGroup j)

/-- Let u be a unit, v in V_{a+1}. If the column e*_{a+1} of (ν·ν(v,β) − 1)/u has size i for
some ν in 𝒩_{<a}, then v/u and (β − τh(v,v))/u have size i. -/
lemma Size.mem_vecsOfSize_of_heisenbergElem {S : Size T} {u :
  Aˣ} {t} : let v := inclMatrix A (↑) *ᵥ t.1; (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν *
    heisenbergElem a t).1.1 - 1) · (eStar a)) ∈ S.vecsOfSize i) → u⁻¹.1 • v ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2 - (inferInstance : Place A).τ * star v ⬝ᵥ T.splitGram *ᵥ v) ∈ S.ofSize i := fun ⟨ν, hν, h⟩ ↦ by
  have E n k l := congr(_ * ($(unipotentBelow_mulVec_apply hν n k l) - _) ∈ _).mp (h k)
  simp [heisenbergElem, eichlerMap, vecMulVec, inclMatrix_val_mulVec, -inclMatrix] at *; grind

lemma Level.floorWeight_succ : F.floorWeight (a + 1) x y =
  F.floorWeight a x y * volume (F.floorValues a x y) ^ F.volumeExponent := by
  simp [floorWeight, filter_gt_eq_Iio, prod_Iio_mul_eq_prod_Iic, filter_ge_eq_Iic]

namespace Gauge

/-- For a unit u and measurable Ψ, suppose Φ(ν(v,β)) ≠ 0, v ∈ V_{a+1}, forces Φ(ν(v,β)) ≤ Ψ(v/u)
and column e*_{a+1} of (ν'ν(v,β)⁻¹−1)/u of size j for some ν' ∈ 𝒩_{<a}. Then ∫Φ dη_a ≤
fl_a(u)Λ^{j+2}∫_{size j}Ψ dv. -/
lemma lintegral_heisenbergMeasure_le {Φ Ψ : _ → _} (u : Aˣ) (k : ∫⁻ x in Γ.vecsOfSize j,
  Ψ x ∂floorVolume a.succ ≤ M) (h : ∀ t, let n := heisenbergElem a t; Φ n ≠ 0 →
    (∃ ν ∈ T.unipotentBelow a, u⁻¹.1 • (((ν * n⁻¹).1.1 - 1) · (eStar a)) ∈ Γ.vecsOfSize j) ∧
  Φ n ≤ C * Ψ (u⁻¹.1 • inclMatrix A (·.1) *ᵥ t.1)) (e : F.floorModulus a u * (Γ.Λ ^ (j + 2) * M) ≤
  K := by simp [floorModulus]; ring_nf; gcongr <;> simp) (m : Measurable Ψ := by fun_prop) : ∫⁻ n,
  Φ n ∂heisenbergMeasure a ≤ C * K := by
  grw [← e, mul_rotate', mul_rotate, floorModulus, mul_mul_mul_comm, mul_assoc, heisenbergMeasure,
    dite_eq_left, ← k, ← lintegral_mul_const, setLIntegral_map, ← lintegral_indicator_le,
    lintegral_map_le, ← lintegral_mul_const', lintegral_prod_le,
    lintegral_eq_mul_lintegral_map (map_mulVec_volume _ (u.1 • 1) _), lintegral_map_le]
  gcongr; simp [↓card_succ_le_floorOf]
  choose V E using fun {t} n ↦
    mem_vecsOfSize_of_heisenbergElem (heisenbergElem_inv (T := T) ▸ (h t n).1)
  grw [← setLIntegral_eq_of_support_subset .rfl, setLIntegral_mono _ fun t n ↦ ?_,
    setLIntegral_const, skewMeasure_le_of_sub_mem u⁻¹ fun z h y k ↦ Eq.subst (by simp; ring)
    (sub_mem_ofSize (Γ.mul_mem_ofSize Γ.data_mem_ofSize.2.2 (sub_mem_ofSize (E k.1) (E h.1)))
    (mem_ofSize_mono (sub_mem_ofSize (E h.2) (E k.2))))]
  any_goals grw [(h _ n).2, mul_comm, indicator_of_mem (by simpa [mulVec_neg] using V n)]
  repeat' first | fun_prop | simp [one_le_c_and_ne_top, ↓measurableSet_vecsOfSize, smul_smul,
    mul_pow, ← pow_mul, ← rpow_mul_natCast]
  grw [volume_le]; bound

lemma measurableSet_positionsOfSize : MeasurableSet Γ.positionsOfSize :=
  F.box_spec.2.inter ((Γ.isCompact_ofSize 1).matrix.measurableSet.preimage (by fun_prop))

/-- Let g lie in the box, and let x, y be positions with (x−1)/𝑔 and (y−1)/𝑔 of size 1, 𝑔 the
unit of the level. Then (gx(gy)⁻¹ − 1)/𝑔 has size 14. -/
lemma conj_mul_inv_close_to_one (hg : g ∈ F.boxSet) (h : x ∈ Γ.positionsOfSize) (k :
  y ∈ Γ.positionsOfSize) (e : σ = g * x * (g * y)⁻¹) : Γ.HasMatSize 14 (F.g⁻¹.1 • (σ.1.1 - 1)) := by
  simpa [e] using ((Γ.hasMatSize_box hg).mul (h.2.sub k.2)).mul (((Γ.hasMatSize_box hg).mul fun a
    b ↦ by simpa using sub_mem_ofSize (Γ.mul_mem_ofSize Γ.data_mem_ofSize.1
    (k.2 a b)) (Γ.neg_star_mem_ofSize.1.2 (HasMatSize.one a b))).inv (x := g * y))

/-- Let p, q be heads of length j for a gauge S, with c/g of Γ-size 1 for c of S-size 10(ϱ+1) if
j ≠ 0. If ux, vy lie in the box (u, v ∈ 𝖴), (vy−ux)/g has Γ-size 2, w_p⁻¹x, w_q⁻¹y are near
at j, and each 𝔤_a(x,y), a > j, holds a unit with inverse of Γ-size 1, then (x⁻¹y−1)/g has
Γ-size 99(ϱ+1). -/
lemma hasMatSize_sub_one_of_floorValues {q} (S : Gauge F) (hj : j ≤ 𝔰.ϱ) (hp : S.IsHead j p) (hq :
  S.IsHead j q) (hS : j ≠ 0 → ∀ c ∈ S.ofSize (10 * 𝔰.n), F.g⁻¹ * c ∈ Γ.ofSize 1) : (∃ u ∈ T.besselU,
  ∃ v ∈ T.besselU, u * x ∈ F.boxSet ∧ v * (x * y) ∈ F.boxSet ∧ Γ.HasMatSize 2 (F.g⁻¹.1 • ((v *
  (x * y)).1.1 - (u * x).1.1))) → F.IsNear j ((weylElem j p)⁻¹ * x) → F.IsNear j ((weylElem j q)⁻¹ *
  (x * y)) → (∀ a, j ≤ a.1 → ∃ c : Aˣ, ↑c ∈ F.floorValues a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) → Γ.HasMatSize
  (99 * 𝔰.n) (F.g⁻¹.1 • (y.1.1 - 1)) := fun ⟨u, hu, v, hv, k, n, d⟩ l o hc ↦ .mono
  (by simpa using (Γ.hasMatSize_box k).inv.mul (d.mono.sub (.mul (hasMatSize_one_sub_inv (c := 6)
  ((unipotentBelow_eq_besselU .refl).ge (mul_mem hv (inv_mem hu))) ⟨F.star_g, Γ.data_mem_ofSize.1⟩
  fun a _ ↦ if e : a < j then have z := (hS e.ne_bot _ <| (head_entries_mem_ofSize S.hasMatSize_box
    hj l ⟨mem_unitriGroup_of_mem_besselU hu, k⟩ hp e).2.2 ·)
  ⟨u.1.1 *ᵥ Pi.single (eStar a) 1, by grind [unitriGroup_mulVec_dual (mem_unitriGroup_of_mem_besselU
    hu)], (mem_ofSize_mono <| by simpa using Γ.mul_mem_ofSize Γ.data_mem_ofSize.1 <| z ·),
    fun i ↦ by simpa [↓mulVec_mulVec] using mem_ofSize_mono (sub_mem_ofSize (z i) (hS e.ne_bot _
    ((head_entries_mem_ofSize S.hasMatSize_box hj o ⟨mem_unitriGroup_of_mem_besselU hv, n⟩ hq e).2.2
    i)))⟩ else (hc a (by lia)).elim fun c ⟨⟨w, ⟨⟨m, r⟩, z⟩, e⟩, h⟩ ↦ ⟨c⁻¹.1 • u *ᵥ w, by simp; grind
  [c.inv_mul, unitriGroup_mulVec_dual (mem_unitriGroup_of_mem_besselU hu)], (mem_ofSize_mono <| by
  simpa using Γ.mul_mem_ofSize h <| (Γ.hasMatSize_box k).mulVec (Γ.hasVecSize_ball m) ·),
  fun i ↦ by simpa using (Γ.mul_mem_ofSize h (sub_mem_ofSize (mem_ofSize_mono ((Γ.hasMatSize_box
  n).mulVec (Γ.hasVecSize_ball r) i)) (d.mulVec (Γ.hasVecSize_ball m) i)))⟩) (Γ.hasMatSize_box n))))
end Gauge

end GRHLean
end

section
-- module Solutions.GRHLean.New.RealPlace.FloorKernels
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instMeasurableInvG _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.measureSpaceU _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.skewColumnEquiv_spec _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Laws of floor kernels; pairing on one floor is integral of next floor's pairings. -/

namespace Level

open _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)

lemma exists_ne_zero_of_pivotModulus (h : F.pivotModulus l k g y ≠ 0) : ∃ x ∈ GT l,
  k (x * g) (x * y) ≠ 0 := (exists_ne_zero_of_ae ae_floorMeasure_mem h).elim fun σ
  h ↦ by grind [exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem) (ne_bot_of_le_ne_bot h.2
  (enorm_integral_le_lintegral_enorm _)), mul_mem, =_ mul_assoc, enorm_zero]

lemma lintegral_upperPairing_sq_le (hl : l ≤ 𝔰.ϱ) : ∫⁻ σ, ‖F.upperPairing (l + 1) k (σ * g)
  (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤ F.weightedSquareSum k x l g
  / F.floorWeight l g x := by rw [weightedSquareSum]; simp_all [← lintegral_const_mul',
  ENNReal.le_div_iff_mul_le, mul_comm, lintegral_mono_fn', weightedSquare]

namespace IsPairingKernel

include hk

lemma mono (h : j ≤ l) : F.IsPairingKernel l k d :=
  {hk with conj_eq_self := (hk.conj_eq_self · <| floorGroup_anti h ·)}

lemma selfNorm_eq_add_succ (hl : l ≤ 𝔰.ϱ) : F.selfNorm l k x = ∫⁻ g, F.weightedSquare l k x
  g ∂descConv F.floorMeasure 0 (l + 1) + F.selfNorm (l + 1) k x := by erw [← lintegral_add_left,
  descConv_succ, lintegral_mconv_symm] <;> first | fun_prop | grind [weightedSquareSum, selfNorm]

lemma selfNorm_le_selfNorm_zero (hl : l ≤ 𝔰.n) : F.selfNorm l k x ≤ F.selfNorm 0 k x := by
  induction' l with l <;> grind [selfNorm_eq_add_succ (l := l), le_add_self]
end IsPairingKernel
end Level

end GRHLean
end

section
-- module Solutions.GRHLean.New.RealPlace.WeightPlancherel
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Three weight integrals and sliced Plancherel bounds on quadrics and Heisenberg
radicals. -/

open _root_.ENNReal _root_.GRHLean.FI _root_.Fintype _root_.GRHLean.Level _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Place _root_.ProbabilityTheory _root_.Set _root_.GRHLean.Size _root_.GRHLean.U

attribute [-simp] conjTranspose_fromRows_eq_fromCols_conjTranspose

attribute [local simp] AddChar.map_add_eq_mul IsHermUnit.conjTranspose_eq mulVec_neg
  indicator_apply_le' ascConv heisenbergElem_mulVec mul_add mul_assoc star_mulVec_dotProduct

variable {A ι} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] {m j} {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F : Level ι T m} (Γ :
  Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k d p}

/-- The constant K_l = fl_l · c^{|ι|} · Λ^{4600(ϱ+1)} of floor l, where fl_l = `Level.floorModulus`
at the unit of the level and c is the Plancherel constant of the place. -/
noncomputable abbrev Gauge.floorConst l := F.floorModulus l * P.c ^ card ι * Γ.Λ ^ (4600 * 𝔰.n)

end GRHLean
end

section
-- module Solutions.GRHLean.New.TwistedHecke.TwistingData
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic
properties. -/

noncomputable section


open _root_.Fintype _root_.GRHLean.Finset _root_.Finset _root_.MvPolynomial _root_.GRHLean.Matrix _root_.Matrix _root_.IsLocalRing _root_.Ideal
variable (k N) (W R R' : Type) [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R')
attribute [local simp ←] prod_pow_eq_pow_sum add_assoc coeff_map Quotient.eq_zero_iff_dvd
attribute [local simp] polyOfCoeffs exponentOf Finsupp.weight_eq_sum prod_prod_type_right
  Fintype.prod_ite_zero prod_univ_sum sum_prod_type_right diagonal_apply linSubst_mul map_bind₁
  AlgHom.ext_iff smul_eq_C_mul

namespace TwistingData

variable {k N W R R'} [NeZero N] (T : TwistingData N W R) (n r : ℕ) (i) (a a' :
  Fin k) {τ} (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × _)

/-- The submodule of vectors F with (ρ(g)F)_β in the ideal I for all β in B and all g in the
Levi subgroup of τ, ρ acting in degree n. -/
def translatesIn τ (I : Ideal R) (B : Set _) := (⟨⟨⟨{F | ∀ g ∈ @levi k W _ τ, ∀ β ∈ B,
  (T.letterRep n g *ᵥ F) β ∈ I}, by aesop⟩, by simp⟩, by simp_all [mul_mem_left]⟩ : Submodule R _)

/-- Columns F such that (ρ(g)F)_β lies in I whenever g is block diagonal with blocks a', k−a'
and β has excess (`TwistingData.excessWeight`) above h at some letter. -/
abbrev excessCond I h :=
  T.translatesIn n (twoBlock k a') I {β | ∃ i, h < (exponentOf β).weight (T.excessWeight i a a')}

/-- The space V_d of forms F of degree n in each letter such that, for all g in GL_k(W), ρ(g)F
has only monomials of depth at least d. -/
abbrev deepForms k n r d := T.translatesIn n 0 ⊥ {β | T.depth k n r β < d}

attribute [local simp] symPowMatrix linSubst polyAction kroneckerPi letterRep pow_mul' excessWeight
  depth blockDiagonal mulVec_eq_sum
attribute [local grind!] TwistingData le_self_pow NeZero

end TwistingData
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.TwistedHecke.RootLemma
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
valuation plus a suitable weight among all translates has exponents obeying linear inequalities
(Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.

General lemmas of commutative and general algebra (textbook or folklore).

This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
filtrations. -/

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal


variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration extends SetLike.GradedMonoid F where antitone : Antitone F

open _root_.MvPolynomial _root_.GRHLean.Matrix _root_.Matrix _root_.Finsupp _root_.SetLike _root_.Nat _root_.Ideal.Quotient _root_.GRHLean.IsRealFiltration _root_.AddSubgroup

end GRHLean
end

section
-- module Solutions.GRHLean.New.TwistedHecke.Counting
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Dimension bounds mod p from flags and a cone volume. For the elementary divisor bound, counting
flags against the volume of a cyclic interlacing cone shows that, mod p, forms whose exponents
nearly obey the Frobenius inequalities in all Levi frames fill at most about one part in the Hecke
operator's degree, and that forms its scaling makes divisible in all frames are rare. Volumes of
interlacing regions, Frobenius amplification and counting by leading terms along flags are known.
Related work: Forrester–Zhang, Corank-1 projections and the randomised Horn problem, 2021 (after
Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over finite fields, Sém. Bourbaki
430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities, 1996.

This file: Flag count; amplification bounds dimension of conditioned forms by flags times lattice
points. Parahoric index times dim `TwistingData.excessCond` is at most (1+κ)m^N; size conditions.
Forms deep in all frames are rare: their mean depth is small. -/

open _root_.Module _root_.Nat _root_.GRHLean.Subgroup _root_.Subgroup _root_.Filter _root_.GRHLean.Finset _root_.Finset _root_.Finsupp _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.MvPolynomial _root_.Real
  _root_.MeasureTheory.Measure

variable {N k W K} [NeZero N] [CommRing W] [IsLocalRing W] [Field K] (T :
  TwistingData N W K) {a a' : Fin k}

/-- Size conditions, with c = 2k(k+1)dN²+2: 0 < 2r ≤ k, κ ≤ 1 ≤ y, 2ℓ = N, Nnk(ℓ+2)+n+k < P^ℓ,
6c+2 ≤ y, 2(N+2)k/y ≤ κ, (y+N(k+1))kP^{3r}+k+2 ≤ n/y, Nn(P^{−2r}+r²/(kP)) ≤ z. -/
def HeckeSizes (P d N k n r ℓ : ℕ) (κ y z : ℝ) := 0 < r ∧ 2 * r ≤ k ∧ κ ≤ 1 ∧ 1 ≤ y ∧ ℓ + ℓ = N ∧
  N * (n * (k * (ℓ + 2))) + n + k < P ^ ℓ ∧ 6 * (2 * ((k + k ^ 2) * (d * N) * N) + 2 :) + 2 ≤
  y ∧ 2 * (N + 2) * k / y ≤ κ ∧ (y + N * (k + 1)) * k * P ^ (3 * r) + k + 2 ≤ y⁻¹ * n ∧ N * n *
  (1 / P ^ (2 * r) + r ^ 2 / (k * P)) ≤ z

end GRHLean
end


