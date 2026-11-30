-- Prove2me | Definitions.hex_b1.hex_96.Def_GRHLeanT065
-- name    : GRHLeanT065
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:42:20.102622+00:00
-- url     : https://prove2.me/theorems/b196bec6-d147-5fc4-bc74-fdefdc50dd13
-- title:
--   Definitions bundle GRHLeanT065 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 8 declarations of that development: 8 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.HeckeL.HeckeContinuation`, `Lib.ClassField.LocalDuality.RealPlaceSymbols`, `Lib.ClassField.Places.AdeleNorm`, `Lib.DiscreteSeries.Rigidity.CasimirBound`.
--
--   **Imports.** It imports the bundles `GRHLeanT046`, `GRHLeanT047`, `GRHLeanT048`, `GRHLeanT049` and `GRHLeanT052` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT082`, `GRHLeanT084`, `GRHLeanT087` and `GRHLeanT088`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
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
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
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
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.Data.Fintype.Card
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
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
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
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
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
import Mathlib.RingTheory.Flat.TorsionFree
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
import Mathlib.RingTheory.Norm.Transitivity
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
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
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
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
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
import Definitions.hex_59.hex_3a.Def_GRHLeanT046
import Definitions.hex_62.hex_d9.Def_GRHLeanT047
import Definitions.hex_ff.hex_ac.Def_GRHLeanT048
import Definitions.hex_31.hex_1b.Def_GRHLeanT049
import Definitions.hex_94.hex_4b.Def_GRHLeanT052

section
-- module Solutions.GRHLean.Lib.ClassField.Places.AdeleNorm
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_sum _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.Kf.map_apply _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.det_star _root_.GRHLean.entryMask _root_.GRHLean.finIdeleAbs_locIdele _root_.GRHLean.finIdeleAbs_principalIdele _root_.GRHLean.ideleAbs_det_map_toAdele _root_.GRHLean.ideleAbs_nonneg_and_ne_zero _root_.GRHLean.ideleAbs_pos _root_.GRHLean.ideleAbs_star _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_stdForm _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.psi_toAdele _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.star_normNegOne_mul_self _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.stdForm_mul_self _root_.GRHLean.stdForm_one _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Ideles to ideals and class group; large S; open subgroups that contain the principal
ideles of totally positive elements have finite index.
Dirichlet–Chevalley–Hasse S-unit theorem: finite generation and rank. Norm map on finite adeles of
an extension and its basic properties. -/

open _root_.Algebra _root_.FractionalIdeal _root_.Function _root_.Module _root_.NumberField _root_.GRHLean.Subgroup _root_.Subgroup _root_.Valued _root_.GRHLean.WithZero _root_.WithZero
  _root_.IsDedekindDomain.FiniteAdeleRing _root_.IsDedekindDomain.HeightOneSpectrum _root_.NumberField.Units

variable {K} [Field K] [NumberField K] {R S : Set (FinPlace K)} (K' L) [Field K'] [NumberField K']
  [Field L] [NumberField L] [Algebra K' L] [Algebra K L] (w : FinPlace L)

attribute [local simp] WithZero.exp_neg

/-- An open subgroup H of the finite ideles of a number field K that contains the principal
ideles of all totally positive elements of K^× has finite index. -/
lemma finiteIndex_idele_subgroup_of_isOpen H (h : H.IsOpen) (h' : ∀ x : Kˣ, IsTotallyPositive x.1 →
  principalIdele x ∈ H) : FiniteIndex H := ⟨by
  rw [← relIndex_mul_index (le_sup_left (b := principalIdele.range)),
    ← relIndex_mul_index le_sup_left]
  simpa [← index_comap] using ⟨((Units.map (.pi fun φ ↦ signHom.toMonoidHom.comp
    _)).ker.finiteIndex_of_le (h' · ∘ (sign_eq_one_iff.1 congr($(·).1 ·)))).1,
    isCompact_idelesUnitOff_empty.relIndex_ne_zero (isOpen_mono le_sup_left h),
    (finiteIndex_of_le (exists_idele_classGroup_hom.choose_spec.trans_le (by order))).1⟩⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.HeckeL.HeckeContinuation
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_neg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_reindex _root_.GRHLean.G.mat_sum _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.Kf.map_apply _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.ideleAbs_det_map_toAdele _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piTensor_apply _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polyVector_apply _root_.GRHLean.polyVector_injective _root_.GRHLean.polyVector_one _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.star_normNegOne_mul_self _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Euler product, continuation to s = 1, non-vanishing and prime densities for Hecke
L-functions. Only real s is treated, and a non-trivial character of integral angular type is
continued to a neighbourhood of 1 from Tate's integral by a Riemann sum instead of Poisson
summation. Non-vanishing is proved only when its square is non-trivial, and densities are over
primes of degree one, with bounded error. Source: J. Tate, Fourier analysis in number fields and
Hecke's zeta-functions, 1950, in Cassels–Fröhlich ch. XV, §4.4–4.5; J. Milne, Class Field Theory, VI
4.8–4.9 (finite order); S. Lang, Algebraic Number Theory, Part Three (Analytic Theory)
(non-vanishing); the Riemann-sum continuation is Müntz's formula over ℚ, Titchmarsh, Theory of the
Riemann zeta-function, §2.11.

This file: Hecke's theorem: L-function of a nontrivial Hecke character is analytic at 1. -/

open _root_.NumberField _root_.Complex _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Function _root_.IsDedekindDomain


variable {K} [Field K] [NumberField K] {ψ : (𝔸f K)ˣ →* ℂˣ}

namespace IsHeckeOfType

variable [PlaceEmbedding K] {n S} (h : IsHeckeOfType ψ n) (hS : Set.Finite S)
include h
attribute [-simp] Function.extend_apply' map_smul pow_eq_one_iff map_sub Prod.algebraMap_apply
attribute [local fun_prop] Continuous.rpow_const

/-- A Hecke character ψ of type n on the finite ideles of K is unitary: |ψ(x)| = 1 for every x. -/
lemma norm_eq_one x : ‖(ψ x).1‖ = 1 := by
  let U := (normHom.toMonoidHom.comp (Units.coeHom ℂ)).ker.comap ψ
  simpa [U, pow_eq_one_iff_of_nonneg, (finiteIndex_idele_subgroup_of_isOpen U (ψ.ker.isOpen_mono
    (by aesop_cat) h.1) fun x _ ↦ by simpa using congr(‖$(h.2 x)‖)).1] using U.pow_index_mem x

lemma norm_heckeCoeff_le v : ‖heckeCoeff ψ S v‖ ≤ 1 :=
  h.norm_eq_one _ ▸ norm_indicator_le_norm_self ..

open _root_.Real _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.UniqueFactorizationMonoid _root_.FractionalIdeal _root_.Set _root_.NumberField.Set in
/-- Tate's finite integral: let f vanish off ideles integral outside S and units at S, see only
S-components of integral ideles, with fψ = 1_V on Ô^×, V ∋ 1 open. Then κ = μ(Ô^× ∩ V) ≠ 0
and ∫ fψ|·|^s dμ converges to κ L^S(s, ψ) for real s > 1. -/
lemma tate_integral S (f : _ → ℂ) V μ [Measure.IsHaarMeasure μ] (hV : IsOpen V) (h₂ : 1 ∈ V)
  (h₀ : ∀ x, f x ≠ 0 → (∀ w ∉ S, v (x.1 w) ≤ 1) ∧ ∀ w ∈ S, v (x.1 w) = 1) (h₁ :
  ∀ u ∈ idelesUnitOff ∅, f u * ψ u = if u ∈ V then 1 else 0) (h₃ : ∀ x y, ↑x ∈ Ô K → ↑y ∈ Ô K →
  (∀ w ∈ S, y.1 w = x.1 w) → f y = f x) : μ.real (SetLike.coe (idelesUnitOff ∅) ∩ V) ≠ 0 ∧
  ∀ s > 1, let Z x := f x * ψ x * (finIdeleAbs x ^ s : ℝ)
  Integrable Z μ ∧ ∫ x, Z x ∂μ =
    eulerProd (heckeCoeff ψ S) s * μ.real (SetLike.coe (idelesUnitOff ∅) ∩ V) := by
  let χ : _ →* ℂ := ⟨⟨fun I ↦ ite (I = 0) 0 ((normalizedFactors I).map (asIdeal.extend (heckeCoeff ψ
    S) 0)).prod, by simp [↓normalizedFactors_one]⟩, by simp +contextual [ite_eq_iff', or_imp]⟩
  have e v : χ v.1 = heckeCoeff ψ S v := by
    simp [χ, v.3, asIdeal_injective, normalizedFactors_irreducible, irreducible]
  obtain ⟨U, _, _, _, d, _, _, hl, -⟩ := (isOpen_idelesUnitOff ∅).inter hV, h.norm_heckeCoeff_le
    (S := S), isCompact_idelesUnitOff_empty.measure_ne_top (μ := μ), Countable.of_preimage_singleton
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) · |>.countable), @exists_idele_divisor_hom ..
  refine (⟨·, ?_⟩) ((measureReal_ne_zero_iff).2 (U.measure_ne_zero μ ⟨1, by simpa⟩))
  intro s hs Z
  choose t hχ ht using (induction_on_prime · (by aesop) (fun _ ↦ (⟨1, ·.eq_one ▸ by
    simp +contextual [Z, ← d.mem_ker, indicator, ite_and, ↓map_one, finIdeleAbs,
      ideleAbs_eq_prod_of_v_eq_one, *]⟩)) fun I p _ hp ⟨t, b, ih⟩ ↦ by
    obtain ⟨v, rfl⟩ := exists_apply_eq_apply asIdeal (ofPrime hp)
    exact ⟨_, by simp [mul_le_one₀, *], (mul_left_surjective _).forall.2 fun x ↦ by
    rw [map_mul, hl v, ← mul_assoc, div_mul_cancel, map_mul, map_mul, Nat.cast_mul,
      natCast_mul_natCast_cpow, mul_mul_mul_comm, mul_assoc, ← ih]
    by_cases (d x).1 = I <;> by_cases hv : v ∈ S <;> simp [Z, v.3, heckeCoeff, *]
    · by_contra! n; simpa [↓← v_uniformizer_inv_mul_le_one_iff, count_coe_nonneg, *] using
        ((h₀ _ n.1).2 v hv).not_lt
    rw [h₃ x, mul_rpow] <;> simp +contextual [*, mul_mem, mem_Ô, count_coe_nonneg,
      norm_locField_eq_q_zpow, (ne_of_mem_of_not_mem · hv), finIdeleAbs, cpow_neg, inv_rpow, field,
      ofReal_cpow]⟩ : ∀ I, ∃ t, ‖χ I‖ ≤ 1 ∧ ∀ x, ite ((d x).1 = I) (Z x) 0 =
    χ I * I.absNorm ^ (-s : ℂ) * indicator (@idelesUnitOff K _ _ ∅ ∩ V) 1 (t * x))
  have E := funext e ▸ hasSum_eulerProd χ hχ hs
  refine (⟨.of_integral_ne_zero (by simp [eulerProd_eq_exp, *]), ·⟩)
    ((congrArg _ (funext fun x ↦ .trans (dite
    (f x = 0) (by aesop) fun h ↦ ((finprod_congr fun u ↦ congr(_ ^ $(Int.toNat_of_nonneg (by grind))
    )).trans (finprod_heightOneSpectrum_factorization' K (d x).ne_zero)) ▸ by simp [↓zpow_natCast,
    ← coeIdeal_pow, ← coeIdeal_finprod, coeIdeal_inj]) (tsum_congr (ht · x)))).trans
    ((hasSum_integral_of_summable_integral_norm (fun I ↦ .const_mul (.of_integral_ne_zero ?_) _) ?_
    ).unique ?_)) <;> simp [*, U.measurableSet, Pi.one_def, E.mul_right, integral_mul_left_eq_self,
    norm_indicator_eq_indicator_norm]; simpa using E.summable.norm.mul_right _

include hS

open _root_.NumberField.InfinitePlace _root_.Valuation _root_.Units _root_.NumberField.Units _root_.Real _root_.Module _root_.Pi _root_.MeasureTheory.Pi _root_.DFunLike in
/-- Hecke's theorem at s = 1: for a Hecke character ψ ≠ 1 and a finite set S of primes, some
function of a real variable, analytic at 1, agrees with L^S(s, ψ) at all real s > 1 near 1.

Known result: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime
densities. -/
lemma exists_analyticAt_one_eulerProd (h0 : ψ ≠ 1) :
    ∃ F, AnalyticAt ℝ F 1 ∧ ∀ᶠ s in nhds 1, 1 < s → F s = eulerProd (heckeCoeff ψ S) s := by
  choose p hp using fun w ↦ show ∃ p : _ →A[ℝ] ℂ, ∀ x, p (mixedEmbedding K x) = Φ w x by
    let p : mixedEmbedding.mixedSpace K →ₐ[ℝ] ℂ :=
      AlgHom.comp (ite (w.embedding = Φ w) 1 conjAe) (dite _ (ofRealAm.comp
      <| evalAlgHom _ _ ⟨w, ·⟩ |>.comp (.fst ..)) fun _ ↦ (evalAlgHom _ _ ⟨w, by aesop⟩).comp
      (.snd ..))
    use ⟨p, p.toLinearMap.continuous_of_finiteDimensional⟩; cases mk_Φ w ▸ embedding_mk_eq _
      <;> aesop
  obtain ⟨⟨M, hM, H⟩, S, rfl⟩ := mem_nhds_zero_finAdele_iff.1
    ((isOpen_Ô.sdiff ((isCompact_idelesUnitOff_empty.diff h.1).image_auto
    val).isClosed).add_right (t := {-1}).mem_nhds (by simp)), hS.exists_finset_coe
  let X := (coeHom ℂ).comp (.coprod (∏ w, (.id _ / map (ofRealHom.1.comp normHom.toMonoidHom)).comp
    (map (p w).1.1.1) ^ n w) ψ); let d := (@isUnit_natCast_finAdele K _ _ _ hM).unit⁻¹
  choose T hT using @Set.Finite.exists_finset _ {w | ¬v (d.1 w) ≤ 1} d.1.2
  replace H y e := by simpa [d, ← mul_assoc, val_inj] using H (d * (val y - 1)) e
  choose hκ hI J using h.tate_integral T (adelicTent 1 d ⟨1, ·⟩) {y | d * (y.1 - 1) ∈ Ô K}
    .haar isOpen_Ô.preimage_of_continuous
    (by simp) (by simp_all [↓ite_eq_right_iff, le_antisymm_iff, mem_Ô]; grind
    [map_sub_eq_of_lt_right]) (by aesop) (by simp [mem_Ô]; grind [mul_le_one', map_sub_le])
  have ⟨c, c1, hc⟩ : ∃ c, ideleModule c = 1 ∧ X c ≠ 1 := (exists_ne h0).imp' (fun a ↦
    (map (algebraMap ..).1 (mk0 _ (rpow_pos_of_pos (ideleModule_pos (1, a⁻¹)) (finrank ℚ K)⁻¹).ne'),
    a)) (by simp [X, ideleModule, finIdeleAbs,
    ↓mixedEmbedding.finrank, rpow_inv_natCast_pow, finrank_pos.ne', rpow_nonneg, abs_of_nonneg])
  let A ρ (s : ℝ) a := X a * adelicTent ρ d (a.map val val) * ↑(ideleModule a ^ s)
  have Ac ρ s : Continuous (A ρ s ⟨·, 1⟩) := by
    simp [A, X]; fun_prop (disch := simp [IsUnit.ne_zero, ↓IsUnit.map, ne_of_gt])
  choose r hr Hr using (Metric.nhds_basis_closedBall.1 _).1 (isOpenMap_val.image_mem_nhds
    ((Ac 1 0).tendsto 1 ((isOpen_re_gt 0).mem_nhds (by simp [A, X]))))
  have hA {b s} := (Ac (r / 3 ^ b) s).integrable_of_hasCompactSupport (μ := .haar) (.intro
    (isOpenEmbedding_val.isCompact_preimage' (isCompact_closedBall ..) (Hr.trans (by simp)))
    (by simp [A]; grw [div_le_self] <;> bound))
  choose _ δ hδ C I hC using exists_abs_sub_thetaSum_le r d hr (by simpa using @Hr 0)
  have U b c s t := (fun e : _ = A _ s ↦ (integral_quotMeasure_tsum (principalIdeles K)
    ((((@hA b s).mul_prod (hI s t)).congr (.of_eq e)).comp_mul_left c)).imp_right (·.trans
    ((integral_mul_left_eq_self ..).trans (e ▸ J s t ▸ integral_prod_mul (A _ s ⟨·, 1⟩) _))))
    (by simp [A, X, ideleModule, mul_rpow, finIdeleAbs, apply_ite]; ac_rfl)
  have V b s hs := (fun v u ↦ (⟨v.sub' u, integral_sub v u, v.norm.add u.norm⟩ : _ ∧ _ ∧ _))
    ((U b 1 s hs).1.const_mul (X c)) (U b c s hs).1
  simp +contextual only [↓integral_const_mul, ↓U, c1, one_mul, ideleModule_principal_eq_one,
    ← mul_assoc (X c), ← sub_mul, ← mul_sub, map_mul, mul_left_comm c, tsum_mul_left,
    tsum_mul_right, ← ofReal_tsum, (by simpa [X, *, principalIdeles, mul_comm] using h.2 : ∀ γ :
    principalIdeles K, X γ = 1), A] at V
  choose P P0 e using eulerProd_erase (locIdele · (uniformizer _) |> h.norm_eq_one |>.le)
  obtain ⟨B, B0⟩ := (P T).fun_mul ((mellin_analytic_on_strip (by simp) (by fun_prop) (@hA _ 0).2
    (@hA _ 2)).2.2 1 (by simp)), mul_ne_zero (P0 T) (ne_zero_of_re_pos (integral_re (@hA 1 1) ▸
    integral_pos_of_integrable_nonneg_nonzero (x := 1) (continuous_re.comp (Ac ..)) hA.re ((by
    simp [A, val_inj, mul_pos_iff, mul_nonneg_iff]; grind : _ → _) <|
    @Hr ·) (by simpa [A, X, ideleModule])))
  refine ⟨_, ((((mellin_analytic_on_strip (s := 1 - δ / 2) ideleModule_pos (by fun_prop)
    (((V 0 (1 - δ / 2 + δ) (by bound)).2.2.const_mul C).2.mono' (.of_forall fun a ↦ ?_))
    (V _ 2 (by simp)).1).2.2 1 (by simpa)).fun_mul (P S)).fun_div B B0).div_const,
    (B.continuousAt.eventually_ne B0).mono fun x b s ↦ div_eq_of_eq_mul (mul_ne_zero (sub_ne_zero.2
    hc) (ofReal_ne_zero.2 hκ)) (by simp only [↓div_eq_iff b, *, heckeCoeff, comp]; ring)⟩
  simp [← ofReal_sub, abs_of_pos, rpow_pos_of_pos, rpow_add, -adelicTent]; grw [abs_sub_le,
    abs_sub_comm, hC, hC]; ring_nf; repeat simp [*, rpow_nonneg, le_of_lt]

/-- For a Hecke character ψ ≠ 1 and S finite, L^S(s, ψ) is continuous on real s ≥ 1, and the
ψ(ϖ_v), v ∉ S, have density −m on primes of degree one for some integer m ≥ 0, with L^S(1,
ψ) ≠ 0 if m = 0. -/
lemma exists_hasPrimeDensity (h0 : ψ ≠ 1) : ContinuousOn (eulerProd (heckeCoeff ψ S)) (.Ici 1) ∧
  ∃ m : ℕ, (m = 0 → ∀ s ≥ 1, eulerProd (heckeCoeff ψ S) s ≠ 0) ∧ HasPrimeDensity (heckeCoeff ψ S)
  (-m) := have ⟨F, hF, e⟩ := h.exists_analyticAt_one_eulerProd hS h0
  have A {s} := eulerProd_eq_exp (s := s) h.norm_heckeCoeff_le
  have T := hF.continuousAt.continuousWithinAt.congr' (eventually_nhdsWithin_iff.2 (by grind))
  ⟨continuousOn_extendFrom (by simp) fun _ ↦ (·.out.eq_or_lt.rec (· ▸ ⟨_, T⟩) (⟨_, A ·
  |>.2.2.cexp.continuousWithinAt⟩)), (hF.exists_eventuallyEq_pow_smul_nonzero_iff.2
  (frequently_gt_nhds 1 <| e.mp <| ·.mono (by aesop_cat))).imp fun m ⟨f, g, k, l⟩ ↦ ⟨by
  simp_all [le_iff_eq_or_lt, or_imp, eulerProd, extendFrom_eq _ T, l.self_of_nhds],
    hasPrimeDensity_of_tendsto h.norm_heckeCoeff_le k (g.continuousAt.continuousWithinAt.congr'
    (eventually_nhdsWithin_iff.2 ((e.and l).mono (by aesop (add simp [ne_of_gt, cpow_neg])))))⟩⟩

end IsHeckeOfType

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.LocalDuality.RealPlaceSymbols
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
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

attribute [-simp] map_smul

open _root_.GRHLean.Nat _root_.Nat _root_.HasEnoughRootsOfUnity _root_.NeZero _root_.GRHLean.LinearMap _root_.LinearMap _root_.CommGroup _root_.GRHLean.Ideal _root_.Ideal

end IsLocalGalois

open _root_.QuotientGroup _root_.Units _root_.GRHLean.QZChar _root_.Complex _root_.NeZero _root_.NumberField _root_.GRHLean.DiscreteUnits

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] {K' : Type} [Field K'] [t :
  IsTotallyComplex K'] (x : K') {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G :
  IsProGalois Γ K Ω]

/-- For x ∈ K^× totally positive and a character χ, the symbol (χ, x) ∈ H²(Γ, Ω^×) restricts to
zero on some open subgroup containing all complex conjugations. -/
lemma IsTotallyPositive.exists_resH2_cyclicClass_eq_zero {χ} {x : Kˣ} (p : IsTotallyPositive x.1) :
  ∃ U : OpenSubgroup Γ, (∀ c, IsComplexConj c → c ∈ U) ∧ (unitsModule Γ).resH2 U
  (cyclicClass _ χ (ofBase Γ Ω (.ofMul x))) = 0 := (exists_nsmul _ out).elim (⟨⟨_, G.6 ·.toMul.1⟩ ⊓
  ⟨_, isOpen_ker (χ + χ)⟩, fun c h@⟨j, hj⟩ ↦ ⟨j.injective (by simpa [*, conj_eq_iff_im, ←
  sq_nonneg_iff, ← zero_le_real, ← map_pow, ← val_pow_eq_pow_val, ← toMul_nsmul] using
  (p (isReal_comp_algebraMap hj).embedding).le), map_mul_eq_one (toHom χ) h.mul_self⟩,
  DiscreteModule.resH2_cyclicClass_eq_zero · (·.2.imp DiscreteUnits.ext (two_nsmul _).trans)⟩)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.Rigidity.CasimirBound
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Invariant forms, compact Casimir value, words and filtration of a (g,K)-module.
Commutation rules, Casimir invariance and filtration basics for gl_n-modules. Arithmetic of rho,
lowest K-type and gap of a Harish-Chandra parameter. Casimir value on K-highest vectors and
resulting Parthasarathy-type inequality on weights. -/

noncomputable section

section

variable {n} [Fintype n] {M H} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (ρ : GlModule n M) {ε} (l ν : @HCParam n ε) (x)

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype
variable {n : _} [Fintype n] {ε l : _} {h h'} (hg : @HasGap n _ ε l h) (r) [@DecidableRel n n r] (i)

attribute [grind norm] Pi.top_apply Prop.top_eq_true

attribute [local grind] twoRho HasGap Pi.neg_def

include hg

attribute [local grind .] _root_.GRHLean.two_mul_lowestKType
lemma HCParam.HasGap.mono : h' ≤ h → l.HasGap h' := by grind

end

open _root_.GRHLean.Finset _root_.Finset _root_.Complex _root_.InnerProductSpace _root_.GRHLean.GlModule

attribute [local simp] HCParam.casimirKValue HCParam.IsKHighest filter_and filter_eq smul_smul
  sum_smul

end

end GRHLean
end


