-- Prove2me | solution 1 for GRHLean.ribet_first_order
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T00:50:19.481746+00:00
-- url     : https://prove2.me/submissions/0d1078ee-9ebd-49a6-9aee-1790d58596b4

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.CubicDiscriminant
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
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
import Mathlib.Analysis.Complex.TaylorSeries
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
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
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
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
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
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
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
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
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
import Mathlib.RingTheory.AdicCompletion.Completeness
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
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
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
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Parity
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
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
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
import Definitions.hex_9c.hex_56.Def_GRHLeanT236
import Definitions.hex_59.hex_70.Def_GRHLeanT237
import Theorems.hex_f7.hex_7b.Thm_GRHLean_exists_ribet_element_cramer

section
-- module Solutions.GRHLean.Lib.General.Algebra.FittingDuality
attribute [-instance] _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Relative lengths, kernels and determinants over a DVR; functions cut by matrix relations.
Elementary bounds for relative lengths of Z_p-submodules: additivity, torsion layers, generators.
Fitting ideals: base change, one more relation, iterated along a triangular family. Duality over
O/p; dividing by a finite-length submodule costs its length in Fitting ideals. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

section

attribute [-simp] map_eq_zero

open _root_.GRHLean.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHLean.LinearMap _root_.LinearMap _root_.Classical _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.Ideal
variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [Ring A] {m M M' : Type*}
  [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] (S T : Submodule A M)
  (R : Set (Γ →₀ Matrix n n O)) (B : Type*) [AddCommGroup B] [Module O B] {B' : Type*}
  [AddCommGroup B'] [Module O B'] {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O')
  (Z : Submodule O (Γ → n → O)) {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

lemma relLength_eq_length_map_mkQ : relLength S T =
  length A (S.map T.mkQ) := by simp [← relLength_ker]

variable {R B S T Z}

variable [DVR O]

/-- Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M
with rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with
v(det M) ≤ length S. -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O _) (ha : a ≠ 0) (h : ∀ v, a • v ∈ L) :
  ∃ M, ∃ S : Submodule O (n → QuotSpan a), (∀ i, M i ∈ L) ∧ (∀ v, v ∈ L ↔ ∀ w ∈ S, ∑ j, v j • w j =
  0) ∧ addVal O (det M) ≤ length O S := by
  let g := codRestrict L (a • .id) h
  have b := ofFinrankEq _ _ (L.finrank_le.antisymm' (g.finrank_le_finrank_of_injective
    ((lsmul_injective ha).codRestrict h)))
  obtain ⟨M, N, rfl, k⟩ : ∃ M N : Matrix n n O, L = M.toLinearMapRight'.range ∧ M * N = a • 1 :=
    ⟨(L.subtype ∘ₗ b).toMatrixRight', (b.symm ∘ₗ g).toMatrixRight', by
    simp [ext_iff_vecMul, ↓vecMul_smul, ← toLinearMapRight'_apply, symm_apply_eq]; tauto⟩
  have c := right_ne_zero_of_mul (mt (det_mul M N).trans (by aesop))
  use M, .map (N • 1 : End O _) ⊤, (⟨_, M.single_one_vecMul ·⟩), fun v ↦ .trans (by simp [←
    (vecMul_injective_iff.2 (linearIndependent_rows_of_det_ne_zero c)).eq_iff (b := v), k, skolem,
    vecMul_smul, funext_iff, Quotient.eq_zero_iff_dvd, dvd_def, @eq_comm O]) (.trans
    (dotProduct_eq_zero_iff (v := (span {a}).mkQ.compLeft _ (v ᵥ* N))).symm (by
    simp [vecMul_eq_sum, sum_dotProduct]; rfl)), by grw [← ENat.add_le_add_iff_right
    (addVal_eq_top_iff.ne.2 c), ← addVal_mul, ← det_mul, k, ← length_ker_le_addVal_det, ←
    relLength_ker, ← length_mono inf_le_right, relLength_add_length_inf]; simp

end

open _root_.Module _root_.Submodule _root_.Cardinal _root_.Function _root_.GRHLean.Matrix _root_.Matrix _root_.IsDiscreteValuationRing

variable {R ι : Type} [CommRing R] [Fintype ι] {N : Submodule R (ι → R)}

/-- For an ideal I, the Fitting ideal of N + I·R^ι is contained in the Fitting ideal of N plus
I. -/
lemma fittingIdeal.sup_smul_top_le {I} : fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I :=
  span_le.2 fun _ ⟨B, h, e⟩ ↦ e ▸ by
  choose n h m k E using mem_sup.1 ∘' h
  exact I.mem_quotient_iff_mem_sup.1 (subset_span ⟨_, subset_span ⟨of n, h, rfl⟩, by simp [← E,
    det_apply, by simpa using fun i j ↦ I.smul_top_le_comap_smul_top (I.mkQ ∘ₗ .proj j) (k i)]⟩)

/-- If rv ∈ N, then r multiplies the Fitting ideal of N + Rv into that of N. -/
lemma fittingIdeal.mul_mem_of_smul_mem {r v} (h : r • v ∈ N) : ∀ d ∈ fittingIdeal (N ⊔ R ∙ v), r *
  d ∈ fittingIdeal N := span_le (p := comap (.mulLeft R r) (fittingIdeal N)).2 fun _ ⟨B, hB, e⟩ ↦ by
  choose c k H using mem_span_set.1 ∘' (N.sup_span ▸ hB)
  erw [← e, ← funext H, det, MultilinearMap.map_sum_finset]
  exact sum_mem fun s m ↦ (det_mul_column ..).symm.subst (smul_mem _ _ (by_contra fun u ↦
    u ((fittingIdeal N).smul_mem r (subset_span ⟨s, fun i ↦ by_contra fun k ↦
    u (subset_span ⟨update s i (r • s i), by simp_all [Set.subset_def, det]; grind [zero_mem,
    detRowAlternating.map_eq_zero_of_eq s]⟩), rfl⟩))))

/-- If, for each j in I, r_j v_j lies in N plus the span of the v_i with i ∈ I, i < j, then
∏_{j∈I} r_j multiplies the Fitting ideal of N + Σ_{j∈I} Rv_j into that of N. -/
lemma fittingIdeal.triangle {J} [LinearOrder J] {I : Finset J} {v} r :
  (∀ j ∈ I, ∀ K ≥ N, ↑I ∩ .Iio j ⊆ v ⁻¹' K
  → r j • v j ∈ K) → ∃ K ≥ N, ↑I ⊆ v ⁻¹' K ∧ ∀ d ∈ fittingIdeal K, d * I.prod r ∈ fittingIdeal N :=
  I.induction_on_max (by aesop) fun e s _ ih h ↦ (ih (by grind)).imp' (· ⊔ R ∙ v e) (by
    simp_all [Set.subset_def, mem_sup_right]
    grind [IsConcreteLE.le_iff, → mul_mem_of_smul_mem, le_sup_left])

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → _) (N : Submodule R (ι → R)) (p : O)

variable {Φ N p} [Fintype n] (hp : p ≠ 0) (hN : ∀ v, Φ (p • v) ∈ N)
include hp hN

/-- Let p ≠ 0 with pΦ(O^n) ⊆ N. If every O-linear map O^n → O/p vanishing on Φ⁻¹(N) vanishes at
v, then Φ(v) ∈ N. -/
lemma mem_of_forall_form_eq_zero {v} (H : ∀ Ψ : _ →ₗ[O] Unit → QuotSpan p, (∀ ⦃v⦄, Φ v ∈ N →
  Ψ v = 0) → Ψ v = 0) : Φ v ∈ N := have ⟨_, _, _, k, _⟩ :=
    exists_matrix_addVal_det_le_length ((N.restrictScalars O).comap Φ) hp hN
  (k v).2 fun w _ ↦ by
    simpa using congr($(H (.pi fun _ ↦ (Pi.basisFun O _).constr O w) (by simp_all [funext_iff])) ())

/-- Let p ≠ 0, pΦ(O^n) ⊆ N, V a module of functions G → O/p. Some K ⊇ N contains Φ(v) whenever
all linear Ψ with Ψ∘z ∈ V kill v, and some c ∈ O multiplies Fitt K into Fitt N, v(c) ≤
length of `formsMod` modulo V. -/
lemma fittingIdeal.exists_cost_le_relLength [IsNoetherianRing R] [Fintype ι] V : ∃ c, ∃ K ≥ N,
  addVal O c ≤ relLength (formsMod Φ z N p) V ∧ (∀ ⦃v⦄, (∀ Ψ : _ →ₗ[O] _, Ψ ∘ z ∈ V → Ψ v = 0) →
  Φ v ∈ K) ∧ ∀ d ∈ fittingIdeal K, c • d ∈ fittingIdeal N := by
  induction' N using IsNoetherian.induction with N i
  by_contra u
  obtain ⟨v, m, H⟩ := by simpa using (u ⟨1, N, ·⟩)
  exact (WfDvdMonoid.induction_on_irreducible p (by simp) (by simpa [IsUnit, ← Units.smul_def,
    smul_mem_iff']) fun a ϖ h hϖ h₀ _ h₁ ↦ (i _ (lt_sup_iff_notMem.2 (h₀ h)) (mem_sup_left <|
    hN ·)).elim fun c ⟨K, L, w, D⟩ ↦ u ⟨c * ϖ, K, by order, by
    grw [addVal_mul, addVal_uniformizer hϖ, w]
    simp_rw [relLength_eq_length_map_mkQ, length_submodule, formsMod, ← map_comp]
    exact Order.height_add_one_le ⟨map_mono fun _ h _ ↦ (h <| mem_sup_left ·), fun l ↦ h₀ h
      (mem_of_forall_form_eq_zero hp hN fun Ψ h ↦ (l ⟨Ψ, h, rfl⟩).elim fun s ⟨h, e⟩ ↦ by
      simpa [by simpa using m (s - Ψ) (SModEq.sub_mem.1 e)] using h (mem_sup_right (subset_span
        rfl)))⟩, D.1, by simpa [mul_smul] using (mul_mem_of_smul_mem (r :=
    ϖ • (1 : R)) (by simp_all [mul_smul]) _ <| D.2 · ·)⟩ : p ≠ 0 → Φ (p • v) ∉ N) hp (hN v)
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Algebra.BlockFittingBound
attribute [-instance] _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Fitting ideal bounded by a length over a DVR, through a matrix algebra quotient. -/

open _root_.IsDiscreteValuationRing _root_.GRHLean.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.Fintype _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.LinearMap _root_.LinearMap

/-- Let ψ: A → M_d(O) be onto, N ⊆ A^ι an A-submodule, p ≠ 0, b < v(p). If the w in ((O/p)^d)^ι
killed by N through ψ lie in a submodule of length ≤ b, some square matrix B with rows in N
has v(det ψ(B)) ≤ b. -/
lemma exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι] [Ring A]
  [Algebra O A] [Fintype d] (ψ : A →ₐ[O] Matrix d d O) (hψ : (⇑ψ).Surjective)
  (N : Submodule A _) {p} (hp : p ≠ 0) {b} (hb : b < addVal O p) {Z : Submodule O (ι → d →
  QuotSpan p)} (hZ : length O Z ≤ b) (h : ∀ w, (∀ t ∈ N, ∑ j, ψ (t j) • w j = 0) → w ∈ Z) : ∃ B :
  Matrix .., (∀ i, B i ∈ N) ∧ addVal O ((comp ..) (B.map ψ)).det ≤ b := by
  choose E hE using hψ
  choose M S m s k using
    exists_matrix_addVal_det_le_length (range (p • .id) ⊔ (N.restrictScalars O).map (.pi
    fun (j, l) ↦ ∑ c, entryLinearMap O O c l ∘ₗ ψ.toLinearMap ∘ₗ proj j)) hp (mem_sup_left ⟨·, rfl⟩)
  choose u t _ ht' using by simpa [mem_sup] using m
  grw [length_le_of_le_map (LinearEquiv.curry ..).symm.1 Z fun w m ↦ ⟨_, h _ fun t h ↦ by
    ext i; simpa [*, sum_prod_type] using (s _).1 (mem_sup_right ⟨_, N.smul_mem
    (E (diagonal (ψ 1 i))) h, rfl⟩) w m, rfl⟩, hZ] at k
  use of (∑ c, E (updateRow 0 c 1) • t · c), fun k ↦ sum_mem (by bound)
  rwa [(addVal O).map_eq_of_lt_sub]
  simp [↓k.trans_lt, hb.trans_le, addVal_le_iff_dvd, ← Quotient.eq_zero_iff_dvd, det_apply, ← ht',
    *, mul_apply, Matrix.sum_apply, updateRow_apply]

end GRHLean
end

section
-- module Solutions.GRHLean.New.Selmer.RibetFirstOrder
attribute [-instance] _root_.GRHLean.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFinitePadicIntWittFq _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHLean.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProbabilityMeasure_haarU _root_.GRHLean.isProper_pi _root_.GRHLean.measureSpaceU _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Filling.frameGram_inv _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.Kf.map_apply _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.block_val _root_.GRHLean.U.norm_det _root_.GRHLean.U.principalMinor_sign_ne_zero _root_.GRHLean.abelianLift_artinMap_adeleNorm _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.detOn_apply _root_.GRHLean.dsCoeff_neg _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isAccretive_blockDiagPart_inv_mul _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realWeil_vacVector_zero _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.sphereDensity _root_.GRHLean.stdLattice.star_mulVec_dot_mulVec _root_.GRHLean.toBesselH_mem _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Fitting ideal of one character contains ∏X_j times a polynomial with bounded
constant term. Abstract first-order Ribet lemma with congruent blocks, ties and Fitting ideal
bound. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.Submodule _root_.GRHLean.Finset _root_.Finset _root_.IsDiscreteValuationRing _root_.GRHLean.fittingIdeal _root_.MvPolynomial
variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] [Fintype n] {s :
  Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

/-- Let N ⊆ O[X_J]^s contain pΦ(O^n), p ≠ 0, all Φ(z g) − e_g, all Φ(z τ_k) − X_jΦ(z φ_k) (k a
copy of j), and X_iO[X_J]^s for i ∉ I below a member of I. Under `HasTriangleCost` for
`formsMod`, some G∏_{j∈I}X_j lies in `fittingIdeal` N with v(G(0)) ≤ b + (|I| +
|s|)v(C). -/
lemma exists_mem_fittingIdeal_block [Finite J] {z : G → _} {N p τ φ C I b} (hp : p ≠ 0) (h :
  HasTriangleCost (formsMod Φ z N p) τ φ I C b) (hN : ∀ v, Φ (p • v) ∈ N) (hs : ∀ g : s,
  Φ (z g) - (1 : Matrix ..) g ∈ N) (hτ : ∀ k, Φ (z (τ k)) - X (R := O) k.1 • Φ (z (φ k)) ∈ N) (hI :
  ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v, X (R := O) i • v ∈ N) : ∃ G, addVal O (constantCoeff G) ≤
  b + (#I + #s) * addVal O C ∧ G * ∏ j ∈ I, X j ∈ fittingIdeal N :=
  h.elim fun L ⟨h₂, h₃⟩ ↦ have ⟨e, K, l, v₁, hL, D₁⟩ := exists_cost_le_relLength z hp hN (.pi L ⊥)
  have Z {K'} (k : K ≤ K') : formsMod Φ z K' p ≤ formsMod .. ⊓ .pi L ⊥
    | _, ⟨Ψ, h, rfl⟩ => ⟨⟨Ψ, by tauto⟩, fun _ _ ↦ h (k (by tauto))⟩
  have W i := by simpa [sub_sub_sub_comm, smul_sub] using l (sub_mem (hτ _) (hτ _))
  have ⟨T, t, hv, D₂⟩ := triangle (C • X ·) fun j hj T t m ↦
    (sub_mem_iff_right _ (mem_of_forall_form_eq_zero hp (by tauto)
    fun c hc ↦ (map_smul ..).trans ((C • c).sub_mem_ker_iff.2 (h₂ j hj _ (Z t ⟨c, hc, rfl⟩) fun i h
    ↦ ⟨c.sub_mem_ker_iff.1 (hc ((sub_mem_iff_left _ ((hI j hj i h).elim (smul_mem _ _ <| m ⟨·, h⟩)
    (by tauto))).1 (t (W i)))), (c.sub_mem_ker_iff.1 <| hc <| m ⟨·, h⟩)⟩)))).1
    (by simpa [smul_sub] using T.smul_of_tower_mem C (t (W j)))
  have l' := le_sup_of_le_left (b := RingHom.ker constantCoeff • ⊤) t
  have ⟨f, M, k, v₄, hC, D⟩ := exists_cost_le_relLength z hp (l' <| l <| hN ·) (torsionBy O _ C)
  have ⟨d₄, D₄, _, m, k⟩ := mem_sup.1 (sup_smul_top_le (D _ (subset_span ⟨C • 1, fun g ↦ by
    simpa [smul_sub] using! sub_mem (@hC (C • z g) (by simp +contextual [funext_iff]))
      (M.smul_of_tower_mem C (k (l' (l (hs g))))), rfl⟩)))
  ⟨(e * C ^ #I) • d₄, by
    simp [eq_sub_of_add_eq k, ← m.symm, add_mul]
    grw [v₄, v₁, add_add_add_comm, h₃ _ (Z l') fun | _, ⟨c, hc, rfl⟩ => ⟨fun k ↦ hc
      ((sub_mem_iff_left _ (mem_sup_right (smul_mem_smul (by simp) mem_top))).1 (l' (l (hτ k)))),
      fun j k ↦ by simpa using hc (mem_sup_left (hv k))⟩], by
    simpa [prod_smul, mul_smul] using D₁ _ (D₂ _ D₄)⟩

open _root_.Module _root_.CompleteLattice _root_.GRHLean.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Polynomial _root_.Sum _root_.Matrix.Module

attribute [-simp] Subtype.forall map_eq_zero map_smul

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [Group G]
  (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

attribute [local instance] algebraMvPolynomial

attribute [local simp low] obeyingCocycles AlgHom.map_smul_of_tower mul_sum
  Finsupp.apply_linearCombination Finsupp.sum Matrix.sum_apply MvPolynomial.smul_eq_C_mul
  aeval_eq_sum_range eval_eq_sum_range Set.subset_def mem_obeying_cocycleRels sub_eq_iff_eq_add'

/-- Ribet's lemma to first order: on 𝓧, u_x is a block plus characters ξ_e, ξ_0 = 1; β_x is the
determinant of the combination `ribetNormaliser` of the u_x(g) − 1. Some f in S has fβ ∈ 𝒥; on 𝓧,
β = 0 and f has no term properly dividing ∏X_j; that coefficient at π has valuation ≤ b₀ + Σ
b_e + explicit losses.

Ribet's method with congruent blocks and tied auxiliary primes. -/
lemma ribet_first_order_oai [DVR O] [Fintype Y] [Fintype J] [LinearOrder J] {r : Type} [Fintype r] {t}
  [NeZero t] ϵ {𝓧 : Set Y} π (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} (ξ₀ : ξ 0 = 1)
  (hu : ∀ (x : 𝓧) g, u x g = reindex ϵ ϵ (fromBlocks (ρ x g) 0 0 (diagonal (ξ · g)))) (hρ : span O
  (.range (ρ π)) = ⊤) {γ : 𝓧 → G} {y : 𝓧 → O} (h₀ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit
  (y x - 1)) (hγ : ∀ x e, ξ e (γ x) = 1) {p τ φ ε C p₀ n b₀} (hp : p ≠ 0) (h𝒥 : IsTraceIdeal 𝒥 (u ·)
  p τ φ Prod.fst ε) (hε : ∀ e k, p ∣ (ε k.1).eval (ξ e (φ k)) - 1) a (hC : ∀ e, ∏ k ∈ {e}ᶜ, (ξ e a -
  ξ k a) ∣ C) (ty : J →o _) (hp₀ : p₀ ≠ 0) {β : _ → _} (hβ : ∀ x, β x = algebraMap O L
  (Finsupp.linearCombination O (u x · - 1) (ribetNormaliser (γ π) a (y π) (p₀ * C) n)).det) (hlt :
  b₀ < addVal O p₀) (hb₀ : length O ↥(obeyingCocycles u (ρ π) p₀ ⊓ .pi (.range τ) ⊥ ⊓
  (LinearMap.proj (γ π)).ker) ≤ b₀) [Fintype W] {δ : W → G} {o : W → _} (hδ : ∀ v e,
  ξ e (δ v) = 1) (hH : ∀ v x, Polynomial.aeval (u x (δ v)) (o v * (.X - 1)) = 0) {s} {b : _ →
  _} (hb : ∀ e Z, (∀ c ∈ Z, c ∈ obeyingCocycles u ((scalar Unit).1.comp (ξ e)) p ∧
  (∀ v, c (δ v) = 0) ∧ ∀ m, (∀ g, c g = (ξ e g - 1) • m) → ∀ g, (ξ e a - 1) • c g = 0) →
  HasTriangleCost Z τ φ {j | ty j = e} C (b e) ∧ ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0) : ∃ c,
  IsRibetElement 𝒥 β π (algebraMap O L c) ∧ addVal O c ≤ b₀ + (∑ e, b e + t * (∑ v, addVal O
  (Polynomial.eval 1 (o v)) + 2 * #s * addVal O C) + (Fintype.card J + 1) * addVal O C) := by
  let Λ := MvPolynomial J O
  let U := of Λ G
  let κ := Algebra.ofId O Λ
  let μ := κ.mapMatrix (m := σ)
  let χ x := (lift Λ ..) (μ.1.1.comp (u x))
  let ψ x := (lift Λ ..) (κ.mapMatrix.1.1.comp (ρ x))
  let η e := (lift Λ ..) (κ.1.1.comp (ξ e))
  have hη e g : η e (U g) = .C _ := lift_of ..
  obtain ⟨k, hk', hk⟩ := univ.induction_on (motive := (∃ k, (∀ e, η e k = 1) ∧ ∀ x ∈ ·, ψ x k = 0))
    ⟨1, by simp⟩ fun x _ _ ⟨k, h', h⟩ ↦ (hy x).exists_left_inv.elim fun z e ↦ ⟨k * z • (κ (y x)
    • 1 - U (γ x)), by simpa [h', hη, hγ, κ, Λ] using congr(κ $e), by
    simp +contextual [h]; simp +zetaDelta [h₀, smul_one_eq_diagonal]⟩
  choose q hq using fun e ↦ show ∃ q, ∀ k, η k q = ite (k = e) (.C C) 0 from (hC e).elim fun w h ↦
    ⟨w • Polynomial.aeval (U a) (Lagrange.nodal {e}ᶜ (κ <| ξ · a)), fun k ↦ by split <;> simp [κ, Λ,
    mul_comm, Lagrange.nodal, -aeval_eq_sum_range, ← aeval_algHom_apply, prod_eq_zero (i := k), *]⟩
  obtain ⟨⟨s₀, h₁⟩, _⟩ := ((fg_iff_compact _).1 .of_finite).exists_finset_of_le_iSup _
    (fun g ↦ O ∙ (u · g - 1)) le_rfl, ϵ.symm.nonempty
  let x : W ⊕ s₀ ⊕ s → G := δ ⊕ᵥ ((↑) ⊕ᵥ (↑))
  let T := Fintype.linearCombination O fun i ↦ (u · (x i) - 1)
  choose z hz using by simpa using h₁.trans (c := T.range) (by
    simp [T]; exact (subset_span ⟨inr <| inl ⟨·, ·⟩, rfl⟩))
  let V := Fintype.linearCombination Λ[G] (U ∘ x - 1)
  let v {ι} := (LinearMap.toSpanSingleton O _ (U 1)).compLeft ι
  have hU y g : χ y (U g) = _ := lift_of ..
  have hv y m : χ y (V (v m)) = μ (T m y) := by simp [V, v, T, hU, Fintype.linearCombination]
  let ω := Finsupp.linearCombination O z (ribetNormaliser (γ π) a (y π) (p₀ * C) n)
  let N := Submodule.comap V (span _ {r | ∀ g, (fun x ↦ algebraMap _ _ (χ x r * χ x (U g)).trace) ∈
    𝒥} ⊔ .map (.mulRight _ (V (v ω))) (RingHom.ker (η 0)))
  have le r (h : ∀ x, χ x (V r) = 0) : r ∈ N := mem_sup_left (subset_span (by
    simp [h, ← Pi.zero_def]))
  have hg g h := le (v (z (g * h) - z g) - U g • v (z h)) (by simp [*, mul_sub])
  have hx i := le (v (z (x i)) - Pi.single i 1) (by simp [V, *])
  have hK θ (h : Finsupp.linearCombination O (fun g ↦ (u · g - 1)) θ = 0) :=
    le (v (Finsupp.linearCombination O z θ)) (by simp [↓hv, Function.comp_def, *])
  have tr A : .C (algebraMap O L A.trace) = algebraMap _ (MvPolynomial J L) (μ A).trace := by
    simp +zetaDelta [trace]
  have hτ k : v (z (τ k)) - (.X k.1 : Λ) • Polynomial.aeval (U (φ k)) (ε k.1) • v (z (φ k)) ∈ N :=
    mem_sup_left
    (subset_span fun g ↦ by simpa [*, Λ, mul_comm (Polynomial.X - _), sub_mul] using (h𝒥.2.2 g).2 k)
  have hω g : (U g - 1) • v ω ∈ N := mem_sup_right ⟨U g - 1, by simp [*]⟩
  have hW w : p • w ∈ N := mem_sup_left ((by simp : V w • p • U 1 = V (p • w)) ▸ smul_mem _ _
    (subset_span fun g ↦ by simpa [*, Λ] using (h𝒥.2.2 g).1))
  let ψ₀ := (MvPolynomial.aeval (S₁ := O) 0).mapMatrix.comp ((ψ π).restrictScalars O)
  have ψU g : ψ₀ (U g) = ρ π g := Matrix.ext (by simp +zetaDelta)
  obtain ⟨B₀, hB₀, e₀⟩ := exists_rows_addVal_det_le ψ₀ (ψ₀.toLinearMap.range_eq_top.1
    (eq_top_mono (by simp [span_le, ← ψU]) hρ)) N hp₀ hlt ((length_le_of_le_map
    (.funLeft _ _ x) _ le_rfl).trans hb₀) fun w H ↦ let l := Fintype.linearCombination O w
    ⟨l ∘ z, .imp (.imp_right (hy π).smul_eq_zero.1) _root_.funext (by
    simpa [show ∀ m, ∑ j, ψ₀ (v m j) • w j = l m by simp [v, l, Fintype.linearCombination],
      mul_smul, ← smul_sum, sub_smul, ψU, ω, ribetNormaliser, smul_sub, h₀,
      add_smul, ↓Set.forall_mem_range, show ∀ j a, ψ₀ ((.X j : Λ) • a) = 0 by simp [ψ₀,
      Matrix.map_smul'], show ∀ b : r → QuotSpan p₀, p₀ • b = 0 by simp [↓funext_iff,
      smul_quot_eq_zero_of_dvd], ← Finsupp.apply_linearCombination] using
      (⟨⟨⟨⟨(H _ <| hg · ·), (H _ <| hK · ·)⟩, (H _ <| hτ ·)⟩, H _ (sub_mem (hω (γ π)) (N.smul_mem
      (U (γ π) - 1) (hg (γ π) a)))⟩, (H _ <| hx ·)⟩ : (((_ ∧ _) ∧ _) ∧ _) ∧ _))⟩
  have R x a : χ x.1 a = reindex ϵ ϵ (fromBlocks (ψ x a) 0 0 (diagonal (η · a))) :=
    (Equiv.symm_apply_eq _).1 (by ext1 ⟨⟩ ⟨⟩ <;> simp +zetaDelta [hu, lift_apply,
    diagonal, apply_ite κ])
  have D (x : 𝓧) (M : type_of% B₀) :=
    (((Matrix.comp ..) (M.map (χ x))).det_submatrix_equiv_self
    (.trans (.symm (.prodSumDistrib ..)) (.prodCongr 1 ϵ))).symm.trans (by
    convert ((Matrix.comp ..) (M.map (ψ x))).det_fromBlocks_zero₂₁ 0 (blockDiagonal (M.map <| η ·))
    ext1 ⟨⟩ ⟨⟩ <;> simp [R, blockDiagonal, diagonal])
  let E e := .funLeft _ _ inr ∘ₗ (η e).toLinearMap.compLeft (W ⊕ s₀ ⊕ s)
  have B {e r} {A : _ →ₗ[_] r → _} {K} (l : (N.restrictScalars _).map (A ∘ₗ E e) ≤ K) :=
    hb e (formsMod ((A ∘ₗ E e).restrictScalars O ∘ₗ v) z K p) (fun _ ⟨Ψ, H, Q⟩ ↦ Q ▸
    have h m {w} k (q : ∀ x, η e _ = η e _) := @H m (l ⟨w, k, congr(A $(_root_.funext q))⟩)
    ⟨by simpa using! And.intro (fun g g' ↦ h (z (g * g') - z g - ξ e g • z g') (hg g g') (by
      simp [hη, Λ])) (H <| l ⟨_, hK · ·, rfl⟩), fun v ↦ h _ (hx (inl v)) (by simp [x]),
      fun m L g ↦ L g ▸ by_contra fun b ↦ by
    obtain ⟨w, W⟩ := (dvd_prod_of_mem (a := 0) _ (by simp; rintro rfl; simp [ξ₀] at b)).trans (hC e)
    have K : Ψ ω = _ := congr($(show Ψ ∘ₗ Finsupp.linearCombination O z =
      (Finsupp.linearCombination O (ξ e · - 1)).smulRight m by ext : 2; simpa using L _) _)
    simp [ribetNormaliser, *] at K; set r := Finsupp.linearCombination O (M := O) _ _
    refine IsLocalRing.nonunits_add (b <| ·.smul_eq_zero.1 ?_) (by
      simp [← addVal_eq_zero_iff, hlt.ne_zero]) ((sub_add_cancel _ (p₀ * (w * r))).substr (hy π))
    linear_combination (norm := module) (ξ e g - 1) • K - (Ψ.map_smul ..).symm.trans (h ((ξ e g - 1)
      • ω) (hω g) (by simp [hη, Λ]))⟩)
  choose m hm k₁ using fun e i ↦ (((N.restrictScalars _).map (.funLeft _ _ inl ∘ₗ E
    e)).sub_mem_iff_right (mem_of_forall_form_eq_zero hp (by exact ⟨_, hW <|
    v ·, by simp⟩) fun Ψ h ↦ congr($((B le_rfl).2 _ ⟨Ψ, h, rfl⟩ (h ⟨_, hx <| inr <|
    inr ⟨·, ·⟩, by ext; simp [E, x]⟩)) _))).1 ⟨_, hx (inr (inl i)), map_sub ..⟩
  simp [E, funext_iff] at k₁
  choose ν hn hn' using fun i ↦ univ.induction_on (motive := (∃ w ∈ N, ∀ e ∈ ·, ∀ j, η e (w (inr
    (inl j))) = ite (j = i) 1 0)) ⟨0, by simp⟩ fun e _ _ ⟨w, h, H⟩ ↦ ⟨_, add_mem h (N.sum_smul_mem
    (t := univ) (Pi.single i 1 - w ∘ inr ∘ inl) fun j _ ↦ hm e j), by simp +contextual [H, k₁]⟩
  let A e := vecMulLinear (fromRows (m₂ := s) (-(of (E e <| ν ·)).toCols₂) 1)
  let 𝔮 := restrictSupportIdeal O _ (isLowerSet_Iic (∑ j : J, .single j 1)).compl
  choose Γ hl hΓ using fun e ↦ exists_mem_fittingIdeal_block hp (@B e _ (A e)
    (_ ⊔ 𝔮.colon {∏ j with ty j < e, .X j} • ⊤) le_sup_left).1
    (mem_sup_left ⟨_, hW <| v ·, by simp⟩) (mem_sup_left ⟨_,
    hx <| inr <| inr ·, by ext1; simp [E, A, x, vecMul_eq_sum]⟩) (fun k ↦ (hε e k).elim fun d h ↦
    mem_sup_left ⟨_, add_mem (hτ k) (hW ((.X _ : Λ) • v (d • z (φ k)))), by
    erw [← (A e).map_smul, ← (A e).map_sub]; congrm A e fun _ ↦ ?_
    simp [E, hη, Λ, by simpa [κ, Λ] using congr(κ $h)]; ring⟩) fun j h i hi ↦
    ((mem_filter.1 h).2 ▸ ty.mono hi.le).eq_or_lt.imp (by simp) fun k _ ↦ mem_sup_right
    (smul_mem_smul (by simpa [MvPolynomial.X, ← monomial_sum_one, 𝔮, Finsupp.le_def,
      ← 𝔮.restrictScalars_mem O] using ⟨i, by simp [k, Finsupp.single_apply]⟩) trivial)
  choose d hd ζ hI h₃ using (mem_sup.1 <| fittingIdeal.sup_smul_top_le <| hΓ ·)
  let a := (∏ v, (o v).eval 1) * C ^ #s
  choose _ w z hw using (mem_span_set'.1 <| hd ·)
  choose B h e' using (z · · |>.2)
  choose w' h k' using h
  let M (i : ∀ _, _) := of ((fun v ↦
    Pi.single (inl v) (Polynomial.aeval (U (δ v)) (o v))) ⊕ᵥ (ν ⊕ᵥ (∑ e, q e • w' e (i e) ·)))
  have e j i : (of (η i <| M j · ·)).det = .C a * (B i (j i)).det := by
    rw [← fromBlocks_toBlocks (of _), (_ : toBlocks₁₂ _ = 0), det_fromBlocks_zero₁₂',
      ← IsDiag.diagonal_diag (A := toBlocks₁₁ _), ← fromBlocks_toBlocks (toBlocks₂₂ _), (_ :
      (toBlocks₂₂ _).toBlocks₁₁ = 1), det_fromBlocks_one₁₁', (_ : _ - _ = κ C • B i (j i))] <;> simp
      +contextual [IsDiag, Pairwise, a, κ, Λ, M, ← ext_iff, toBlocks₁₁, toBlocks₁₂,
      toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, hn', hη, hδ, hq, ← k', A, E, vecMul_eq_sum, eq_comm,
      mul_assoc, mul_add, sub_eq_neg_add]
  have hd' D := by simpa [𝔮, ← 𝔮.restrictScalars_mem O, mem_restrictSupport_iff, not_imp_not,
    mul_sub, h₃, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one,
    coeff_mul_monomial'] using 𝔮.mul_mem_left D ((sub_eq_of_eq_add' (prod_add_ordered univ d
    ζ)).symm.subst (sum_mem fun e _ ↦ 𝔮.mem_of_dvd (by simp [h₃, mul_dvd_mul_left,
    prod_fiberwise_eq_prod_filter, Dvd.dvd.mul_right]) (hI e ⟨_, rfl, rfl⟩)))
  have ⟨hS, P⟩ := exists_ribet_element_cramer χ (MvPolynomial.aeval (⟨_, h𝒥.1 ·⟩)).1 (by ext <;>
    simp [Λ]) (by simp +zetaDelta [Algebra.ofId, ↓charpoly_map, h𝒥.2.1]) 𝒥 (v ω) V (.C <| β ·)
    (by simp [hβ, hv, ω, μ, hz, Finsupp.linearCombination, det_apply', κ, Λ])
  choose f hf hf' using fun i ↦ P (k * (∏ e, w e (i e)) • q 0) (B₀ + k • (M i - B₀)) fun j ↦
    add_mem (hB₀ j) (N.smul_mem _ (sub_mem (j.rec (fun v ↦ le (Pi.single _ _) fun y ↦ by
    simpa [V, x, hU] using congr(μ $(hH v y))) (Sum.rec hn
      (N.sum_smul_mem _ fun e _ ↦ h e _ ·))) (hB₀ j)))
  have H (y : 𝓧) n hn : ((∑ i, f i).1 y).coeff n = _ := .trans (by
    simp [(hf · y fun m (k : _ = _) ↦ by simp +contextual [*]), ↓D, (det_classical _).symm.trans
      (det_blockDiagonal _), R, trace, e, ← hw, ← e', hq, Fintype.prod_sum, hk, hk', ← ϵ.sum_comp,
      Matrix.map, κ, Λ, ← MvPolynomial.coeff_map]
    ac_rfl) (congrArg (algebraMap O L) (hd' (((Matrix.comp ..)
    (B₀.map (ψ y))).det * κ (C * a ^ t)) n
      hn).symm)
  exact ⟨_, ⟨hS, _, by simp [sum_mul, sum_mem, hf'], fun y ↦ ⟨by simp +contextual [*,
    det_eq_zero_of_column_eq_zero (ϵ (inr 0)), ϵ.surjective.forall, Finsupp.linearCombination,
    diagonal], fun d h ↦ by simp [↓H y d h.le, h.not_ge]⟩, H π _ le_rfl⟩, by
    simp [← constantCoeff_eq]
    grw [addVal_prod, hl, ← e₀]
    simp +zetaDelta [det_apply', addVal_prod, ← sum_mul, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise]
    ring_nf; rfl⟩

end GRHLean
end

theorem solution : type_of% @GRHLean.ribet_first_order_oai := @GRHLean.ribet_first_order_oai
