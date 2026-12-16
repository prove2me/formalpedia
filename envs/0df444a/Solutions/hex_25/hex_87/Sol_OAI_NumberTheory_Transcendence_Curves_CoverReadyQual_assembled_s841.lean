-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:34:50.345172+00:00
-- url     : https://prove2.me/submissions/0e864526-b2a8-456f-8be6-f36918049adc

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_b6.hex_5f.Def_OAIQ841OZ005
import Definitions.hex_a2.hex_a3.Def_OAIQ841OZ006
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008
import Theorems.hex_b4.hex_aa.Thm_OAI_NumberTheory_Transcendence_Curves_Continuation_ContinuationClaim_assembled_s841
import Theorems.hex_be.hex_b3.Thm_OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled_s841
import Theorems.hex_fe.hex_af.Thm_OAI_NumberTheory_Transcendence_Curves_Cover_HasTransferQual_assembled_s841
import Theorems.hex_56.hex_13.Thm_OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled_s841
import Theorems.hex_c8.hex_2c.Thm_OAI_NumberTheory_Transcendence_Curves_Perfect_assembled_s841
import Theorems.hex_e2.hex_b4.Thm_OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_JetMat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrices on jets

`jetMat` is multiplication by a power series matrix on finite jets. `translateMat` records
Taylor coefficients of a polynomial at a new center. Matrices act from the left throughout.
These will be the building blocks for continuation gates on curves.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped Kronecker
variable {α β γ R S : Type*}

section jetMat
open PowerSeries

variable [Semiring R]

variable (n : ℕ) (f : Matrix α β R⟦X⟧)

theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..

theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl

theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]

theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]

@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)

theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', ite_eq_right hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl

theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]

end jetMat

section translateMat
variable [CommSemiring R]
open Polynomial

variable (m n : ℕ) (a : R)

theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]

theorem translateMat_map [CommSemiring S] (φ : R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ := by
  ext
  simp [translateMat_apply]

end translateMat

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_TaylorSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp, to_fun taylorSeries_fun_neg] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

@[to_fun taylorSeries_fun_sub]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

/-! ## Composition -/

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic continuation packets — specification

Shared analytic lemma for the jet constructions with curve transports.

A system on a punctured line transports columns and gives holomorphic frames locally.
To transfer a vector of scalar jets along a chain, first multiply by the Taylor series
of the initial frame, then use a universal jet continuation matrix (binomial translations
in global coordinates), then multiply by the Taylor series of the inverse final frame.
This recipe is arithmetic given arithmetic Taylor coefficients and chain points.

The result models actual transport at high precision on projecting to low modes.
More subtly, *even before projecting*, there is a model operator, a sum of transports
tensor arbitrary jet-register operators, differing at extremely high precision modulo low
rank. Its paths are controlled and it behaves the same way on low modes.

No fixed-dimensionality hypothesis; quantitative statement below.
-/

noncomputable section
open Filter
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel MatrixApprox

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

lemma len_eq (m t : ℕ) : len m t = 2^t * m := by
  induction t with
  | zero => simp [len]
  | succ t ih => rw [len, ih, pow_succ', mul_assoc]

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_Group_Relations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial relations on matrices

We use entries of a matrix and of its inverse in polynomial equations. This file
introduces the convention `glEntries`, evaluation, and `GLRelations`. We include
an application to equations for schematic closures of subvarieties of GL.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl

lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p

/-!
Let `s` give the complex points of a reduced closed subscheme in GL over ℚ,
with defining ideal thus `GLRelations ℚ s`. Then its schematic closure in GL
over ℤ has defining ideal `GLRelations ℤ s` — the contraction by
`comap_GLRelations`.
-/

end OAI.NumberTheory.Transcendence.Groups
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

/-! ## Norm bounds for evaluation. -/

variable {σ τ R S : Type*}

section Weighted

variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}

/-- Evaluation is bounded by the ℓ¹ seminorm at any polyradius bounding images of variables.
Does not require the given seminorms to be normalized. -/
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)

lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)

lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)

end Weighted

variable [SeminormedCommRing R] [SeminormedCommRing S]

variable {B : ℝ}

lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p

lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p

lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p

end MvPolynomial
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arcs — a shared path packet for the continuation constructions

This file defines `Available`, a key lemma target used both in the proof
of the drive (arithmetic path shifts) and for sharp approximation
(loop gates). It concerns transport along **one path** and makes no
reference to the applications. As in the analytic continuation lemma,
parameters can grow simultaneously and polynomial savings are explicit;
the fixed constants need not be effective.

* `Transition`: top level data, like the path transfer and the menu
  of all monodromy-translated path transfers at each embedding.
* `Realization`: scalar arithmetic Cauchy matrix, with the analytic
  continuation conclusion after coupling to any polynomial register
  using two endpoint series.
* `Available`: existence with costs; see end of file.

All matrices act on columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm

/-! ## Auxiliary lifts into a triple tensor product -/

section Tensor

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}

variable {J'' K'' : Type*}

lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]

lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]

lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]

lemma map_onSides [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f) := by
  ext
  simp [onSides_apply, apply_ite f]

end Tensor

variable {ι : Type} [DecidableEq ι] [Fintype ι]

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
lemma map_run {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Poly ι J) (g : GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g) := by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm

variable {n m l : ℕ} [NeZero n]

lemma map_sandwich {S : Type} [CommRing S] (f : qbar →+* S)
    (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))) := by
  simp only [sandwich, Matrix.map_mul, map_onLast, map_onSides, ← map_run, jetMat_map]

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp

end Emb

end

end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

section

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩

end

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Place_Product
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Emb

attribute [local instance] primes_fact

lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Logs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates and the product formula for embeddings

We use bounds of the form `v.abv x ≤ exp a` (rather than `log (v.abv x) ≤ a`,
to avoid problems at zero). This file gives elementary ways of combining
such bounds, and introduces local contributions to height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)

/-! ## Local estimates -/

section

variable {x y : K} {a b : ℝ}

lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _

lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h

lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv

lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one

end

/-! ## Product formula and integrality -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _

end

/-! ## Local contributions -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))

end

/-! ## Mean logs -/

variable [CharZero K]

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

/-! ## Local bounds and denominators -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_PowerSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open scoped MvPolynomialNorm

variable {ι κ K : Type*}

/-- If the orders sum to at most n, they can be arranged so that the i-th is
at most floor(n/i), counting from 1. -/
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h

namespace Emb

variable [Field K] (v : Emb K)

lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, ite_eq_left hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)

variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}

/-- Cost of a d-factor product with individual grades summing to at most n. -/
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)

lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h

lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum,
    add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))

end Emb

open Emb
variable [Field K]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n : ℕ} {h : ℝ}

/-- Applying integral polynomials of degree ≤ d with coefficient sum ≤ exp h. -/
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n : ℕ) (x : ι → PowerSeries K)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d, affineHeight (jetCoeffs (n / (k+1)) x) := by
  let b (k : ℕ) (v : Emb K) := v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v : Emb K) := v.arch (h + d + n)
  have hb (k : ℕ) (v : Emb K) : 0 ≤ b k v := v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d, b k v) by
    rwa [mean_add a, mean_sum _ b, mean_arch, sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d, b k v), ← zero_mul (m.val : ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul, add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i, ⟨j, Nat.lt_succ_iff.mpr hj⟩)

/-- Input coefficient height growing linearly. -/
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n : ℕ)
    {x : ι → PowerSeries K} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ m ≤ n, affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)) := by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d, (A + B * n * ((k+1 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d := by
      simp [sum_add_distrib, ← mul_sum, harmonic]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

/-- Rank bound by number of possibly nonzero columns. -/
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

end LowRank
end rank

section near

variable [NormedField K] [Fintype n]

namespace Near

theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e

theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Tau
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar continuation matrices
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Real (exp log)
open MatrixApprox

theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _

theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)

namespace Curves.Continuation

theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)

theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl

theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl

theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]

end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _

end Reindex

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

end Scaling

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

end Powers

/-! ## Arithmetic -/

namespace Emb

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

end Budget

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

end Arithmetic

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, ite_eq_left rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, ite_eq_right ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne

lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic budgets for affine height

A *budget* is a nonnegative local loss of controlled mean. Typical use:
upper bounds on log-size of entries, simultaneously for a family of algebraic data.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

open Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

namespace Budget

variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}

lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb

lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx

end Budget

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height calculus for arithmetic matrices

The logarithmic affine height of *all* entries in a family, characterized
as the minimum budget cost for adelic entry bounds.
All logs are natural logs.

* `MatHeight a A` for a family of matrices, `SmallHeight` for one.
* `matHeight_iff`, `smallHeight_iff` via `affineHeight`.
* `MatHeight.mul`, `.list_prod`, `.msteps`, `.restrict` etc.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker

variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable {a b : ℝ}

theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)

theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)

namespace MatHeight

variable {A B : X → Matrix m n K}

/-- Copy entries (or zero). -/
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l

theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)

theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)

theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩

end MatHeight

namespace SmallHeight

variable {A B : Matrix m n K}

theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())

theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab

theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)

theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g

theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _

theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one

theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'

theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'

end SmallHeight

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable [NormedField K] {a r : ℝ}

theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp

end

end basisMap

section block

variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}

variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]

theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e

theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _

end block

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

namespace Coord

section

variable [CommSemiring K]

theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm

end

end Coord

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)

namespace Coord

variable {G : Coord m n K}

theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩

theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩

theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)

end Coord

variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}

theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _

end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Cut
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a continuation matrix

Arithmetic height of the jet translation matrix, the chain matrix `tau`,
and the result of cutting a full transfer.
Stability of transport support and estimates when cutting.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix MatrixApprox
open scoped Kronecker

variable {m n : ℕ}

section Arithmetic

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

open Arith Emb

lemma translateMat_family_height (m n : ℕ) {X : Type*} (z : X → K)
    (hz : (Set.range z).Finite) :
    MatHeight ((1 + affineHeight z) * n) (fun x => translateMat m n (z x)) := by
  rw [add_mul, one_mul, mul_comm (affineHeight z)]
  refine ⟨_, (Budget.arch (Nat.cast_nonneg n)).add
    ((Budget.logsAff hz).const_mul (Nat.cast_nonneg n)), ?_⟩
  intro v x i j
  simp only [translateMat_apply]
  apply v.abv_mul_le
  · rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, ← Real.norm_eq_abs]
    exact (norm_natCast_choose_le ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  · refine (v.abv_pow_le (v.abv_le_exp_logsAff hz x) _).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans j.isLt.le)) (v.logsAff_nonneg hz))

lemma translateMat_height (m n : ℕ) (z : K) :
    SmallHeight ((1 + height z) * n) (translateMat m n z) :=
  translateMat_family_height m n (fun _ : Unit => z) (Set.finite_range _)

namespace Curves.Continuation

lemma tau_height (t : ℕ) (z : ℕ → K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, SmallHeight (c * m) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    exact ⟨0, le_rfl, fun m => by rw [tau_zero, zero_mul]; exact SmallHeight.one⟩
  | succ t ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i => z (i+1))
    have hz := height_nonneg (z 1 - z 0)
    refine ⟨c + (1 + height (z 1 - z 0)) * 2^(t+1) + 2^t, by positivity, fun m => ?_⟩
    rw [tau_succ]
    refine ((h m).mul (translateMat_height ..)).mono ?_
    rw [add_mul (c+_), Fintype.card_fin, len_eq, len_eq]
    push_cast
    apply add_le_add
    · rw [add_mul c, mul_assoc]
    · exact Real.log_le_self (by positivity)

end Curves.Continuation
end Arithmetic

namespace Curves.Continuation

variable {R S I J : Type*} [Fintype J] [DecidableEq J] {a r : ℝ}

lemma cut_map [CommSemiring R] [CommSemiring S]
    (d : R) (M : Matrix (I × Fin m) (J × Fin n) R) (f : R →+* S) :
    (cut d M).map f = cut (f d) (M.map f) := by
  rw [cut, cut, Matrix.map_mul, map_kronecker, translateMat_map,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma cut_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {M : Matrix (I × Fin m) (J × Fin n) R} (h : SmallHeight a M) (d : R) :
    SmallHeight (a + (1 + Arith.height d) * m + Real.log (Fintype.card (J × Fin n))) (cut d M) := by
  apply h.mul
  exact (SmallHeight.one.kronecker (translateMat_height ..)).mono (zero_add _).le

lemma cut_near [NormedField R]
    {M N : Matrix (I × Fin m) (J × Fin n) R} (h : Near r a M N)
    {d : R} {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    Near r (a + (1+b)*m + Real.log (Fintype.card (J × Fin n))) (cut d M) (cut d N) := by
  apply h.mul_right
  exact (MatSmall.one.kronecker (translateMat_small _ _ hb hd)).mono (zero_add _).le

lemma allowed_right {l : ℕ} {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (A : Matrix (Fin n) (Fin l) ℂ) :
    M * ((1 : Matrix J J ℂ) ⊗ₖ A) ∈ allowed m l s := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨L, hL, N, rfl⟩ := h
    rw [← mul_kronecker_mul, Matrix.mul_one]
    exact Submodule.subset_span ⟨L, hL, _, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h

lemma cut_allowed {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (d : ℂ) : cut d M ∈ allowed m m s :=
  allowed_right h _

end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_JetMatHeight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height of jet matrices -/

section

namespace OAI.NumberTheory.Transcendence

open Matrix MatrixApprox Arith Emb

variable {K I J X : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Control the height by a family containing the relevant coefficients. -/
lemma jetMat_height {n : ℕ} {f : Matrix I J (PowerSeries K)} {x : X → K}
    (hx : (Set.range x).Finite)
    (h : ∀ i j m, m < n → PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f) := by
  refine ⟨_, Budget.logsAff hx, ?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a, ha⟩ := h i.1 j.1 (i.2 - j.2 : ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Arithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting an arc

* Galois covariance and height of `sandwich` and its cut version `square`.
* Estimates and transport support for `square`.

This uses the harmonic cost bound on height after polynomial operations
on power series: it is crucial not to lose a full factor of the degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d : ℕ} [NeZero n]
    {t : Transition ι} {h h' : Hol ι} {p : Poly ι J}

variable (R : Realization t h h' k c n a m)

lemma Light.map (hh : Light t c h) (σ : GK t.K) :
    GeneralLinearGroup.map (PowerSeries.map ((σ : GQ).toAlgHom.toRingHom)) h = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro l
  change PowerSeries.coeff l (PowerSeries.map (σ : GQ).toAlgHom.toRingHom (h.val i j)) = _
  rw [PowerSeries.coeff_map]
  exact (mem_GK _).mp σ.property _ (hh.inField (false,i,j) l)

section

variable {S I I' J₀ J' H : Type*} [CommSemiring S]

lemma onLast_perm [DecidableEq H] (e : Equiv.Perm H) (M : Matrix (I × J₀) (I' × J') S) :
    (onLast H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _)) = onLast H M := by
  ext
  simp [onLast_apply]

lemma onSides_perm [DecidableEq H] (e : Equiv.Perm I) (f : Equiv.Perm I')
    (M : Matrix (I × J₀) (I' × J') S) :
    (onSides H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr f (.refl _)) (.refl _)) =
        onSides H (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  ext
  rw [submatrix_apply, onSides_apply, onSides_apply]
  rfl


lemma cut_perm [DecidableEq I'] [Fintype I'] {l : ℕ} (z : S)
    (M : Matrix (I × Fin m) (I' × Fin l) S) (e : Equiv.Perm I) (f : Equiv.Perm I') :
    (cut z M).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _)) =
      cut z (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  rw [cut, cut, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr f (.refl _))]
  congr 1
  ext
  simp [one_apply]
end

lemma Realization.sandwich_invariant (hh : Light t c h) (hh' : Light t c h')
    (σ : GK t.K) :
    (sandwich p h h' R.F).map (σ : GQ).toAlgHom.toRingHom =
      (sandwich p h h' R.F).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  rw [map_sandwich, hh.map, hh'.map, sandwich,
    ← submatrix_mul_equiv _ _ _ (t.src.perm σ),
    ← submatrix_mul_equiv _ _ _ (t.dst.perm σ)]
  unfold Endpoint.perm
  rw [onLast_perm, onLast_perm, onSides_perm]
  congr 3
  exact Matrix.ext fun _ _ => R.invariant σ _ _ _ _

lemma Realization.square_invariant (hh : Light t c h) (hh' : Light t c h')
    (hd : (t.delta : ℂ) ∈ t.K) (σ : GK t.K) :
    (R.square p).map (σ : GQ) =
      (R.square p).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  have hz : (σ : GQ).toAlgHom.toRingHom t.delta = t.delta :=
    (mem_GK _).mp σ.property _ hd
  change (R.square p).map (σ : GQ).toAlgHom.toRingHom = _
  rw [square, cut_map, sandwich_invariant R hh hh', hz]
  exact (cut_perm ..).symm

section

variable {S I I' J₀ J' : Type*} [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S]
    (H : Type*) [DecidableEq H]
    {M : Matrix (I × J₀) (I' × J') S} {c : ℝ}

lemma height_onLast (h : SmallHeight c M) : SmallHeight c (onLast H M) := by
  apply h.restrict
  intro i j
  rw [onLast_apply]
  split
  · exact fun _ => ⟨_, _, rfl⟩
  · simp

lemma height_onSides (h : SmallHeight c M) : SmallHeight c (onSides H M) := by
  exact (height_onLast H h).reindex ..

end

private lemma jetMat_coeffs_height {S I I' : Type*} [Field S] [CharZero S]
    [Algebra.IsAlgebraic ℚ S] [Finite I] [Finite I']
    (f : Matrix I I' (PowerSeries S)) (m : ℕ) :
    SmallHeight (affineHeight (jetCoeffs m (fun ij : I × I' => f ij.1 ij.2))) (jetMat m f) := by
  apply jetMat_height (Set.finite_range _)
  exact fun i j l hl => ⟨((i,j), ⟨l, by omega⟩), rfl⟩

lemma Light.jet_height (hh : Light t c h) (hp : Test t.grade d p) (m : ℕ) :
    SmallHeight (jetCost c d m) (jetMat m (run p h)) := by
  let x := glEntries h
  have hx (l : ℕ) (_ : l ≤ m) : affineHeight (jetCoeffs l x) ≤ c + (c : ℝ) * l := by
    exact (hh.height (l+1)).trans (by push_cast; exact le_of_eq (by ring))
  have he := affineHeight_jetCoeffs_aeval_linear m (by positivity) hx
    (p := fun ij : J × J => p ij.1 ij.2)
    (fun _ => hp.degree _ _) (by positivity) (fun _ => hp.norm _ _)
  apply (jetMat_coeffs_height _ _).mono
  simp_rw [run_apply p h]
  exact he

lemma Realization.sandwich_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l) (sandwich p h h' R.F) :=
  ((height_onLast _ (hh'.jet_height hp m)).mul
    (height_onSides _ (smallHeight_iff.mpr R.height))).mul
    (height_onLast _ (hh.jet_height hp R.l))

lemma Realization.square_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l +
      (1 + Arith.height t.delta) * m + logIndex ι n J R.l) (R.square p) :=
  cut_height (R.sandwich_height hh hh' hp) _

lemma Realization.square_ref (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (ht : t.valid 1) (ha : 2 ≤ a) :
    MatSmall (-((k : ℝ)*m))
      ((R.square p).map qbar.val -
        (simultaneous t 1 n p t.target ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  obtain ⟨T, he, h⟩ := R.model 1 hd hm hp ht ha le_rfl
  change MatSmall _ ((R.square p).map (emb 1) - _)
  rw [square, cut_map, ← he rfl]
  exact h.2.1

lemma Realization.square_loc (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (σ : GQ) (ht : t.valid σ)
    {b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    {u : ℝ} (hu : 0 ≤ u) (hu' : ‖emb σ t.delta‖ ≤ Real.exp u) :
    ∃ L ∈ allowed m m
        (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g}),
      Near ((Fintype.card (Index ι n J m) : ℝ) / b)
        (-((b : ℝ)*m) + (1+u)*m + logIndex ι n J R.l)
        ((R.square p).map (emb σ)) L := by
  obtain ⟨_, _, _, _, M, hs, _, _, h⟩ := R.model σ hd hm hp ht hb hba
  rw [square, cut_map]
  refine ⟨_, cut_allowed hs (emb σ t.delta), ?_⟩
  have hn := cut_near h hu hu'
  simpa only [logIndex, Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hn

omit [DecidableEq J] [Fintype J] in
/-- From transport support to individual register blocks. -/
lemma allowed_register {σ : GQ} {s : Set (GL ι ℤ)} {l : ℕ}
    {M : Matrix (Index ι n J m) (Index ι n J l) ℂ}
    (h : M ∈ allowed m l (simultaneous t σ n p '' s))
    (u' u : Sheet ι n) (b' : Fin m) (b : Fin l) :
    M.submatrix (fun j => ((u', j), b')) (fun j => ((u, j), b)) ∈
      Submodule.span ℂ
        ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨g, hg, rfl⟩, L, rfl⟩ := h
    by_cases hu : u' = t.step σ n g * u
    · have hm : run p (t.dR σ g) ∈ Submodule.span ℂ
          ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) :=
        Submodule.subset_span ⟨g, ⟨hg, hu⟩, rfl⟩
      convert Submodule.smul_mem _ (L b' b) hm using 1
      all_goals try with_reducible_and_instances rfl
      ext
      simp [simultaneous, hu, mul_comm]
    · convert (Submodule.zero_mem _) using 1
      all_goals try with_reducible_and_instances rfl
      ext
      simp [simultaneous, hu]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Card
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting sheets -/

section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix

lemma card_sheet_le (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι) := by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _ := by rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_mul]

end OAI.NumberTheory.Transcendence.Arc
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Route
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Display
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_core _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing systems in varying coordinates

Convenient constructors for analytic continuation systems: chart the
slots (fixed register) by varying finite alphabets (e.g. fibres of a
cover); in these coordinates the transport may be simpler, e.g. given
by wreath product matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open scoped Kronecker

variable {A : Finset ℂ}

namespace Display

variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)

lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..

lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]

variable {H H' : Type*} {x y : U A}

lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]

variable [∀ x, DecidableEq (ι x)]

namespace Sound
variable {D} (h : D.Sound)
include h

variable [DecidableEq S]

lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const

lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)

/-- Full transfer in terms of the display. -/
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]

lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p

end Sound
end Display

/-! ## Wreath product displays -/

namespace Wreath

variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]

lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl

variable [∀ x, DecidableEq (ι x)]

lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]

lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]

namespace Sound
variable {W} (h : W.Sound)
include h

variable {H : Type*} (r : H → ι x)

lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl

lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl

end Sound

variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]

lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _

lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)

lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)

end Wreath

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Localization_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths — basic lemmas

Cores exhaust the punctured plane. Short paths are monotone in both
parameters (for positive radius); every path class is short with
some parameters; can certify by relative motion over subintervals.
-/

noncomputable section

open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ} {R S X : ℝ}

/-! ## Basic geometry parameter -/

lemma Geometry.one_le (h : Geometry A R) : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 100).trans h.large

lemma Geometry.pos (h : Geometry A R) : 0 < R := one_pos.trans_le h.one_le

lemma eventually_geometry (A : Finset ℂ) : ∀ᶠ R in atTop, Geometry A R := by
  have h₁ : ∀ᶠ R in atTop, ∀ a ∈ A, ‖a‖ ≤ R / 4 := by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂ : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b := by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (A.card : ℝ), h₁, h₂]
    with R hR h hc hs
  exact ⟨hR, h, fun {_} => hc _, fun ha => hs _ ha _⟩

/-! ## Cores -/

variable {x y z : U A}

lemma eventually_subset_core {K : Set (U A)} (hK : IsCompact K) :
    ∀ᶠ R in atTop, K ⊆ core A R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ y ∈ K, 1 / R ≤ dist (y : ℂ) a := by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B, hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR, fun ha => hd _ ha y hy⟩

/-! ## Edges -/

lemma Edge.direct_trans (h : Edge R x y) (g : Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble

lemma Edge.segment_core (h : Edge R x y) {t : U A}
    (ht : (t : ℂ) ∈ segment ℝ (x : ℂ) y) : InCore (2 * R) t where
  norm_le := by
    have hx := h.source.norm_le
    have ht' : ‖(t : ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0 : ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x : ℂ)]
  le_dist {a} ha := by
    have hxt : dist (x : ℂ) t ≤ dist (x : ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist (x : ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2, ← div_div]
    linarith [dist_triangle (x : ℂ) t a, h.source.le_dist ha]

/-! ## Short paths -/

variable {n m : ℕ} {p : πpath x y}

lemma Short.symm (hp : Short R n p) : Short R n p.symm := by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans, direct_symm, Nat.add_comm]
    exact h.symm.short.trans ih

lemma Short.cast (hp : Short R n p) {x' y' : U A}
    (hx : x' = x) (hy : y' = y) : Short R n (p.cast hx hy) := by
  subst x' y'
  simpa using hp

/-! Inclusion of punctured lines -/

/-! ## A relative motion criterion -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MatOp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

section Block

variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)

theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl

end Block

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

end Basic

end Matrix
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Tracing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracing

A fixed path class admits fine chains in any dense subset containing
the endpoints (and in a fixed core). Also simultaneous version for
finitely many path classes and a jointly dense parametrization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval

variable {A : Finset ℂ} {x y : U A} {t : ℕ}

variable {p : πpath x y} {z : ℕ → U A}

lemma Traces.path_eq (h : Traces p t z) : path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec

/-! ## Sampling a path -/

private lemma uniform_partition (ht : 0 < t) :
    ∃ s : ℕ → I, s 0 = 0 ∧ s t = 1 ∧ ∀ i, dist (s i) (s (i+1)) ≤ 1 / (t : ℝ) := by
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t), ?_, ?_, fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, ← sub_div]
  simp [abs_of_pos ht']

private lemma sample {R : ℝ} (γ : Path x y) (s : ℕ → I)
    (hs : s 0 = 0) (ht : s t = 1)
    (h : ∀ i r, r ∈ uIcc (s i) (s (i+1)) → Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)) := by
  have key (i : ℕ) : path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)) := by
    induction i with
    | zero => rw [path, γ.subpath_self, mk_refl]
    | succ i ih =>
      have E : mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))) := by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩ := (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step, ih, ← E, ← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx : γ (s 0) = x) (hy : γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs, ht]
  exact ⟨γ.source, γ.target, by rw [γ.subpath_zero_one, mk_cast]⟩

lemma eventually_sample (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ z, (∀ i, InCore R (z i)) ∧ (∀ i, dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z := by
  induction p with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε, hε, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het : 1 / (t : ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩ := uniform_partition ht
  have core r := hc (mem_range_self r)
  refine ⟨_, fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R := R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd : dist (s i) r ≤ dist (s i) (s (i+1)) := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))

/-! ## Perturbation -/

lemma path_square {z' : ℕ → U A} {R S : ℝ}
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z') := by
  induction t with
  | zero => rw [path, path, refl_trans, trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step, path_step, ← trans_assoc _ (path i z'), ← ih, trans_assoc, trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]

lemma Traces.congr {z' : ℕ → U A} {R S : ℝ} (hz : Traces p t z)
    (hx : z' 0 = x) (hy : z' t = y)
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) : Traces p t z' := by
  have aux {a b c d : U A} (h₁ : a = x) (h₂ : b = y) (h₃ : c = x) (h₄ : d = y)
      {q : πpath c d} (e : (p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄ := by
    subst a b c d
    simpa using e.symm
  have e := path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx, hy, aux _ _ hx hy e⟩

private lemma perturb {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 3 * ε ≤ δ) (hε : 3 * ε ≤ 1 / (2 * R) / 2)
    (hc : ∀ i, InCore R (z i)) (hd : ∀ i, dist (z i) (z (i+1)) ≤ ε)
    (hz : Traces p t z)
    {w : ℕ → ℂ} (hx : w 0 = x) (hy : w t = y) (hw : ∀ i, dist (z i : ℂ) (w i) ≤ ε) :
    ∃ z', (∀ i, w i = (z' i : ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z' := by
  have hε0 := dist_nonneg.trans (hd 0)
  have hr := one_pos.trans_le hR
  have hε' : ε ≤ 1 / R / 2 := by rw [mul_comm 2, ← div_div] at hε; linarith
  let z' (i) : U A :=
    ⟨w i, (hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw : ∀ i, dist (z i) (z' i) ≤ ε := hw
  have hc' i := (hc i).of_close hR ((hw i).trans hε')
  have hd' i : dist (z' i) (z' (i+1)) ≤ 3 * ε := by
    linarith [hd i, hw i, hw (i+1), dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z', fun _ => rfl, ⟨fun _ => hc' _, fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩

/-! ## Simultaneous tracing -/

variable {K : Type*}

lemma eventually_tracing_pi {ι : Type*} [Finite ι] {A : ι → Finset ℂ}
    {x y : ∀ v, U (A v)} {f : K → ι → ℂ} (hf : DenseRange f)
    {a b : K} (ha : ∀ v, f a v = x v) (hb : ∀ v, f b v = y v)
    (p : ∀ v, πpath (x v) (y v)) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∀ v, ∃ z : ℕ → U (A v), (∀ i, f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z := by
  cases nonempty_fintype ι
  have h : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε := min δ (1 / (2*S) / 2) / 3
  have hs' := one_pos.trans_le hR
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i : ℂ)) ε hε
  let w i := if i = 0 then a else if i = t then b else u i
  have hw : w 0 = a := ite_eq_left rfl
  have hw' : w t = b := by simp [w, ht.ne']
  refine ⟨w, hw, hw', fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw, ha]
  · rw [hw', hb]
  · intro i
    by_cases hi : i = 0
    · rw [hi, hw, ha, (hz v).source, dist_self]
      exact hε.le
    by_cases hi' : i = t
    · rw [hi', hw', hb, (hz v).target, dist_self]
      exact hε.le
    rw [show w i = u i by simp [w, hi, hi']]
    exact (dist_le_pi_dist (fun v => (z v i : ℂ)) _ v).trans (hu i).le

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Exponential_Transport_LoopDress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dressing a sheet step

Put a second local system (on an auxiliary alphabet Y) in parallel with a
given step. The arithmetic prescription is multiplicative on frame changes:
take the jet transform of the starting frame; run the step on sheets and jets;
take jet transform by the terminal inverse frame.

Here pure matrix identities and compatibility with the archimedean model
(one full jet transfer), plus finite place error estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker

variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}

section
variable [CommRing R]

open scoped PowerSeries

section
variable [DecidableEq Y]

lemma widen_mul [Fintype β] [Fintype Y]
    (S : Matrix (γ × Fin k) (β × Fin m) R) (T : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T := by
  unfold widen
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

lemma widen_kron (P : Matrix β α R) (T : Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1 : Matrix Y Y R)) ⊗ₖ T := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..

lemma widen_jet (A : Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1 : Matrix Y Y R⟦X⟧)) := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i' = j' <;>
    simp [widen, swap, jetMat_apply', h]

end

variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]

omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]

omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]

end

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_SlotGate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The scalar arithmetic gate

Once prepared, slot data define the arithmetic gate of the arc for every
base length, independently of the representation (and even of the desired
secondary precision). This file has its invariance, height estimate, and how
it transforms algebraically in the presence of a representation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker

/-! ## Wrapping a bare jet transfer in power series -/

section

variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}

lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl

variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)

lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]

lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [one_apply]
  rw [he]
  rfl

variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, swap, one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]

end

/-! ## Slot gate -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]

namespace Slot

variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}

lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl

lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl

open Real (log exp)

/-- Height slope on the scalar gate, linear in the jet length times log modulus.
We amortize both the slot dimension and the fixed intercept. -/
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]

end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Scene
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running a test on a scene

Apply the test representation blockwise over the terrain. This gives a
display whose full tag-to-tag transfer is exactly dressing of the arithmetic
gate, by the Taylor series property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}

/-! ## Analyticity and norm for test representations -/

lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]

variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}

lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]

/-! ## On a moderate terrain -/

namespace Terrain

variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}

namespace Moderate
variable (h : T.Moderate gr C H)
include h

lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm

end Moderate
end Terrain

namespace Slot.Scene

variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}

variable (P : s.Scene t h h' σ R δ l w C H)

lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p

lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p

/-- Compatibility of arithmetic and analytic transfers. -/
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]

lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target

section
omit [DecidableEq J]

variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl

lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl

lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, ite_eq_right (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩

end

lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)

/-! ## Growth bounds -/

section
omit [DecidableEq J]

lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _

lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _

end

lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]

end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_Matrix_UnitriangularGrowth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial growth of unitriangular products

An entrywise norm bound, with no need for an order on all blocks.
-/

section

namespace Matrix

variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp <;> positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x] <;> positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PowBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking polynomial growth

Similar to `ExpBound` but for absorbing costs into a polynomial in
the scale. Also works if the scale is bounded.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter

variable {α : Type*}

namespace PowBound

variable {B f g : α → ℝ}

lemma eventual (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |f x| ≤ (_root_.Max.max 2 |B x|)^n := by
  obtain ⟨n,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)

lemma bound (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 2 ≤ B x → f x ≤ B x ^ n := by
  filter_upwards [hf.eventual] with n h x hx
  have hx' : 0 ≤ B x := zero_le_two.trans hx
  simpa [abs_of_nonneg hx', max_eq_right hx] using (le_abs_self _).trans (h x)

lemma self (B : α → ℝ) : PowBound (B := B) B :=
  ⟨1, fun _ => by simp⟩

@[fun_prop] lemma arg : PowBound (fun x : ℝ => x) (fun x => x) := self _

lemma mono (hg : PowBound g B) (h : ∀ x, |f x| ≤ |g x|) : PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)

lemma of_le (hg : PowBound g B) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)

@[fun_prop] lemma add (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x + g x) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n+1, fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)

@[fun_prop] lemma neg (hf : PowBound f B) : PowBound (B := B) (fun x => -f x) :=
  hf.mono fun x => by simp

@[fun_prop] lemma sub (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

@[fun_prop] lemma abs (hf : PowBound f B) : PowBound (B := B) (fun x => |f x|) :=
  hf.mono fun x => by simp

@[fun_prop] lemma max (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => max (f x) (g x)) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n, fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x

@[fun_prop] lemma ceil (hf : PowBound f B) :
    PowBound (B := B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le

end PowBound

/-! Typical use. -/

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Short
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short paths across scenes

From controlled growth on edges and unipotence of the terrain
transport, we control even the integral transport matrices at a match.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Terrain.Moderate

variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}

private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM

private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)

end Terrain.Moderate

open Terrain.Moderate

private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e

private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)

lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    fun_prop
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ProdSwap
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Swapping registers of matrices
-/

section

open scoped Kronecker

variable {m n k p q r R : Type*}

namespace Matrix

variable (A B : Matrix (m × p) (n × q) R)

theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]

theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Semiring R]

theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]

end Matrix
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Continuation_Model
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport model lemmas

In particular for changing endpoint frames.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩

theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx

theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _

theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Available
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiSeries_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.refPath_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.pull_app _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc availability from preparation

Apply the analytic continuation theorem after inserting a test
representation. We can choose the localization parameter of the theorem
only linearly larger than our desired precision: the ratio of the slot
cardinality to the number of tagged sheets is bounded. Since our precision
can be independent of the number of sheets, this lets us use the short-path
conclusion of the theorem without getting transport bounds that grow
with the number of sheets.
-/

section
noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

lemma HasModel.widen_span {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {h p r j : ℝ} {S S' : Set (Matrix X Y ℂ)} {d : ℂ} {g : Matrix X Y ℂ}
    {F : Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf : HasModel h p r j S d g F) (hs : S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩

end OAI.NumberTheory.Transcendence.Curves.Continuation

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t : Transition ι}

lemma Light.mono {h : Hol ι} {c c' : ℕ} (hh : Light t c h) (hle : c ≤ c') :
    Light t c' h where
  upper := hh.upper
  constant := hh.constant
  inField := hh.inField
  height N := (hh.height N).trans (by gcongr)

/-! ## Paying growth and intercept costs -/

private lemma scale (Q : Prop) {D : ℝ} (hD : 1 ≤ D) {C : ℕ} (hC : 1 ≤ (C : ℝ))
    (t : Transition ι) :
    ∀ᶠ c : ℕ in atTop, ∀ (n a : ℕ) [NeZero n] (_ : 2 ≤ n) (_ : 2 ≤ a)
      (s : Slot ι n) (H : ℝ) (_ : 1 ≤ H) (_ : Q → H ≤ (n : ℝ)^C)
      (_ : s.Controlled t C H),
      ∃ e : ℕ, (Q → e = 0) ∧ ∀ m : ℕ, e ≤ m →
        ∀ b d : ℕ, 2 ≤ b → b ≤ a → 1 ≤ d → (n*a)^c * d ≤ m →
        let r := (D * b)^20
        (Fintype.card s.S : ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r := by
  let f := Fintype.card ι * Fintype.card ι
  let r (x : ℝ) := (D*x)^20
  have h₁ : PowBound (fun x => (24 * x^C) * r x) (fun x => x) := by unfold r; fun_prop
  have h₂ : PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x) := by unfold r; fun_prop
  have h₃ : PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x) := by unfold r; fun_prop
  filter_upwards [h₁.bound, h₂.bound, h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y : ℝ := ((n*a : ℕ) : ℝ)
  have hnya : n ≤ n*a := Nat.le_mul_of_pos_right _ (by omega)
  have haya : a ≤ n*a := Nat.le_mul_of_pos_left _ (by omega)
  have hny : (n : ℝ) ≤ y := Nat.cast_le.mpr hnya
  have hy : 2 ≤ y := le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊, fun h => ite_eq_left h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : y^c * d ≤ m := by unfold y; exact_mod_cast hm'
  have hm₀ : y^c ≤ (m : ℝ) := (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr : 1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega : 1 ≤ b)))
  have hr' : r b ≤ r y := by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh : 24 * H * r b ≤ m := by
    by_cases h : Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu := (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [ite_eq_right h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs' : 24 * Fintype.card s.S * r b ≤ m := by
    have hsheet : (Fintype.card (Sheet ι n) : ℝ) ≤ (n : ℝ)^f := by
      exact_mod_cast card_sheet_le ι n
    have hs'' : (Fintype.card s.S : ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc : (24 * (C * r b)) * r b * d ≤ m := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry := hr.trans hr'
    gcongr
  have aux {x : ℝ} (hx : 0 ≤ x) : x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs', (aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh, ?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh, hs', hc]

private lemma rank_budget {n : ℕ} [NeZero n] {s : Slot ι n} {C D H : ℝ}
    (hs : s.Controlled t C H) (hD : 0 < D) (hCD : C ≤ D)
    (J : Type) [Fintype J] (m b : ℕ) :
    Fintype.card (s.S × J) * (m : ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m : ℝ) / b := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc D, ← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)

/-! ## Main implication -/

lemma Prepared.available (hc : ContinuationClaim) {Q : Prop}
    (hp : Prepared t Q) : Available t Q := by
  intro k
  obtain ⟨hf, R, hR₀, prep⟩ := hp
  have hR : 1 ≤ R := by linarith only [hR₀]
  obtain ⟨δ, hδ, cont⟩ := hc R (k+1) hR₀ (by simp)
  obtain ⟨l, w, C, h, h', hw, hdelta, hC, hh, hh', prep⟩ := prep δ hδ
  obtain ⟨U, _, hcont⟩ := cont l
  obtain ⟨X₀, kont⟩ := eventually_atTop.1 hcont
  obtain ⟨D, hDC, hDR, hDX⟩ :=
    ((eventually_ge_atTop (C : ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD := hR.trans hDR
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨B,hB⟩ := Slot.gate_height t l w C
  obtain ⟨c, hc2, hcl, hcC, hcB, hcU, scl, short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩ := prep n hn
  obtain ⟨e,he,scl⟩ := scl n a hn ha s H hH hQ hs
  refine ⟨e, he, ?_⟩
  intro m hm he
  refine ⟨{
    l := len m l
    le := by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge := le_len _ _
    F := s.gate m l w
    height := ?_
    invariant := hs.gate_invariant hw _ _
    model := ?_ }⟩
  · obtain ⟨hs',hh',-⟩ := scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩ := scl m he b d hb hba hd hmd
    obtain ⟨P⟩ := scenes σ hσ
    have hDb : D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨u,v,y,z⟩ := P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M := kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_, P.thru_target hp, ?_⟩
    rw [← P.full_gate hp, hdelta, map_sub, P.base, P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩, e.symm⟩

end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_PathBasis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ofLoops_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.proAct_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.Extendable.extension_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.loop_of_loop _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.map_of _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_cast _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_symm _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.of_trans _root_.OAI.NumberTheory.Transcendence.Curves.ProPath.route_self _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free bases for path torsors; Betti paths

`PathBasis C α` gives a concrete multiplicative trivialization of all
path homotopy classes on `C` by a free group. It amounts to picking free
generators at one basepoint, plus paths to all other points (the space
is typically nonempty).

Given a basis we model all truncated Betti path torsors (linearized
path classes modulo the (n+1)-st power of the augmentation ideal) by
a **single** module `TWords R α n`, with path classes mapping in via
the Magnus expansion. We give some universal properties in this file.
Always multiply in **reverse chronological** order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Series

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

/-! ## Multiplicative series indexed by paths -/

/-! ## Magnus expansion and Betti paths -/

namespace PathBasis

variable (b : PathBasis C α)

variable [CommRing R]

variable [Finite α]

/-! ## Universal property for representations in series -/

/-! ## Functoriality -/

/-! ## Change of coordinates -/

variable [Finite β]

/-! ## Transport -/

variable (b' : PathBasis C β)

theorem transport_transport {γ : Type*} [Finite γ] (b'' : PathBasis C γ)
    (a : C) (p : πpath x y) (q : πpath y z) (v : TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v := by
  induction v using b.betti_induction a x <;> simp [*, -betti_trans]

@[simp] theorem transport_symm (a : C) (p : πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Matrices
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]

variable (f : TWords R α n →ₗ[R] TWords R β m)

variable (e d : TWords R α n ≃ₗ[R] TWords R α n)

theorem toGL_symm : toGL e.symm = (toGL e)⁻¹ := LinearEquiv.toGL_symm ..

end

/-! ## Leading terms -/

/-! ## Invertibility by linear terms -/



/-! ## Left regular representation -/

section
variable [Finite α] [DecidableEq α]

variable (f : TWords R α n)

theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _

end

end Series

open Series

variable {C : Type*} [TopologicalSpace C] [CommRing R]

namespace PathBasis

section
variable (b : PathBasis C α) [Finite α] [DecidableEq α]

variable (b' : PathBasis C α) (a : C) {x y z : C}

theorem transportGL_symm (p : πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹ := by
  rw [transportGL, transportGL, ← toGL_symm, transport_symm]

end

/-! ## A basis of actual paths

When assigning word coordinates, `W l` represents an integral linear combination
of paths (expand each letter as class of generator minus 1). It can also be
useful to have a basis of *single* paths.
-/

end PathBasis

namespace PathBasis

variable (b : PathBasis C α) [Finite α]

theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

namespace PathBasis

variable [Finite α] [DecidableEq α]

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}

attribute [local instance] analyticCurve

variable [CurveTopo]

theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_Splitting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splittings of finite étale algebras

Given points over a fixed map R→S, evaluation at these points is a
candidate splitting. We collect criteria and formulas, particularly
with S a field. We also give a trace criterion for étaleness.

For covers, use `A.IsSplitting x` (over an arbitrary target ring) where
`x` enumerates fiber points. In particular over an algebraically closed field
use `A.isSplitting` for the identity enumeration; or over any field use
`IsSplitting.of_injective` / `isSplitting_of_card`. Methods include
`trace`, `charpoly`, `basis`, `matrix_mul` and `idempotent_zero`.
`A.traceDual b` is the dual basis for the trace pairing; `A.dual b` then
gives access to the generic API in `EtaleTrace.Dual`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Module Polynomial

variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}

open scoped Matrix
variable {I J : Type}

namespace EtaleTrace

namespace Dual

variable {b c : Basis I R A} (d : Dual b c)
include d

theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _

open KaehlerDifferential

end Dual

end EtaleTrace

end OAI.NumberTheory.Transcendence

/-! ## Specialization to covers -/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Module Polynomial

variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}

variable {A}

namespace IsSplitting

variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)

include h

variable [Fintype I]

theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a

end IsSplitting

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}

theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero

namespace Cover

variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]

theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]

theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalRel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on paths

We work with complex automorphisms and allow the embedding to move;
this avoids choices of paths for comparisons across embeddings.
The relation `ProPath.GalRel σ p p'` tests, for all finite étale
covers over the source ring, that the profinite paths match by conjugation
on their fibers. We develop its naturality and basic properties.

`ProGalois` is our (to-be-proved) main existence and uniqueness
interface for smooth affine curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Function Filter Topology

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}

theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h

end Sol
namespace Curves

/-! ## Finite étale algebras -/

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}

/-! ## Conjugate profinite paths -/

namespace ProPath

namespace GalRel

variable {p : ProPath x y} {p' : ProPath x' y'}

theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩

theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩

end GalRel

end ProPath

namespace ProPath
variable [ProGalois] [SmoothCurve k A]

variable (σ)

variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h

end ProPath

end Curves

/-! ## Algebraic endpoints -/

namespace Sol

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}

theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)

theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)

end Sol
namespace Curves

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}

namespace ProPath

theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩

end ProPath

end Curves
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_ProBetti
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Covering.act _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

namespace PathBasis

variable (b : PathBasis X α)

theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp

variable [Finite α]

theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))

variable [DecidableEq α]

theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)

end PathBasis

/-! ## Maps between profinite path groupoids -/

variable {f : X → Y} {g : Y → Z}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α]

variable [DecidableEq α]

section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))

theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _

theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]

end

/-! ## Continuity of matrix families -/

end PathBasis
end

/-! ## The image of paths -/

variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}

namespace PathBasis

variable (b : PathBasis X α)

variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)

@[fun_prop]
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_GalMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveAway _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurvePolynomial _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois matrices in path bases

Betti coordinates send conjugate paths into one another via matrices over
the profinite integers. We define them by this characterization, using
dummy values in the bad case so the definitions have no dependency on proofs.
All the results are genuine under `ProGalois` (an assembly node).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Set Function Filter Topology
open Series Matrix

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]

namespace PathBasis

variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)

variable {x y x' y'} [ProGalois] [SmoothCurve k A]

variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm

variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dite_eq_left e]
  exact e.exists.choose_spec.unique h

theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl

theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy

theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]

theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))

theorem mod_galMatrix_proBetti (m : ℕ) [NeZero m]
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h

@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))

theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))

theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]

end PathBasis
end

/-! ## Absolute Galois action for rational endpoints -/

namespace PathBasis

variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]

local notation "ι₀" => algebraMap K ℂ

variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)

variable [ProGalois] [NumberField K] [SmoothCurve K A]

theorem gal_apply (τ : GK K) {σ : Gal(ℂ/ℚ)} (h : galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend ι₀) (y.extend ι₀) (x.extend ι₀) (y.extend ι₀) σ := by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M := b.galMatrix n b (x.extend ι₀) (y.extend ι₀) (x.extend ι₀) (y.extend ι₀)
    have hr (g : GK K) : galRes (liftGQ g) ∈ GK K := by rw [galRes_liftGQ]; exact g.property
    have e (g : GK K) (σ : Gal(ℂ/ℚ)) (h : galRes σ = g) : M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_), e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Route
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multi-embedding route

Common setup for arcs physically realized by paths on the curve.
We specify frames at a number of complex embeddings, and a compatibility
of this setup with transition data.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix KaehlerDifferential

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}

namespace Family

variable (F : Family A α V) [Finite α] [DecidableEq α]

variable {F} {t : Transition (Word α n)} (R : F.Route t)

namespace Route

include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ, t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite := by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ, h, rfl | rfl⟩
  · exact .inl ⟨_, (R.src h).period.symm⟩
  · exact .inr ⟨_, (R.dst h).period.symm⟩

end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_Cyclic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Unit vector in truncated path coordinates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix Curves.Series

variable (α : Type) [Finite α] [DecidableEq α]

omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n : ℕ) (R : Type) [CommRing R] :
    (fun i => (nilVec α n i : R)) = (1 : TWords R α n).coeff := by
  ext i
  simp [nilVec]

namespace Family

variable {α} {k V : Type} [Field k] {L : Line k} {A : Cover L}
variable (F : Family A α V) (n : ℕ) (v : V)

lemma span (x y : A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q : πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤ := by
  simp only [transport, PathBasis.transportGL_same, nilVec, leftMatrix_mulVec, mul_one]
  exact (F.b v).span_betti_coeff ..

lemma o_fixed [ProGalois] (v' : V) (τ : GQ)
    (h : ∀ r, liftGQ τ (F.ι v r) = F.ι v' r) (m : ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i : ZMod m)) =
      fun i => (nilVec α n i : ZMod m) := by
  rw [nilVec_cast, o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))

lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i : ℂ)) =
      fun i => (nilVec α n i : ℂ) := by
  rw [nilVec_cast, p]
  let : IsAnalyticCurve (A.Pt (F.ι v)) := analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))

end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary Taylor series on étale covers of punctured lines

* `A.taylor p : A.Pt ...` is the ring hom giving the series at a point
  (with respect to the pulled-back coordinate, parameter positive).
* `A.jets a l` gives jets on all sheets at `a`, truncation length `l`.
* `A.hasse n` is the corresponding Hasse derivative on `A`.
* `A.δ` is derivative w.r.t. the coordinate.
* `A.ω` identifies `A` with its Kähler differentials over the base field.

No characteristic assumption needed here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}

attribute [local instance] etale_poly

section Hasse

/-- Naturality with simultaneous change of cover and of base field. -/
theorem hasse_naturality {k' : Type} [Field k'] {L' : Line k'} (B : Cover L')
    (σ : k →+* k') (f : A →+* B)
    (hk : ∀ c, f (algebraMap k A c) = algebraMap k' B (σ c)) (ht : f A.t = B.t)
    (n : ℕ) (x : A) : B.hasse n (f x) = f (A.hasse n x) := by
  let p : A.Pt ((algebraMap k' B).comp σ) := ⟨f, hk⟩
  have : A.taylor p x = B.τ (f x) := by
    apply taylor_eq _ _ (B.τ.toRingHom.comp f) _ _ _ x
    · simp [hk]
    · simp [z, p, ht]
    · simp [p]
  rw [← coeff_τ, ← this, coeff_taylor]; rfl

end Hasse

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Lcm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

namespace denom

variable {m k n l : ℕ}

theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _

@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'

theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]

theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]

theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr

theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_FormalHeight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear height growth for formal series & holonomies

`LinearJetHeight` means the joint affine height of coefficients through degree n
is O(n+1). The condition is preserved by arithmetic, and also by integration
(lcm estimate). We apply it to formal holonomy series, both directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PowerSeries Real Emb

variable {K : Type*} [Field K] [CharZero K]

namespace LinearJetHeight

variable {f g : K⟦X⟧}

lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]

variable [Algebra.IsAlgebraic ℚ K]

lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)

end LinearJetHeight

variable [Algebra.IsAlgebraic ℚ K]

lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ Real.exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ Real.exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Curves

open Arith PowerSeries

/-- Lift word series lying in a subring; apply for inverting a normalized frame. -/
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by ext l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property

namespace FormalHol

variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}

lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem

lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l

end FormalHol

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Change
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series under base extension
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change

variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)

@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a

@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a

section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}

theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]

end

variable {R : Type} [CommRing R] {ι' : k' →+* R}

@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _

theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp

end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Cover_FrameDefs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sections on a finite cover

`A.reg` is the normalization over the affine line, `A.W n` the corresponding
global sections with pole bound n at infinity (using power-series points).
A frame is an `L.R`-basis giving a splitting: sections are uniquely polynomial
combinations with known degree bounds.
We use these notions in characteristic zero, so that tame Puiseux expansions suffice.
`Frame.regBasis` is the corresponding basis over the polynomial ring and
`Frame.WBasis` a monomial basis of `A.W n`. Their coordinates extract from
`Frame.coordPoly`. Existence of frames will be proved separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha

end Line

namespace Cover

variable {L : Line k} (A : Cover L)

open HahnSeries
open scoped LaurentSeries

variable {A} {m n : ℤ} {a b : A}

variable (A)

variable {A}

variable (A)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

variable (n)

variable {κ : Type}

variable {n}

include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1

end Frame
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MumfordTate_Laurent_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance instIsScalarTowerPolynomial_solutions [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

end Algebra

/-! ## Lower bounds on the order -/

/-! ## Coefficient maps -/

/-! ## Expansion `X ↦ X^e` -/

/-! ## Rescaling `X ↦ u * X` -/

end LaurentSeries
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TracePoly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace of sections on a finite cover

Trace on `A` of an integral element is a polynomial (integrality over k[X]).
With a frame, this is immediate from coordinates. Here we record API using that argument.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

include F

theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i

theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)

theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h

variable {R : Type*} [CommRing R] {σ : k →+* R}

theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]

end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Spectral
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sup norm of sections over a disk

The spectral norm is the sup norm over sheet values on the closed disk, omitting
punctures. Basic inequalities here, using regularity (integrality) to ensure boundedness.
Usually the target field is algebraically closed and nontrivially normed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Polynomial
open scoped NNReal

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)

theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..

theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..

private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)


private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)

variable {A ι c r}

theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)

theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩

theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)

section
variable (A ι c r)

@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)

@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

variable {L : Type*} [Field L]

theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)

variable (L) [Algebra A L] [IsFractionRing A L]

theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _

end Fractions

end Gauss

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _

end

variable {Ω : Type*} [NormedField Ω]

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

variable [IsUltrametricDist Ω]

theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)

theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']

omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩

theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx

variable [IsUltrametricDist Ω]

theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩

end IsGauss

theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i

theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX

theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_SpectralKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral and window inequalities: local interface

Spectral norm = maximum modulus over sheets above a disk, omitting punctures.

`Cover.SpectralKit` for characteristic zero, complex and finite places:
* `.complex`, `.finite`: trace test, growth off disk.
* `.diskComplex`, `.diskFinite`: Cauchy estimates and short-window bounds.
* `.gauss`: to test spectral norm it suffices to consider a Gauss fiber.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)

namespace SpectralBounds

variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p

/-- If a disk is contained in the dilation of another by s,
the norm there is at most s^n times the norm on the other for degree n. -/
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)

theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id

end SpectralBounds

open PowerSeries

theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowKit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic window estimates: interface

See `Window` for the local hypotheses and bounds at one center, and `WindowKit`
for how the constants are controlled.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open PowerSeries LaurentSeries Arith Real

variable {L : Line qbar}

theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_JetHeight
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instIsTorsionFreeSubtypeMemValuationSubringIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear height growth for expansions of functions

Qualitative consequence of the more precise window estimates.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Arith PowerSeries Real

/-- With loss b for short jets after clearing, estimate series at another center. -/
theorem Window.series_le {L : Line qbar} {A : Cover L} {a c : qbar}
    {v : Emb qbar} {l : ℝ} (ha : A.Window a v l) (hc : A.Window c v l)
    {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
    {b : ℝ} (h : ∀ j, v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p : A.Fiber (.id _) c) {i m : ℕ} (him : i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ Real.exp ((2 * n + r + 2 + m) * l + b) := by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← exp_add, ← add_mul, ← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith) ha.nonneg) _)

variable [WindowKit]

private theorem jetHeight_id {L : Line qbar} (A : Cover L) (p : A.Pt (.id qbar)) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  let a := A.z p
  let J := A.jets a (n+1) (L.d ^ r • x)
  let g := A.deg.factorial
  have ha : L.d.eval a ≠ 0 := (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩ := WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩ := h g
  specialize h (A := A) (.inr rfl)
  have hC' : 0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ := affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ, fun m => ?_⟩
  have b1 := b.mul (by positivity : 0 ≤ 2 * (n : ℝ) + r + 2 + m)
  have b2 := Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J), mul_right_comm _ (C * _) ((m : ℝ) + 1)]
  gcongr
  · rw [mul_add, mul_one, add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)

/-- Taylor coefficients at an algebraic point have linear joint height growth. -/
theorem taylor_height {k : Type} [Field k] {L : Line k} (A : Cover L)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : k →+* K} (p : A.Pt ι) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  let e := A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ, ← taylor_map,
    ← e.taylor_pt_symm (ι' := .id _) (p.map σ)]
  exact jetHeight_id _ _ _

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_RationalGrowth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instFunLikeCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.instRingHomClassCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.coe_toRingHom _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.comp_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.compare_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.equiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.fiber_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.homeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.id_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.lift_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_L _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_base _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_poly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.map_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofEquiv_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.pt_symm_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_homeo_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.z_pt_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.deg_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.natDegree_charpoly _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_base _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_poly _root_.OAI.NumberTheory.Transcendence.Curves.Line.Change.hom_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Growth bounds over normed fields

Elementary inequalities for use in finite cover estimates. DFT bounding
coefficients by values. Bounding moduli by power sums. Growth of complex
sheet values in terms of distance from punctures.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates

open Polynomial Filter
open scoped Topology

/-! ## Dense values and left limits -/

section

variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]

theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]

theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩

end

/-! ## Fourier bound -/

theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)

theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')

/-- Coefficient bound from values on one circle. -/
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])

theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i

/-- You can exclude finitely many bad centers when bounding values in an open set. -/
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs

/-! ## Spectral radius by traces

If all the power sums tend to zero then 1 can't be among the points:
apply a polynomial in the shift operator to annihilate all points except 1.
-/

section

variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]

theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)

/-- Bound moduli by power sum estimates, allowing an affine-linear prefactor. -/
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i

end

section

variable {K : Type*} [NormedField K]

theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound

/-- Evaluate power sum polynomials of linearly increasing degree.
Pointwise evaluation loses a linear factor, which doesn't affect the conclusion. -/
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring

/-! ## Rational growth -/

/-- Lower bound at distance at least r from all roots. -/
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg

/-- Constant modulus on an ultrametric open disk free of roots. -/
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]

end

end DiskEstimates

namespace Line

open DiskEstimates Polynomial

variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)

theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb

theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring

end Line

open Polynomial

theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))

namespace Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)

theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)

open Filter

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_HolMat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.backward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Continuation.System.forward_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holonomic transport on a finite cover

Basic estimates: polynomial growth along direct edges; entries at algebraic
centers have algebraic Taylor series of linear jet height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Matrix KaehlerDifferential Filter Set
open scoped Topology

variable {k : Type} [Field k] {α : Type*}

namespace Cover

variable {L : Line k} (A : Cover L) {ι : k →+* ℂ}

open Analytic

variable (w : α → Ω[A⁄k]) (n : ℕ) (x : U (L.poles ι)) (a : A.Fiber ι x)

open PowerSeries FormalHol
variable {K K' : Type*} [Field K] [Field K'] {σ : k →+* K}

section

variable [Finite α] [DecidableEq α]

theorem forward_coe (y : U (L.poles ι)) :
    A.forward w n x a y = holMat w n (A.lift (direct x y) a) := by
  rw [forward, toU_coe]

theorem constant_holMatSeries (p : A.Pt σ) :
    GeneralLinearGroup.map (constantCoeff (R := K)) (A.holMatSeries w n p) = 1 := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map constantCoeff = 1
  rw [holMatSeries_val, Series.map_leftMatrix, holSeries, constantCoeff_frame, map_one]

theorem holMatSeries_inv_val (p : A.Pt σ) :
    ((A.holMatSeries w n p)⁻¹).val =
      Series.leftMatrix (Ring.inverse (A.holSeries w n p)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [holMatSeries_val, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_holSeries ..), map_one]

open Arith
variable [WindowKit] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem holMatSeries_height (p : A.Pt σ) (i j) :
    LinearJetHeight ((A.holMatSeries w n p).val i j) := by
  rw [holMatSeries_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem

theorem holMatSeries_inv_height (p : A.Pt σ) (i j) :
    LinearJetHeight (((A.holMatSeries w n p)⁻¹).val i j) := by
  rw [holMatSeries_inv_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height_inv (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem

end

/-! ## Growth -/

open Kernel

theorem exists_core_growth (ι : k →+* ℂ) (v : A) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ p : A.Pt ι, InCore (2*R) (A.proj ι p) → ‖p v‖ ≤ R^N := by
  obtain ⟨C, n, hC, h⟩ := A.exists_growth_bound ι v
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+2*n, fun R hR p hp => (h (2*R) (by linarith) p hp.norm_le
    (fun _ => hp.le_dist)).trans ?_⟩
  rw [pow_add, pow_mul]
  gcongr
  · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) hR m)
  · nlinarith

theorem directHol_growth (ι : k →+* ℂ) (l : List α) (hl : l.length ≤ n) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ a : A.Fiber ι x, ∀ t ∈ segment ℝ (x : ℂ) y,
        ‖A.directHol w n x a t l‖ ≤ R^N := by
  induction l with
  | nil =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ => by simp [directHol_nil]⟩
  | cons i l ih =>
    obtain ⟨m, hm⟩ := A.exists_core_growth ι (A.ω.symm (w i))
    obtain ⟨k, hk⟩ := ih (le_of_lt hl)
    refine ⟨m+k+3, fun R hR x y e a t ht => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    have c := convex_segment (𝕜 := ℝ) (x : ℂ) y
    have hx := left_mem_segment ℝ (x : ℂ) y
    have core (s : ℂ) (hs : s ∈ segment ℝ (x : ℂ) y) :
        InCore (2*R) (A.proj ι (A.directSection x a s)) := by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection a (e.segment_subset hs)]
    have ht' : ‖t‖ ≤ 2*R := by
      simpa only [show (A.proj ι (A.directSection x a t) : ℂ) = t from
        A.z_directSection a (e.segment_subset ht)] using (core t ht).norm_le
    have ht'' : ‖t - x.val‖ ≤ R^3 :=
      (norm_sub_le ..).trans (by
        have : 2^2 ≤ R^2 := by gcongr
        nlinarith [e.source.norm_le])
    rw [pow_add, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht'' (by positivity))
    rw [← sub_zero (A.directHol w n x a t (i::l)),
      ← show A.directHol w n x a x (i::l) = 0 by simp [directHol_self]]
    refine c.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => A.directHol w n x a s (i::l))
      (fun s hs => (A.directHol_deriv w n x a
        ((c.segment_subset hx hs).trans e.segment_subset) i hl).hasDerivWithinAt) ?_ hx ht
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hm R hR _ (core s hs)) (hk R hR x y e a s hs)
      (norm_nonneg _) (by positivity)

theorem holMat_growth [Finite α] [DecidableEq α] (ι : k →+* ℂ) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ (a : A.Fiber ι x) i j,
        ‖(holMat w n (A.lift (direct x y) a)).val i j‖ ≤ R^N := by
  choose N h using fun l : Word α n => A.directHol_growth w n ι l.val l.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun R hR x y e a i j => ?_⟩
  rw [← forward_coe, forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    have hl : l.length ≤ n := le_trans (by rw [←he, List.length_append]; omega)
      (show i.val.length ≤ n from i.2)
    exact (h ⟨l, hl⟩ R hR x y e a y (right_mem_segment ..)).trans
      (pow_le_pow_right₀ (by linarith) (hM (mem_range_self _)))
  · rw [Series.leftMatrix_eq_of_non_suffix _ he, norm_zero]
    positivity

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_RouteHol
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport and holomorphic endpoint series on a route
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Curves Matrix Arith Groups

namespace Arc

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Light.inv {t : Transition ι} {c : ℕ} {h : Hol ι}
    (hh : Light t c h) : Light t c h⁻¹ where
  upper := hh.upper.left_inverse (Units.inv_mul h)
  constant := by rw [map_inv, hh.constant, inv_one]
  inField v j := by rw [glEntries_inv]; exact hh.inField ..
  height N := by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩, rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_, i), rfl⟩

end

variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}

open Curves.Series

namespace Family

variable (F : Family A α V)

variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)

@[simp] lemma transport_symm (n) : F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..

namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}

variable (z : Sol (RingHom.id k) A)

lemma hol_inField (v) (l : ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K := by
  have : R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this, glEntries_map, Function.comp_apply, PowerSeries.coeff_map]
  exact R.ρ_mem _

lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c : ℕ in Filter.atTop, Light t c (R.hol z) := by
  obtain ⟨C,hC,h⟩ := LinearJetHeight.family (F := glEntries (R.hol z)) (by
    rintro ⟨_ | _, i, j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc : C ≤ (c : ℝ))
  refine ⟨?_, A.constant_holMatSeries .., R.hol_inField z, ?_⟩
  · rw [R.grade, hol, A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries, FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))

end Route

end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Sheets
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

namespace FrameSheet

variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)

include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)) := by
  have hz := (A.eval_isUnit (a.extend ι)).ne_zero
  have h := Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card, s.E.card_fiber hz,
    Nat.card_eq_fintype_card, A.card_fiber hz] at h
  exact h

end FrameSheet
end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_RouteLabels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tags on the route and their Galois compatibility
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}

variable (g : GK t.K)

lemma spotsPerm_apply (z q b) : (R.spotsPerm s g z q).val b = (g : GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..

lemma tag_gk {z e} (he : F.Reads R.high (R.low g) g z e) (u b) :
    (g : GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b := by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer kernels with controlled Taylor coefficients

The `Transfer` structure packages two families of regular functions on the open curve
which give mutually dual bases at every ordinary point. The kernel identifies the space
on a fiber with the constant space based on a **slot** fiber, at one fixed ordinary
value. We build transfers with controlled *kernel* (not necessarily controlled bases).

This file: definitions, properties, and the statements to be proved.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k}
open PowerSeries Arith Filter
open scoped Classical Topology

namespace Transfer

variable {A : Cover L} (T : A.Transfer)

theorem coeff_mem (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ)
    (b : Bool) (p : A.Pt ρ) (hp : A.z p ∈ Z) (q : A.Fiber ρ (ρ a))
    (i : ℕ) (hi : i ≤ m) :
    coeff i (T.series b p q.val) ∈ Set.range (T.coeffs ρ a Z m) :=
  ⟨(⟨⟨_,hp⟩, ⟨p,rfl⟩⟩, q, b, ⟨i, Nat.lt_succ_iff.mpr hi⟩), rfl⟩


end Transfer

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_TransferChart
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate charts from transfer kernels

Coordinates for fibers in terms of slots in a fixed fiber. We also
give a rescaled transfer estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)

variable {k : Type} [Field k] {L : Line k} {A : Cover L}

lemma HasTransfer.eventually_bound [NumberField k] {Q : Prop} (h : HasTransfer Q)
    (L : Line k) (ρ : k →+* qbar) (a : k) (ha : L.d.eval a ≠ 0)
    (Z : Finset qbar) (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B : Cover L}, A.SplitBy B → B.Regular → A.deg + B.deg + 2 ≤ n^d →
        ∃ (T : A.Transfer) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧ T.Bound ρ a Z n C H := by
  obtain ⟨c, _, h'⟩ := h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩ := h' hs hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg' : (A.deg : ℝ) + B.deg + 2 ≤ (n : ℝ)^d := by exact_mod_cast hg
  refine ⟨T, H, hH, fun q => (hQ q).trans ?_, ⟨fun m => (ht.height m).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow, ← mul_assoc, mul_comm _ (d:ℝ), ← mul_assoc]
    have := Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property, ← dist_eq_norm, Real.exp_neg, ← one_div]
      exact hx.le_dist hz
    · gcongr

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_RouteScene
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instIsAnalyticCurveElemComplexPoleDomainOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic slot and embedding scenes on the route

Take the modular frame cover and a transfer kernel. Slots are the
spots at the source-coordinate fiber. At each embedding of interest
we have a terrain on this slot, using the transfer kernel for coordinates
and lifting and transporting along paths. We verify all the gauges,
match with the tags to produce the scene for the given path.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc.Family

open Curves Matrix Cover

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)

lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)

namespace Route

variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}


lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero

variable (T : s.E.Transfer) {C H : ℝ}

lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs

lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩

end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arc_RouteAvailable
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routes delivering arc availability

Given a transition realizable in the multi-embedding format, we can trace
its paths using weak approximation. Invoke the transfer theorem for the
sheet cover to obtain preparation, then the continuation theorem.
-/

section

namespace OAI.NumberTheory.Transcendence.Arc.Family.Route

open Curves Cover Continuation Kernel Filter

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n : ℕ}
variable {F : Family A α V} {t : Transition (Word α n)} (R : F.Route t) {Q : Prop}

include R in
private lemma split_bound :
    ∃ d : ℕ, ∀ m : ℕ, [NeZero m] → 2 ≤ m → ∀ s : A.FrameSheet F.a α n m,
      ∃ B : Cover L, s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d := by
  let l := Fintype.card (Word α n)
  let e := Nat.card (Word α n) ^ 2 * A.deg
  have h : PowBound (fun x => (A.deg : ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) := by fun_prop
  obtain ⟨d, hd⟩ := h.bound.exists
  refine ⟨d, fun m _ hm s => ?_⟩
  obtain ⟨B, hr, hs, hB⟩ := s.split
  have hE : s.E.deg ≤ A.deg * m ^ (l*l) := by
    rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B, hs, hr, le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)

variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]

include R

theorem prepared (hT : HasTransfer Q) : Prepared t Q := by
  have ha (z v) : F.σ v (F.f (A.z z)) = (F.mark v z : ℂ) := F.restrict ..
  obtain ⟨B, hB, hg, trace⟩ := ((eventually_ge_atTop (100 : ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩ := R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods, B, hB, fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩ := (trace δ hδ).exists
  refine ⟨l, fun i => R.r (w i), C, _, _, fun i => R.mem _, ?_, hC, hx, hy.inv, ?_⟩
  · simp only [w₀, w₁, R.delta]
  intro m _ hm
  obtain ⟨s⟩ := FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_, hs, hr, hb⟩ := hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩ := hT' (by omega : 1 ≤ m) hs hr hb
  refine ⟨_, H, hH, hQ, R.slot_controlled s T (Nat.cast_le.mpr hA) ht, fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩ := hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩

theorem available (hT : HasTransfer Q) (hc : ContinuationClaim) : Available t Q :=
  Prepared.available hc (R.prepared hT)

end OAI.NumberTheory.Transcendence.Arc.Family.Route
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_AlgHeight_Int
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.affineHeight_zero _root_.OAI.NumberTheory.Transcendence.Arith.height_inv _root_.OAI.NumberTheory.Transcendence.Arith.height_zero _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine height of integer entries
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Arith

open Real NumberField

variable {ι : Type*}

private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]

variable (K : Type*) [Field K] [CharZero K]

private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _

theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]

theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]

theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)

theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Gauge_AbsoluteLaws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauge system laws and heights over algebraic extensions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct


variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}

instance instLawsEmb : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_RCost_TraceSplit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pullFiber_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace-polynomial identities over split fibers
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp

end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_FiberField
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.instCoeFunForallCarrier _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.expand_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.map_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Branch.rescale_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.WMap_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.branch_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.frame_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.kBasis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ofFactor_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.regHom_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.coe_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.ofBasis_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_toBasis _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.reindex_wt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Frame.repr_self _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.chi_zero_index _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_taylor _root_.OAI.NumberTheory.Transcendence.Curves.Cover.constantCoeff_τ _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.hasse_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectralAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_neg _root_.OAI.NumberTheory.Transcendence.Curves.Cover.spectral_zero _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_ofEq _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.taylor_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.δ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.τ_t _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_symm_D _root_.OAI.NumberTheory.Transcendence.Curves.Cover.ω_δ _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.Line.algebraMap_mem_Bdd _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.poly_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field of the fiber

Consider the field generated by all values of fiber points, inside an
algebraically closed field extension of a field containing the base point.
In characteristic zero this field is finite Galois. If a regular trivializer
is given, the degree of the field divides the trivializer degree; without
one, we can use the factorial of the cover degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]

variable {A ι x E}

variable {E' : Type} [Field E'] [Algebra K E']

variable (A ι x)

theorem bijective_pushFiberOver [IsAlgClosed E] (σ : E →ₐ[K] E') :
    Function.Bijective (pushFiberOver σ : A.FiberOver ι x E → _) := by
  have h : σ.toRingHom.comp ((algebraMap K E).comp ι) = (algebraMap K E').comp ι :=
    DFunLike.ext _ _ fun _ => σ.commutes _
  let e := A.mapFiberOf σ.toRingHom h (σ.commutes x)
  have he : ∀ p, pushFiberOver σ p = e p := fun _ =>
    Subtype.ext (Sol.ext fun _ => (A.mapFiberOf_apply ..).symm)
  rw [funext he]
  exact e.bijective

theorem map_fiberField_le (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ ≤ A.fiberField ι x E' := by
  rw [IntermediateField.map_le_iff_le_comap, fiberField_le_iff]
  exact fun p a => mem_fiberField (pushFiberOver σ p) a

theorem map_fiberField [IsAlgClosed E] (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ = A.fiberField ι x E' := by
  refine (A.map_fiberField_le ι x σ).antisymm ?_
  rw [fiberField_le_iff]
  intro p a
  obtain ⟨p, rfl⟩ := (A.bijective_pushFiberOver ι x σ).2 p
  exact ⟨_, mem_fiberField p a, rfl⟩

variable (E)

instance normal_fiberField [IsAlgClosed E] : Normal K (A.fiberField ι x E) := by
  let σ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have h : Normal K (A.fiberField ι x (AlgebraicClosure K)) :=
    IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.map_fiberField_le ι x _
  rw [← A.map_fiberField ι x σ]
  exact Normal.of_algEquiv ((A.fiberField ι x (AlgebraicClosure K)).equivMap σ)

instance isGalois_fiberField [IsAlgClosed E] [CharZero K] :
    IsGalois K (A.fiberField ι x E) := by
  exact .mk

section Action

local notation "M" => A.fiberField ι x E
variable {A ι x E}

variable (A ι x E)

variable {A ι x E}

variable (A ι x E)

theorem fiberPerm_injective : Function.Injective (A.fiberPerm ι x E) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨p, a, rfl⟩
  exact Subtype.ext <| congrArg (fun π : Equiv.Perm (A.FiberOver ι x E) => (π p).val a) h

instance finiteDimensional_fiberField [IsAlgClosed E] [CharZero K] :
    FiniteDimensional K M := by
  have : Finite (M ≃ₐ[K] M) := Finite.of_injective _ (A.fiberPerm_injective ι x E)
  exact IsGalois.finiteDimensional_of_finite ..

end Action

theorem finrank_fiberField_dvd_factorial [IsAlgClosed E] [CharZero K] :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg.factorial := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective _ (A.fiberPerm_injective ι x E)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (A.card_fiber_le ..)

theorem card_fiberOver [IsAlgClosed E] (hx : L.d.eval₂ ι x ≠ 0) :
    Fintype.card (A.FiberOver ι x E) = A.deg :=
  A.card_fiber (by rw [← Polynomial.hom_eval₂]; simpa using hx)

private theorem dvd_of_free (G X : Type*) [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g g' : G, g • x = g' • x → g = g') :
    Nat.card G ∣ Nat.card X := by
  let s := MulAction.orbitRel G X
  let f : G × Quotient s → X := fun (g, q) => g • q.out
  have hf (g : G) (q : Quotient s) : Quotient.mk s (f (g, q)) = q :=
    Eq.trans (Quotient.sound (show s (f (g, q)) q.out from ⟨g, rfl⟩)) (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ e
      have hq : q = q' := (hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
      subst q'
      exact Prod.ext (h _ _ _ e) rfl
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact ⟨(g, Quotient.mk s x), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  exact dvd_mul_right _ _

variable {A} {T : Cover L}

theorem fiberPerm_pull
    (f : A →ₐ[L.R] A)
    (σ : A.fiberField ι x E ≃ₐ[K] A.fiberField ι x E) (p : A.FiberOver ι x E) :
    A.fiberPerm ι x E σ (pullFiber f p) =
      pullFiber f (A.fiberPerm ι x E σ p) :=
  rfl

variable [IsAlgClosed E]

theorem Regular.finrank_fiberField_dvd [CharZero K]
    (h : A.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg := by
  rw [← IsGalois.card_aut_eq_finrank, ← A.card_fiberOver ι x E hx, ← Nat.card_eq_fintype_card]
  let := A.fiberAction ι x E
  refine dvd_of_free _ _ ?_
  intro p σ τ he
  change A.fiberPerm ι x E σ p = A.fiberPerm ι x E τ p at he
  apply A.fiberPerm_injective
  apply Equiv.ext
  intro q
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨i, rfl⟩ := (hf p).2 q
  rw [fiberPerm_pull, fiberPerm_pull, he]

variable {ι x E}

theorem SplitBy.fiberField_le_adjoin
    (hs : A.SplitBy T) (p : T.FiberOver ι x E) :
    A.fiberField ι x E ≤ IntermediateField.adjoin K (Set.range p.val) := by
  rw [fiberField_le_iff]
  intro q a
  obtain ⟨f, hf⟩ := hs
  obtain ⟨i, rfl⟩ := (hf p).2 q
  exact IntermediateField.subset_adjoin K _ ⟨f i a, rfl⟩

theorem Regular.fiberField_eq
    (h : A.Regular) (p : A.FiberOver ι x E) :
    A.fiberField ι x E = IntermediateField.adjoin K (Set.range p.val) := by
  refine (h.1.fiberField_le_adjoin p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_fiberField p a

variable (ι x E)

theorem SplitBy.fiberField_le
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    A.fiberField ι x E ≤ T.fiberField ι x E := by
  have hp : Nonempty (T.FiberOver ι x E) := by
    rw [← Fintype.card_pos_iff, T.card_fiberOver ι x E hx]
    exact Nat.pos_of_ne_zero hT.2
  obtain ⟨p⟩ := hp
  rw [hT.fiberField_eq p]
  exact hs.fiberField_le_adjoin p

theorem SplitBy.finrank_fiberField_dvd [CharZero K]
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ T.deg :=
  (IntermediateField.finrank_dvd_of_le_right (hs.fiberField_le ι x E hT hx)).trans
    (hT.finrank_fiberField_dvd ι x E hx)

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_Growth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiberOf_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.mapFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiber_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral norms and power sums

This file proves spectral growth and the trace test, as well as the Gauss criterion
and a bound for puncture leading coefficients. For growth, the trace of x^m is a
polynomial of degree at most n*m. Its coefficients are bounded by the value bounds
on a disk. Evaluating farther away gives power sum bounds. Taking all m is important:
we can ignore losses linear in m to get sharp bounds on the individual values.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open DiskEstimates
open Polynomial hiding taylor

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}

namespace Growth

variable {x : A}

theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h

variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}

theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)

theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]

variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs

theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m

theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h

end Growth

theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)

variable {Ω : Type} [NontriviallyNormedField Ω]

theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)

section Leading

open LaurentSeries

variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}

omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa

theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]

theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb

end Leading

/-! ## Gauss points of disks -/

section

variable {E : Type} [NormedField E]

namespace ReadsDisk

variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}

omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]

omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]

omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m

theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM

omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]

end ReadsDisk

omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

/-- In a smaller closed disk inside an ordinary open disk, also for nonregular x. -/
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]

theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM

end

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Orthogonal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Orthogonal bases

Ultrametric Gram–Schmidt in finite dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module

variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

private theorem extend_one {P : Submodule K V} (ht : P ≠ ⊤) (hc : IsClosed (P : Set V))
    (c : ℝ) (hc₁ : 1 ≤ c) (hd : c = 1 → DiscreteValues P) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ P, ∀ a : K,
      max ‖a • y‖ ‖z‖ ≤ c * ‖a • y + z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ P := by
    by_contra! h
    exact ht (top_unique fun x _ => h x)
  let d := Metric.infDist x (P : Set V)
  have hne : (P : Set V).Nonempty := ⟨_, P.zero_mem⟩
  have hpos : 0 < d := (Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq]; exact hx)
  obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, dist x w ≤ c * d := by
    rcases hc₁.eq_or_lt with rfl | h
    · obtain ⟨r, hr, hr'⟩ := hd rfl d hpos
      obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp hr
      refine ⟨w, hwP, ?_⟩
      rw [one_mul]
      by_contra! h
      obtain ⟨u, huP, hu⟩ := (Metric.infDist_lt_iff hne).mp h
      have hw' : dist u w < r :=
        (IsUltrametricDist.dist_triangle_max u x w).trans_lt
          (max_lt (by rw [dist_comm]; exact hu.trans hw) hw)
      have hs : dist u w ≤ d := by
        rw [dist_eq_norm] at hw' ⊢
        exact hr' ⟨_, P.sub_mem huP hwP⟩ hw'
      exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
        (max_lt hu (hs.trans_lt h)))
    · obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < c * d from lt_mul_of_one_lt_left hpos h)
      exact ⟨_, hwP, hw.le⟩
  refine ⟨x - w, sub_ne_zero.mpr (by rintro rfl; contradiction), ?_⟩
  intro z hz a
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hb : ‖a • (x - w)‖ ≤ c * ‖a • (x - w) + z‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, norm_zero]; exact mul_nonneg hc₀ (norm_nonneg _)
    rw [norm_smul, ← dist_eq_norm, show a • (x - w) + z = a • (x - (w - a⁻¹ • z)) by
         rw [← sub_add, smul_add, smul_inv_smul₀ ha],
        norm_smul, mul_left_comm c, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem (show _ ∈ (P : Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
      (norm_nonneg _)
  refine max_le hb ?_
  have h := IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w) + z)
  rw [neg_add_cancel_left, norm_neg] at h
  exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))


variable {ι : Type*} [Fintype ι]

variable {e : ι → V} {c : ℝ}

omit [IsUltrametricDist V] in
theorem IsFrame.linearIndependent (h : IsFrame K e c) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  simpa [ha, h.1] using h.2 a i

theorem IsFrame.discrete (h : IsFrame K e 1) (hd : DiscreteValues K) :
    DiscreteValues (Submodule.span K (Set.range e)) := by
  intro d hp
  have he i : 0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
  choose r hr hr' using fun i => hd _ (div_pos hp (he i))
  obtain ⟨y, hy, hy'⟩ : ∃ y > d, ∀ i, y ≤ r i * ‖e i‖ := by
    cases isEmpty_or_nonempty ι
    · exact ⟨d + 1, lt_add_one d, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => r i * ‖e i‖
      exact ⟨_, (div_lt_iff₀ (he i)).mp (hr i), hi⟩
  refine ⟨_, hy, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  change ‖∑ i, a i • e i‖ < y → ‖∑ i, a i • e i‖ ≤ d
  intro hx'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  have hbound := h.2 a i
  rw [norm_smul, one_mul] at hbound
  rw [norm_smul, ← le_div_iff₀ (he i)]
  apply hr'
  apply lt_of_mul_lt_mul_right _ (he i).le
  exact hbound.trans_lt (hx'.trans_le (hy' i))

theorem exists_frame [CompleteSpace K] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ finrank K V)
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) :
    ∃ e : Fin n → V, IsFrame K e c := by
  induction n generalizing c with
  | zero => exact ⟨0, isEmptyElim, fun _ => isEmptyElim⟩
  | succ n ih =>
    have hroot := Real.one_le_sqrt.mpr hc
    have hmul := Real.mul_self_sqrt (zero_le_one.trans hc)
    have hd' : √c = 1 → DiscreteValues K :=
      fun h => hd (by rw [← hmul, h, one_mul])
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn) hroot hd'
    let P := Submodule.span K (Set.range e)
    have ht : P ≠ ⊤ := by
      have : finrank K P = n := (finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
      intro h
      rw [h, finrank_top] at this
      omega
    have hdP : √c = 1 → DiscreteValues P := by
      intro h
      rw [h] at he
      exact he.discrete (hd' h)
    obtain ⟨y, hy, hy'⟩ := extend_one ht P.closed_of_finiteDimensional _ hroot hdP
    refine ⟨Fin.cons y e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using he.1 i
    · intro a i
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let b := fun j : Fin n => a j.succ
      have hz : (∑ j, b j • e j) ∈ P :=
        (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp (hy' _ hz (a 0))
      rw [← hmul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
      | succ j =>
        rw [Fin.cons_succ]
        exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

variable (K V)

theorem exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc : 1 ≤ c)
    (hd : c = 1 → DiscreteValues K) :
    ∃ e : Basis (Fin (finrank K V)) K V, IsFrame K e c := by
  obtain ⟨e, he⟩ := exists_frame (K := K) (V := V) le_rfl hc hd
  have htop := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
  refine ⟨Basis.mk he.linearIndependent htop.ge, ?_⟩
  rwa [Basis.coe_mk]

variable {K V} {b : Basis ι K V}

omit [IsUltrametricDist V] in
theorem IsFrame.repr_bound (h : IsFrame K b c) (v : V) (i : ι) :
    ‖b.repr v i‖ * ‖b i‖ ≤ c * ‖v‖ := by
  have hv := h.2 (b.repr v) i
  rwa [norm_smul, b.sum_repr] at hv

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_N_Trace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trace gap and base change

A real-valued alternative to the different: least (infimal) norm
of an element with trace one. In finite separable extensions of
complete ultrametric fields it bounds every diagonal projector
after splitting, with equality in orthogonal coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module
open scoped Classical

section Dual

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

theorem repr_eq_trace (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = Algebra.trace K L (b.traceDual i * x) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual] at h
  rw [mul_comm]
  exact h

variable {C : Type*} [Field C] [Algebra K C] [IsAlgClosed C]

theorem traceDual_diagonal (b : Basis ι K L) (τ σ : L →ₐ[K] C) :
    ∑ i, τ (b i) * σ (b.traceDual i) = if σ = τ then 1 else 0 := by
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
    (fun g => (∑ i, τ (b i) * g (b.traceDual i)) - if g = τ then 1 else 0) ?_ σ
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i, τ (b.repr x i • b i) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← map_mul, ← trace_eq_sum_embeddings]
      rw [repr_eq_trace, map_smul, Algebra.smul_def, mul_comm (τ _)]
    _ = _ := by rw [← map_sum, b.sum_repr]; simp

theorem sum_mul_traceDual (b : Basis ι K L) :
    ∑ i, b i * b.traceDual i = 1 := by
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply (show Function.Injective τ from τ.injective)
  simp only [map_sum, map_mul, map_one, traceDual_diagonal, ite_true, if_true]

end Dual

section Gap

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]

private theorem traceGap_bddBelow : BddBelow (norm '' {x | Algebra.trace K L x = 1}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩

theorem traceGap_le {x : L} (hx : Algebra.trace K L x = 1) :
    traceGap K L ≤ ‖x‖ :=
  csInf_le (traceGap_bddBelow K L) ⟨x, hx, rfl⟩

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem le_traceGap {r : ℝ} (h : ∀ x : L, Algebra.trace K L x = 1 → r ≤ ‖x‖) :
    r ≤ traceGap K L := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  refine le_csInf ⟨‖x‖, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem traceGap_nonneg : 0 ≤ traceGap K L :=
  le_traceGap _ _ fun _ _ => norm_nonneg _

end Gap

section Norm

variable (K L : Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]

theorem traceGap_mul_norm_trace_le (x : L) :
    traceGap K L * ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  by_cases e : Algebra.trace K L x = 0
  · simp [e]
  rw [← le_div_iff₀ (norm_pos_iff.mpr e), div_eq_inv_mul, ← norm_inv, ← norm_smul]
  exact traceGap_le _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e])

theorem traceGap_mul_norm_finrank_le_one :
    traceGap K L * ‖(finrank K L : K)‖ ≤ 1 := by
  have h := traceGap_mul_norm_trace_le K L (algebraMap K L 1)
  rwa [Algebra.trace_algebraMap, map_one, norm_one, nsmul_one] at h

variable {K L}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b : Basis ι K L}

theorem IsFrame.mul_traceDual_le {c : ℝ} (h : IsFrame K b c) (hc : 0 < c) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ ≤ c * traceGap K L := by
  rw [← div_le_iff₀' hc]
  apply le_traceGap
  intro x hx
  rw [div_le_iff₀' hc, ← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
  have hy := h.repr_bound (x / b.traceDual i) i
  rwa [repr_eq_trace, mul_div_cancel₀ _ (b.traceDual.ne_zero i), hx, norm_one, one_mul,
    norm_div, ← mul_div_assoc] at hy

variable (K L)

private theorem le_of_slack {a b : ℝ} (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  have he : a ≤ 1 * b := by
    apply ge_of_tendsto (f := fun c => c * b) (x := nhdsWithin (1 : ℝ) (Set.Ioi 1))
    · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin h
  simpa using he

theorem one_le_traceGap [CompleteSpace K] [IsUltrametricDist L] : 1 ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨e, he⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have hc₀ := zero_lt_one.trans hc
  rw [← norm_one (α := L), ← sum_mul_traceDual e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc₀.le (traceGap_nonneg _ _))
  intro i _
  rw [norm_mul]
  exact he.mul_traceDual_le hc₀ i

end Norm

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_UltraLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.IsGauss.coe_evalClosed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative infinitesimal lifting on an ultrametric field

If a formal power-series deformation of identity on the base has contractive
coefficients, its lift to a finite separable extension has controlled coefficients,
with an estimate in terms of the trace gap. This will be applied at a Gauss point.

Proof idea: apply separability to **approximate** derivations, using an almost
orthogonal basis and its trace dual. Vanishing of relative differentials of
the field extension is the special case with zero error. Then bound the
coefficients by induction.

We also construct the bounded Taylor expansion on the complete Gauss field
(`IsGauss.exists_taylor`).
-/

section

namespace OAI.NumberTheory.Transcendence.Ultrametric

open Module PowerSeries

variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_repr_mul_traceDual (b : Basis ι K L) (x : L) (j : ι) :
    ∑ i, (b.repr (x * b i) j) • b.traceDual i = x * b.traceDual j := by
  convert b.traceDual.sum_repr (x * b.traceDual j) using 1
  all_goals try with_reducible_and_instances rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_trace, repr_eq_trace, b.traceDual_traceDual]
  congr 2
  ring

private theorem defect_eq (b : Basis ι K L) (D : L →+ L) (x : L) :
    D x =
      ∑ i, ((D x * b i + x * D (b i) - D (x * b i)) +
        ∑ j, (D ((b.repr (x * b i) j) • b j) - (b.repr (x * b i) j) • D (b j)))
        * b.traceDual i := by
  simp_rw [Finset.sum_sub_distrib, ← map_sum, b.sum_repr,
    ← add_sub_assoc, sub_add_cancel]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_traceDual, mul_one]
  rw [eq_sub_iff_add_eq, add_right_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [smul_mul_assoc, ← mul_smul_comm _ (D (b j)), ← Finset.mul_sum,
    sum_repr_mul_traceDual]
  ring

end

variable [CompleteSpace K] [IsUltrametricDist L]

open Filter Topology

/-- Quantitative unramifiedness: additive D satisfying the product rule approximately,
and small on scalars, is small; loss in the estimate bounded by the gap in the trace. -/
theorem derivation_bound (D : L →+ L) {M : ℝ} (hM : 0 ≤ M)
    (d : ∀ x y, ‖D x * y + x * D y - D (x * y)‖ ≤ M * (‖x‖ * ‖y‖))
    (hd : ∀ a, ‖D (algebraMap K L a)‖ ≤ M * ‖a‖)
    (x : L) :
    ‖D x‖ ≤ M * ‖x‖ * traceGap K L := by
  have s (a : K) (y : L) : ‖D (a • y) - a • D y‖ ≤ M * (‖a‖ * ‖y‖) := by
    simp only [Algebra.smul_def]
    set z := algebraMap K L a
    rw [show _ - z * D y =
        D z * y - (D z * y + z * D y - D (z * y)) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    · simpa only [norm_neg, z, norm_algebraMap'] using d z y

  rw [← one_mul (M * _), ← one_mul (traceGap _ _)]
  refine ge_of_tendsto (show Tendsto (fun c => c * (M * ‖x‖) * (c * traceGap K L))
    (𝓝[>] (1 : ℝ)) (𝓝 _) from
    (continuousWithinAt_id.mul continuousWithinAt_const).mul
      (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨b,hb⟩ := exists_basis K L hc.le (fun e => (hc.ne' e).elim)
  have := traceGap_nonneg K L
  rw [defect_eq b D x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.mul_traceDual_le hc0 i) (by positivity))
  rw [← mul_assoc _ ‖b i‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [mul_assoc, mul_assoc]
    exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => (s ..).trans ?_)
    rw [mul_left_comm c M, mul_assoc, mul_assoc, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.repr_bound _ j) hM


/-- Coefficient bounds for lifting a Hasse-Schmidt derivation. -/
theorem coeff_bound_of_base (f : L →+* L⟦X⟧)
    (hf : ∀ x, constantCoeff (f x) = x)
    (hd : ∀ (n : ℕ) a, ‖coeff n (f (algebraMap K L a))‖ ≤ ‖a‖)
    (n : ℕ) (x : L) :
    ‖coeff n (f x)‖ ≤ ‖x‖ * traceGap K L ^ (2 * n - 1) := by
  have hG := one_le_traceGap K L
  set G := traceGap K L
  have hGp : 0 ≤ G := zero_le_one.trans hG
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, ← mul_assoc, mul_comm ‖x‖]
    let D := (coeff (R := L) n).toAddMonoidHom.comp f.toAddMonoidHom
    refine derivation_bound D (by positivity) ?_
      (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
    intro a b
    change ‖coeff n (f a) * b + a * coeff n (f b) - coeff n (f (a*b))‖ ≤ _
    rw [norm_sub_rev, map_mul]
    have h : coeff n (f a * f b) - (coeff n (f a) * b + a * coeff n (f b)) =
        coeff n ((f a - C a) * (f b - C b)) := by
      simp [mul_sub, sub_mul, coeff_C, hn]
      ring
    rw [h, coeff_mul]
    have hn0 : 0 ≤ G ^ (2*n-2) * (‖a‖ * ‖b‖) := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
    rintro ⟨i,j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    change i + j = n at hij
    by_cases hi : i = 0
    · simpa [hi,hf] using hn0
    by_cases hj : j = 0
    · simpa [hj,hf] using hn0
    simp only [map_sub, coeff_C, hi, hj, ite_false, if_false, sub_zero]
    rw [norm_mul]
    refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add,
      show 2*i-1+(2*j-1) = 2*n-2 by omega, mul_comm]

/-- Weaker but convenient: cost in terms of a multiple g of the degree. -/
theorem lift_norm (t : K →+* K⟦X⟧)
    (ht : ∀ x, constantCoeff (t x) = x)
    (hd : ∀ (n : ℕ) x, ‖coeff n (t x)‖ ≤ ‖x‖)
    {g : ℕ} (hg : finrank K L ∣ g) :
    ∃ f : L →+* L⟦X⟧, (∀ x, constantCoeff (f x) = x) ∧
      (∀ a, f (algebraMap K L a) = map (algebraMap K L) (t a)) ∧
      (∀ (n : ℕ) x, ‖coeff n (f x)‖ * (‖(g : L)‖ ^ 2)^n ≤ ‖x‖) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨f,he,hf⟩ := Curves.Taylor.exists_lift
    ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, ht]; rfl)
  refine ⟨f,hf,he, fun n x => ?_⟩
  have hb := coeff_bound_of_base (K := K) f hf
    (by simpa only [he, RingHom.comp_apply, coeff_map, norm_algebraMap']) n x
  have hG := traceGap_nonneg K L
  have hg' : traceGap K L * ‖(g : L)‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := hg
    rw [Nat.cast_mul, norm_mul, ← mul_assoc]
    have hm : traceGap K L * ‖(finrank K L : L)‖ ≤ 1 := by
      simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
        traceGap_mul_norm_finrank_le_one K L
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      (IsUltrametricDist.norm_natCast_le_one ..)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_traceGap K L) (Nat.sub_le _ _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')

end OAI.NumberTheory.Transcendence.Ultrametric

namespace OAI.NumberTheory.Transcendence.IsGauss

/-! ## Taylor on a completed Gauss field -/

open PowerSeries
open scoped Polynomial

variable {k K : Type*} [Field k] [NormedField K] [IsUltrametricDist K]
  {ι : k →+* K} {z : K}

private theorem taylor_bound (hz : IsGauss ι z) (p : k[X]) (n : ℕ) :
    ‖(Polynomial.taylor z (p.map ι)).coeff n‖ ≤ ‖p.eval₂ ι z‖ := by
  rw [Polynomial.taylor_coeff]
  refine Gauss.norm_eval_le (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
  rw [RingHom.id_apply, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.norm_coeff_le ..)

/-- Estimate a quotient, assuming denominator coefficients bounded by constant modulus. -/
private theorem quot_bound (x y : K⟦X⟧) (hy : constantCoeff y ≠ 0)
    (h : ∀ i, ‖coeff i y‖ ≤ ‖constantCoeff y‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, ‖coeff i (x * y)‖ ≤ M * ‖constantCoeff y‖) (i : ℕ) :
    ‖coeff i x‖ ≤ M := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy), ← norm_mul, ← coeff_mul_C]
    have he : x * C (constantCoeff y) = x * y + x * (C (constantCoeff y) - y) := by ring
    rw [he, map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
    rw [coeff_mul]
    have hb : 0 ≤ M * ‖constantCoeff y‖ := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
    rintro ⟨a,b⟩ hab
    have hn : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h0 : b = 0
    · simpa [h0] using hb
    rw [norm_mul]
    refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
    simpa [coeff_C,h0] using h b

open scoped nonZeroDivisors

private theorem exists_rat (hz : IsGauss ι z) :
    ∃ f : RatFunc k →+* K⟦X⟧,
      (∀ p : k[X], f (algebraMap _ _ p) = (Polynomial.taylor z (p.map ι) : K[X])) ∧
      (∀ a, constantCoeff (f a) = hz.evalRat a) ∧
      (∀ a i, ‖coeff i (f a)‖ ≤ ‖hz.evalRat a‖) := by
  let g := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
  have hg (p : k[X]) : constantCoeff (g p) = p.eval₂ ι z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (Polynomial.taylor z (p.map ι) : K⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  have hu (p : k[X]⁰) : IsUnit (g p) := by
    rw [isUnit_iff_constantCoeff, hg]
    exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
  let f : RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap _ _ p) = g p := IsLocalization.lift_eq _ _
  have he : constantCoeff.comp f = hz.evalRat := by
    apply IsLocalization.ringHom_ext k[X]⁰
    exact RingHom.ext fun p => by simp [hf,hg]
  refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
  have hb (p : k[X]) (i : ℕ) : ‖coeff i (g p)‖ ≤ ‖constantCoeff (g p)‖ := by
    rw [hg]
    change ‖coeff i (Polynomial.taylor z (p.map ι) : K⟦X⟧)‖ ≤ _
    rw [Polynomial.coeff_coe]
    exact taylor_bound hz p i
  obtain ⟨⟨p,q⟩,h⟩ := IsLocalization.surj k[X]⁰ a
  refine quot_bound (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
  rw [← he, RingHom.comp_apply _ f, ← norm_mul, ← map_mul, ← hf q, ← map_mul, h, hf]
  exact hb p i

variable [CompleteSpace K]

open PowerSeries.WithPiTopology

omit [IsUltrametricDist K] in
private theorem extendBounded {σ : k →+* K} (hd : DenseRange σ)
    (f : k →+* K⟦X⟧) (hb : ∀ a i, ‖coeff i (f a)‖ ≤ ‖σ a‖) :
    ∃ g : K →+* K⟦X⟧, Continuous g ∧ ∀ a, g (σ a) = f a := by
  let := NormedField.induced k K σ σ.injective
  have hu := (AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
  have hc : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_iff_coeff_tendsto]
    intro i
    rw [map_zero]
    apply squeeze_zero_norm (fun a => hb a i)
    change Filter.Tendsto (fun a => ‖a‖) _ _
    simpa using (continuous_norm.tendsto (0 : k))
  exact ⟨IsDenseInducing.extendRingHom hu hd hc,
    (uniformContinuous_uniformly_extend hu hd hc).continuous,
    (hu.isDenseInducing hd).extend_eq hc.continuous⟩

/-- Taylor expansion at the Gauss variable in the complete Gauss field,
with all coefficients contractive. -/
theorem exists_taylor (hz : IsGauss ι z) (hd : DenseRange hz.evalRat) :
    ∃ g : K →+* K⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      (∀ n a, ‖coeff n (g a)‖ ≤ ‖a‖) ∧
      (∀ c, g (ι c) = C (ι c)) ∧ g z = C z + X := by
  obtain ⟨f,hp,hf,hb⟩ := exists_rat hz
  obtain ⟨g,hc,hg⟩ := extendBounded hd f hb
  have hp' (p : k[X]) :
      g (p.eval₂ ι z) = (Polynomial.taylor z (p.map ι) : K[X]) := by
    rw [← hz.evalRat_polynomial, hg, hp]
  refine ⟨g,fun a => hd.induction_on a ?_ ?_, fun n a => hd.induction_on a ?_ ?_,
    fun c => by simpa using hp' (Polynomial.C c),
    by simpa [add_comm] using hp' Polynomial.X⟩
  · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
  · intro a
    rw [hg, hf]
  · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
  · intro a
    rw [hg]
    exact hb a n

end OAI.NumberTheory.Transcendence.IsGauss
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Overfield
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of Gauss fields

Some API to get existence of completions and completed algebraic
closures, particularly for the Gauss setup. The constructions via
uniform-space completion and spectral norm parallel Mathlib's
`PadicComplex`.

* `Gauss.exists_completion`, `exists_closure`, `exists_algClosed`,
  `exists_completedGauss`, `exists_isGauss`.
* `Gauss.exists_iso_extension` (dense extension of norm-preserving maps).
* `Gauss.exists_abs_extension` along arbitrary field extensions
  (in characteristic zero).
* `IsGauss`: substitution; closed subfield; values; extension of
  constants to closure; degree over the power-substituted subfield
  (`finrank_pow`).
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Gauss

open Topology UniformSpace

variable {k : Type u} [Field k]

/-- Existence of a completed field. -/
theorem exists_completion (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K), (∀ a, ‖ι a‖ = v a) ∧ DenseRange ι := by
  let := v.toNormedField
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
  let : NontriviallyNormedField (Completion k) :=
    { non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨a, by rwa [Completion.norm_coe]⟩ }
  exact ⟨Completion k, inferInstance, IsUltrametricDist.of_normedAlgebra k,
    inferInstance, algebraMap _ _, Completion.norm_coe, Completion.denseRange_coe⟩

/-- Existence of a completed algebraic closure. -/
theorem exists_closure (K : Type u) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let A := AlgebraicClosure K
  let := spectralNorm.normedField K A
  let := spectralNorm.normedAlgebra K A
  have := IsUltrametricDist.of_normedAlgebra K (L := A)
  have hnt : ∃ a : A, 1 < ‖a‖ := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K A a, by rwa [norm_algebraMap']⟩
  obtain ⟨Ω, n, ult, cp, j, hj, hd⟩ := exists_completion
    (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
  change ∀ a, ‖j a‖ = ‖a‖ at hj
  let := normedAlgebra (j.comp (algebraMap K A))
    (fun a ↦ (hj _).trans (norm_algebraMap' A a))
  let := j.toAlgebra
  have := (RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
  refine ⟨Ω, n, ult, cp, IsAlgClosed.of_denseRange (K := A) hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨a, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
    ({ j with commutes' := fun _ ↦ rfl } : A →ₐ[K] Ω)

theorem exists_algClosed_of_nontrivial [CharZero k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨K, _, _, _, j, hj, _⟩ := exists_completion v hv hnt
  have := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨Ω, n, ult, cp, ac, alg, _⟩ := exists_closure K
  exact ⟨Ω, n, ult, cp, ac, (algebraMap K Ω).comp j,
    fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

theorem gaussAbs_nontrivial (hnt : ∃ a, 1 < v a) : ∃ f, 1 < gaussAbs v hv f := by
  obtain ⟨a, ha⟩ := hnt
  exact ⟨RatFunc.C a, by rwa [gaussAbs_C]⟩

include hv in
/-- Existence of a completed Gauss field. -/
theorem exists_completedGauss (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K) (x : K) (hx : IsGauss ι x),
      (∀ a, ‖ι a‖ = v a) ∧ DenseRange hx.evalRat := by
  obtain ⟨K, n, ult, cp, j, hj, hd⟩ := exists_completion
    (gaussAbs v hv) (nonarch_gaussAbs v hv) (gaussAbs_nontrivial v hv hnt)
  refine ⟨K, n, ult, cp, _, _, IsGauss.of_evalRat v hv j hj,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), ?_⟩
  rwa [IsGauss.evalRat_eq]

open Polynomial in
include hv in
/-- Existence of an absolute value with a prescribed norm at X. -/
theorem exists_rat_abs {r : ℝ} (hr : 0 < r) :
    ∃ w : AbsoluteValue (RatFunc k) ℝ, IsNonarchimedean w ∧
      (∀ a, w (RatFunc.C a) = v a) ∧ w RatFunc.X = r := by
  let := gaussNorm_isAbsoluteValue hv hr
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
  have hg : IsNonarchimedean g := isNonarchimedean_gaussNorm v hv hr.le
  refine ⟨fracAbs g hg (RatFunc k), nonarch_fracAbs g hg (RatFunc k), fun a ↦ ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, fracAbs_algebraMap]
    exact gaussNorm_C v r a
  · rw [← RatFunc.algebraMap_X, fracAbs_algebraMap]
    change gaussNorm v r X = r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial]
    simp

include hv in
/-- Existence of an algebraically closed overfield. -/
theorem exists_algClosed [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨w, hw, he, hx⟩ := exists_rat_abs v hv zero_lt_two
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed_of_nontrivial w hw
    ⟨RatFunc.X, one_lt_two.trans_eq hx.symm⟩
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, fun a ↦ (hj _).trans (he a)⟩

end OAI.NumberTheory.Transcendence.Gauss

namespace OAI.NumberTheory.Transcendence.Gauss

/-! Extension of nonarchimedean absolute values along arbitrary field
extensions. The arbitrary transcendence degree step is by Zorn. -/

variable {L : Type*} [Field L]

private theorem isGraph_range {K : Type*} [Field K] (j : K →+* L)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    IsGraph (Set.range fun x ↦ (j x, v x)) := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  rintro _ _ _ _ ⟨x, h⟩ ⟨y, h'⟩
  cases h; cases h'
  exact ⟨fun e ↦ congrArg v (j.injective e), v.nonneg x, by simp,
    ⟨-x, by simp⟩, ⟨x⁻¹, by simp⟩, ⟨x * y, by simp⟩, _, hv x y, x + y, by simp⟩

private theorem IsGraph.maximal {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ t, s ⊆ t ∧ Maximal IsGraph t := by
  refine zorn_subset_nonempty {t | IsGraph t} ?_ s h
  rintro C hC hch ⟨u, hu⟩
  change ∀ ⦃t⦄, t ∈ C → IsGraph t at hC
  refine ⟨⋃₀ C, ⟨⟨u, hu, (hC hu).zero⟩, ⟨u, hu, (hC hu).one⟩, ?_⟩,
    fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
  rintro x y a b ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
  obtain ⟨t, ht, hrt, hr't⟩ := hch.directedOn r hr r' hr'
  obtain ⟨he, hn, hz, hn', hi, hm, c, hc, hp⟩ := (hC ht).step (hrt hx) (hr't hy)
  exact ⟨he, hn, hz, ⟨t, ht, hn'⟩, ⟨t, ht, hi⟩, ⟨t, ht, hm⟩, c, hc, t, ht, hp⟩

private theorem IsGraph.range {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ (K : Subfield L) (v : AbsoluteValue K ℝ),
      IsNonarchimedean v ∧ s = Set.range (fun x : K ↦ ((x : L), v x)) := by
  let K : Subfield L := {
    carrier := {x | ∃ a, (x, a) ∈ s}
    zero_mem' := ⟨_, h.zero⟩
    one_mem' := ⟨_, h.one⟩
    mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, (h.step hx hy).mul⟩
    neg_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).neg⟩
    inv_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).inv⟩
    add_mem' := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨c, _, hc⟩ := (h.step hx hy).add
      exact ⟨c, hc⟩ }
  choose f hf using show ∀ x : K, ∃ a, ((x : L), a) ∈ s from fun x ↦ x.2
  have st (x y : K) := h.step (hf x) (hf y)
  have he (x : K) {a : ℝ} (ha : ((x : L), a) ∈ s) : f x = a :=
    (h.step (hf x) ha).unique rfl
  have hn (x : K) := (st x x).nonneg
  have hadd : IsNonarchimedean f := by
    intro x y
    obtain ⟨c, hc, hp⟩ := (st x y).add
    rwa [he (x + y) hp]
  let v : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' x y := he _ (st x y).mul
    nonneg' := hn
    eq_zero' x := by simpa using (st x x).zero
    add_le' x y := (hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y)) }
  refine ⟨K, v, hadd, Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
  rintro ⟨x, a⟩ ha
  exact ⟨⟨x, a, ha⟩, Prod.ext rfl (he _ ha)⟩

open Polynomial in
private theorem IsGraph.isAlgebraic (K : Subfield L) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hmax : Maximal IsGraph (Set.range fun x : K ↦ ((x : L), v x))) :
    Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra hx
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let j : RatFunc K →+* L := IsFractionRing.lift hinj
  have he (p : K[X]) : j (algebraMap _ _ p) = aeval x p :=
    IsFractionRing.lift_algebraMap hinj p
  have hs : Set.range (fun y : K ↦ ((y : L), v y)) ⊆
      Set.range (fun f ↦ (j f, gaussAbs v hv f)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨RatFunc.C y, ?_⟩
    dsimp only
    rw [gaussAbs_C, ← RatFunc.algebraMap_C, he, aeval_C]
    rfl
  obtain ⟨y, hy⟩ := hmax.2 (isGraph_range j _ (nonarch_gaussAbs v hv)) hs
    (Set.mem_range_self RatFunc.X)
  have hyx : (y : L) = j RatFunc.X := congrArg Prod.fst hy
  rw [← RatFunc.algebraMap_X, he, aeval_X] at hyx
  exact hx (hyx ▸ isAlgebraic_algebraMap y)

/-- Extend a nonarchimedean absolute value along an arbitrary field
extension (in characteristic zero). -/
theorem exists_abs_extension {R : Type*} [CommRing R] (i : R →+* L)
    (hi : Function.Injective i) (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    [CharZero L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (i a) = v a := by
  have : IsDomain R := hi.isDomain i
  let F := FractionRing R
  obtain ⟨s, hs, hmax⟩ := (isGraph_range (IsFractionRing.lift hi) _ (nonarch_fracAbs v hv F)).maximal
  obtain ⟨K, u, hu, rfl⟩ := hmax.1.range
  have := IsGraph.isAlgebraic K u hu hmax
  obtain ⟨Ω, _, _, _, _, j, hj⟩ := exists_algClosed u hu
  let := j.toAlgebra
  let J : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨pullAbs J.toRingHom, nonarch_pullAbs, fun a ↦ ?_⟩
  change ‖J (i a)‖ = v a
  obtain ⟨x, hx⟩ := hs (Set.mem_range_self (algebraMap R F a))
  dsimp only at hx
  rw [IsFractionRing.lift_algebraMap, fracAbs_algebraMap] at hx
  obtain ⟨hxa, huv⟩ := Prod.mk.inj hx
  rw [← show algebraMap K L x = i a from hxa, J.commutes]
  exact (hj x).trans huv

end OAI.NumberTheory.Transcendence.Gauss
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Gauss_Laurent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded Laurent series and the Gauss norm

* `LaurentBounded`: a formal Laurent series (in particular, finite
  pole order) has coefficients of bounded size.
* `laurentNorm`: Gauss norm (sup). Multiplicative in the
  nonarchimedean case. We prove the lower bound by using the polynomial
  Gauss norm at radii increasing to 1.
* `IsLaurentGauss`: an embedding of the whole Laurent series field
  realizing this norm on all bounded series.
  `Gauss.exists_laurent`: existence, for ground field of characteristic
  zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries

variable {k : Type u} [Field k]

variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}

namespace Gauss

variable (v) (hv : IsNonarchimedean v)

theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv

end Gauss

variable {Ω : Type*} [NormedField Ω]

theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩

theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]

theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp

theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)

namespace IsLaurentGauss

variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h

theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]

theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]

theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]

theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a

theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]

theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _

end IsLaurentGauss

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_UltraDisk
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPi_symm_eval _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cauchy estimates on ultrametric disks

For ordinary disks of radius R:

1. Prove a priori Taylor bounds by lifting the Taylor series of the completed
   Gauss field to the fiber field. Spectral estimates let us use the resulting
   bounds at the center as well as the Gauss fiber. This gives the bound
   `coeff * (R * ‖g‖²)^i ≤ sup`.
2. At this smaller radius the series have bounded coefficients. Hence we can
   use them to evaluate over the Laurent series Gauss point, and identify
   spectral norm with the supremum of weighted coefficients (for radii in
   the value group).
3. For regular sections of degree n, use spectral growth to absorb the tail,
   so just the first n+1 coefficients at each sheet suffice.
4. Match sheets over this disk by Taylor evaluation.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries

namespace UltraDisk

section

attribute [local instance] etale_poly
open scoped Polynomial

variable {F : Type} [Field F]

attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_C0
attribute [local simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.UltraDisk.rescale_zero
/-- Formal chain rule at a generic point. -/
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]

end

variable {g : ℕ} (hg : A.SplittingBudget g)

section Field

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)

include ht hb hk hy

theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp

include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x

end Field

variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)

open DiskEstimates

include hg hd

include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring

include hR

open scoped LaurentSeries

theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)

theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i

theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))

end UltraDisk

theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_SpectralProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.U_locPathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.U_pathConnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local estimates: complex disk and assembly

For the complex disk we use analytic continuation in the open disk of radius R.
A regular section with poles of order at most n at infinity has
degree-n growth by the spectral inequalities. On the quarter-disk,
the tail beyond n thus contributes at most 1/3 of the norm there.
-/

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Metric Filter PowerSeries
open scoped Topology

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd

private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dite_eq_left w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dite_eq_left hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dite_eq_left hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩

private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')

private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i

private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  · -- tail
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      all_goals try with_reducible_and_instances rfl
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

omit hR hd

theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds

end OAI.NumberTheory.Transcendence.Curves.Cover
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Taylor_WindowProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.transport_symm _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.hasse_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.taylor_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.δ_map _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Transfer.constantCoeff_series _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Wpoly_val _root_.OAI.NumberTheory.Transcendence.Curves.Cover.coe_proj _root_.OAI.NumberTheory.Transcendence.Curves.Cover.directSection_coe _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.lowerFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_refl _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proj_pull _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pushFiberOver_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.push_lowerFiberOver _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.GM.base_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.d_eq _root_.OAI.NumberTheory.Transcendence.Curves.GM.expPath_val _root_.OAI.NumberTheory.Transcendence.Curves.GM.pt_t _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_ne_zero _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.mulPunct_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.shift_apply _root_.OAI.NumberTheory.Transcendence.Curves.RCost.Short.up_apply _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.poleEquiv_symm_t _root_.OAI.NumberTheory.Transcendence.Curves.polePt_t _root_.OAI.NumberTheory.Transcendence.Curves.reflectSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.apply_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Losses in window inequalities

All the comparisons in `Window` have loss of bounded mean when
the splitting degree budget g stays bounded;
as g varies the mean bound grows logarithmically
(and the archimedean losses remain bounded).
We can take loss zero at places separated from bad geometry
and of residue characteristic prime to g.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

open Arith Real

variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}

lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp

namespace Enough

variable (h : Enough L g c v E)
include h

theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg

theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))

theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))

theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))

theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))

open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]

variable {A : Cover L}

theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))

variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs

theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg

omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb

open PowerSeries

omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl

theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))

omit hs

theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg

end Enough

/-! ## Budget construction -/

lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)

theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())

theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))

end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open WindowProof Real

theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg

end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_AGL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

section
variable (x y : ι → R)

lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])

end

section

variable (f : R →+* S) (g : AGL ι R)

lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl

end

lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl

lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_symm_reindex _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path-drive interface

Gate to translate by an integral vector in arbitrary polynomial registers.
This interface unifies the loop/path analytic inputs used by the circuits.

* `Vertex`: a matrix of periods and an integral Galois action.
* `Deck`: auxiliary labels required for accurate arithmetic simulation of
  translations in period coordinates. Includes a frame modulo `n` and local
  lifts of offsets to small tiles.
* `Gate`: transfer estimates from the path construction. Ideal simulation at
  the distinguished embedding; at much higher accuracy, localization into
  tiles with small rank loss. Galois equivariance permits using localized
  simulations at many embeddings.
* `Vertex.Ready`: existence with the scalability we need (the analytic
  proof uses an explicit-precision version of Cauchy matrices). This includes
  uniformity as all the finite parameters vary. As in the circuit methods,
  constants depending on *fixed* paths/vertices are harmless here.

Throughout, matrices act on columns and `P` sends Betti coordinates to de Rham.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]

lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for the drive

* `AGL.block`: direct sums of affine actions.
* `Vertex.block`: direct sums, allowing arbitrary indexing.
* `Representable`: a polynomial with bounded coefficients representing a function;
  how to precompose.
* Dividing a translation into translations on direct summands.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups
open scoped MvPolynomialNorm

/-! ## Direct sums of affine actions -/

namespace Drive

/-! ## Representing polynomials -/

section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial

variable {coord : α → σ → ℂ} {coord' : β → τ → ℂ} {f : α → ℂ}

/-- Precompose with a map given entrywise by 0, 1, or a coordinate. -/
lemma Representable.restrict (hf : Representable coord d f) (g : β → α)
    (hg : ∀ i, (∀ y, coord (g y) i = 0) ∨ (∀ y, coord (g y) i = 1) ∨
      ∃ j, ∀ y, coord (g y) i = coord' y j) :
    Representable coord' d (f ∘ g) := by
  have H (i) : ∃ p : MvPolynomial τ ℤ, p.totalDegree ≤ 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ y, aeval (coord' y) p = coord (g y) i := by
    rcases hg i with h|h|⟨j,h⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨X j, by simp [h]⟩
  choose p hd hn hp using H
  obtain ⟨q,dq,nq,hq⟩ := hf
  exact ⟨bind₁ p q, le_trans (by simpa using totalDegree_bind₁_le hd q) dq,
    (norm_bind₁_le hn q).trans nq, fun y => by simp [aeval_bind₁, hp, hq]⟩

lemma Representable.bound (hf : Representable coord d f) {x : α} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖coord x i‖ ≤ Real.exp b) :
    ‖f x‖ ≤ Real.exp (d * (1 + b)) := by
  obtain ⟨p,hd,hn,hp⟩ := hf
  have hb' := Real.one_le_exp hb
  have hi (z : ℤ) : ‖algebraMap ℤ ℂ z‖ ≤ ‖z‖ := by simp [Int.norm_eq_abs]
  rw [← hp, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact (norm_eval₂Hom_le_pow hi hb' hx p).trans (mul_le_mul hn
    (pow_le_pow_right₀ hb' hd) (by positivity) (by positivity))

lemma Representable.integral (hf : Representable coord d f) {x : α} (z : σ → ℤ)
    (hx : ∀ i, (z i : ℂ) = coord x i) :
    ∃ w : ℤ, (w:ℂ) = f x := by
  obtain ⟨p,_,_,hp⟩ := hf
  refine ⟨aeval z p, ?_⟩
  rw [← hp]
  change (algebraMap ℤ ℂ) ((aeval z) p) = _
  rw [map_aeval, show (fun i => algebraMap ℤ ℂ (z i)) = coord x from funext hx]
  rfl
end

variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)

section
variable {ρ : AGL ι ℂ →* Matrix W W ℂ} {D : ℕ}

lemma smallRep_iff :
    SmallRep D ρ ↔
      (Fintype.card W : ℝ) ≤ Real.exp D ∧
      ∀ i j, Representable AGL.coord D (fun g => ρ g i j) := by
  simp only [Representable, MvPolynomial.norm_eq_sum]
  exact ⟨fun h => ⟨h.card, h.polynomial⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩

lemma SmallRep.bound (h : SmallRep D ρ) {g : AGL ι ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ z, ‖g.coord z‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ g) := fun i j =>
  ((smallRep_iff.mp h).2 i j).bound hb hg

lemma SmallRep.bound_shift (h : SmallRep D ρ) {x : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ (AGL.shift x)) := by
  apply h.bound hb
  intro z
  cases z with
  | offset i => exact hx i
  | offsetInv i => simpa [AGL.offset_inv] using hx i
  | lin i j | linInv i j =>
    by_cases h : i = j
    · simpa [h] using Real.one_le_exp hb
    · simpa [one_apply, h] using Real.exp_nonneg b

lemma SmallRep.integral (h : SmallRep D ρ) (g : AGL ι ℤ) :
    ∃ M : Matrix W W ℤ,
      M.map (Int.castRingHom ℂ) = ρ (AGL.map (Int.castRingHom _) g) := by
  have H (i j) : ∃ z : ℤ, (z:ℂ) = ρ (AGL.map (Int.castRingHom _) g) i j :=
    ((smallRep_iff.mp h).2 i j).integral g.coord
      (fun z => (congrFun (AGL.coord_map (Int.castRingHom ℂ) g) z).symm)
  choose M hM using H
  exact ⟨Matrix.of M, Matrix.ext hM⟩

end

/-! ## Direct sums of vertices -/

/-! ## Splitting a translation -/

end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Engine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.AGL.coe_mapUpper _root_.OAI.NumberTheory.Transcendence.AGL.entry_none _root_.OAI.NumberTheory.Transcendence.AGL.entry_some _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_symm_reindex _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The path-drive engine

Small calculus to compose drive gates, allowing different stations en route.
We charge one fee per atom and per composition; a subroutine of total fee
`l` thus uses at most `l` precision units from the precision reserve.

Conventions: matrices act on columns; parameters in row/column order (in
particular, for two stations `y x`, the direction is from `x` to `y`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Mobile.Layout

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)

variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)

lemma aimed_apply (w : Cmd D) (h' b' j' h b j) :
    aimed ρ y x m w ((h', b'), j') ((h, b), j) =
      if h' = w.2 h ∧ b' = b then ρ (relative y x w.1) j' j else 0 := by
  simp [aimed, routed]

lemma aimed_shift (v : ι → ℤ) :
    aimed ρ (D.terminal V) (D.terminal V) m (D.shift v) = D.ideal V ρ m v := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [aimed_apply]
  rfl

variable {ρ z y x V} {B : ℕ}

omit [DecidableEq J] [Fintype J] in
lemma Covariant.invariant {M : Matrix (D.State m J) (D.State m J) qbar}
    (h : Covariant (D.terminal V) (D.terminal V) M) : D.Invariant M :=
  fun σ h' b' j' k b j => h σ ((h', b'), j') ((k, b), j)

lemma Localized.localizes {M : Matrix (D.State m J) (D.State m J) ℂ}
    (h : Localized ρ (D.terminal V) (D.terminal V) B M) :
    D.Localizes V ρ B M := by
  intro h' b' k b
  obtain ⟨t, ht, h⟩ := h (h', b') (k, b)
  exact ⟨t, ht, fun j' j => congrFun (congrFun h j') j⟩

namespace Engine

variable {H : ℝ} (e : Engine V D ρ p A m H)

lemma atom {w : Cube ι A → Cmd D}
    (M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar)
    (cov : ∀ a, Covariant y x (M a))
    (ht : MatHeight H M)
    (size : ∀ a, MatSmall ((m : ℝ) - 1) (ρ (relative y x (w a).1)))
    (ref : ∀ a, MatSmall (-((p : ℝ) * m))
      ((M a).map qbar.val - aimed ρ y x m (w a)))
    (loc : ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((Fintype.card (D.State m J) : ℝ) / ((p : ℝ) * B))
          (-((p : ℝ) * B * m)) ((M a).map qbar.val) L) :
    e.Run 1 y x w := by
  refine ⟨M, cov, by simpa, ?_, ?_, ?_⟩
  · intro a
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    have h : MatSmall ((m : ℝ) - 1) (aimed ρ y x m (w a)) := by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      rw [aimed_apply]
      split
      · exact size _ _ _
      · rw [norm_zero]; positivity
    have hh := (ref a).add h
    rw [sub_add_cancel, max_eq_right] at hh
    · simpa using hh
    · exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hm)
  · intro a
    exact (ref a).near.mono le_rfl (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))
  · intro a B hb hba ha
    obtain ⟨L, h, h'⟩ := loc a hb hba ha
    exact ⟨L, h, h'.mono (by simp)
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))⟩

variable {e} {l r : ℕ}

lemma gate {k c d : ℕ} (shift : e.Shifts l (fun a => a.1))
    (hp : l + k + 1 ≤ p) (hc : l * H ≤ c * m * Real.log ((n : ℝ) * d * A)) :
    Nonempty (Gate V D ρ k c A d m) := by
  obtain ⟨M, cov, ht, -, ref, loc⟩ := shift
  refine ⟨⟨M, fun a => (cov a).invariant, ht.affineHeight_le.trans hc, ?_, ?_⟩⟩
  · intro a
    rw [← aimed_shift]
    refine (ref a).small.mono ?_
    rw [← neg_mul, ← sub_mul]
    gcongr
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact_mod_cast show l + k ≤ p by omega
  · intro a B hb hba ha
    obtain ⟨L, hL, hL'⟩ := loc a hb hba ha
    have hp0 : (0 : ℝ) < p := by exact_mod_cast e.p_one
    refine ⟨L, hL.localizes, hL'.mono ?_ ?_⟩
    · calc
        _ ≤ (p : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B) := by
          gcongr
          omega
        _ = _ := mul_div_mul_left _ _ hp0.ne'
    · rw [← neg_mul, ← sub_mul]
      gcongr
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      norm_cast
      calc
        l + B ≤ (l + 1) * B := by
          rw [add_mul, one_mul]
          gcongr
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ p * B := by gcongr; omega

end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Turning runs into readiness

Criterion `ready_of_runs`: exhibit runs at bounded fee, for every precision
reserve. Includes basic estimates for scaling.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {n d A c m : ℕ}

lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)

lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc

namespace Scale

variable (s : Scale n d A c m)
include s

lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)

lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)

lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge

/-- Enough size for period bounds with a fixed constant. -/
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr

lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge

lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge

lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)

lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]

end Scale

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}

lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }

lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_AGL_Tile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
local notation "Ω" => MulAction.orbitRel.Quotient G X

variable (h : ∀ x : X, Injective fun g : G => g • x)

theorem freeOrbitEquiv_symm_apply (p : Ω × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl

theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]

end Orbit

namespace AGL
open Matrix

variable {ι α R S : Type*}

section Slot
variable [Preorder α]

variable {b : ι → α}

theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))

end Slot

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

variable {b : ι → α}

theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one

namespace Tiling

variable {V : ℕ} (T : Tiling b V)

omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)

theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]

theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega

theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩

theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)

variable [NeZero V]

theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)

theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2

theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _

theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h

/-- Local equivariance. -/
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl

theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp

theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp

theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha

theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩

end Tiling
end AGL

/-! ## Counting boundary slots -/

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h

protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h

theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)

theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)

protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)

protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)

theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa

theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)

end Rare

namespace AGL.Tiling

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)

theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega

open Matrix

theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']

end AGL.Tiling

/-! ## Bounds including the inverse -/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}

theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _

theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this

theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have hd : 0 < Fintype.card ι := by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h : k = j <;> simp [h, hW]) i
  | offsetInv i =>
    rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i

namespace AGL.Tiling

/-- Turn-key version: the tile entries (including inverse) are bounded by
a power of `A`, and the margin works for `A^C` upper moves with entries ≤ `A^C`,
up to a fraction `A^(-C)` of starting points. -/
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))

end AGL.Tiling

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Deploy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The affine-frame deck

Store full affine frames mod `N`, a multiple of the observable modulus `n`.
Locations are measured with tiles furnished by the unitriangular tiling lemma.
We choose a dyadic family so widths fit simultaneously in the modulus at
all scales, while keeping polynomial bounds.

`Deploy` means we can execute a particular subroutine on such decks with
arbitrary precision reserve, under some scale and tile requirements; for
example, we will deploy path moves this way. If arbitrary translations can
be deployed, the vertex is ready.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine

open Matrix

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}

open AGL.Tiling in
lemma stable_exists (b : ι → ℕ) (p c : ℕ) :
    ∃ r : ℕ, ∀ {n A : ℕ}, 2 ≤ n → 2 ≤ A →
      ∃ N : ℕ, 2 ≤ N ∧ n ∣ N ∧ N ≤ n * A^r ∧
      ∃ t : Tiles ι N, Stable b p A c t ∧
        ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((t B h).coord z).natAbs ≤ B^r := by
  let C := max c (2*p+1)
  let e := exponent (Fintype.card ι) C
  let f := coordExponent (Fintype.card ι) C
  let r := max (2*e) (2*f)
  let power (Z : ℕ) := 2 ^ (Nat.log 2 Z + 1)
  have bound {Z : ℕ} (hZ : 2 ≤ Z) : power Z ≤ Z^2 := by
    unfold power
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hZ
  refine ⟨r, ?_⟩
  intro n A hn hA
  let N := n * (power A)^e
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ (by unfold power; positivity))
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN, dvd_mul_right .., Nat.mul_le_mul_left _
    (exp_expand (by omega) (bound hA) (le_max_left ..)), ?_⟩
  have build (B : ℕ) (hB : 2 ≤ B) (hBA : B ≤ A) :
      ∃ t : AGL ι (ZMod N) → AGL ι ℤ,
        Rare (2*p*B) (fun h => ¬StableTile b (B^c) t h) ∧
        ∀ h z, ((t h).coord z).natAbs ≤ B^r := by
    have hp : B ≤ power B := (Nat.lt_pow_succ_log_self (by decide) B).le
    have hd : (power B)^e ∣ N := by
      have he : power B ∣ power A := pow_dvd_pow _ (Nat.succ_le_succ (Nat.log_mono_right hBA))
      exact (pow_dvd_pow_of_dvd he e).trans (dvd_mul_left ..)
    obtain ⟨T, m, hm, ht⟩ := turnkey b C (hB.trans hp) hd
    refine ⟨T.tile, ?_, fun h z => (ht h z).trans
      (exp_expand (by omega) (bound hB) (le_max_right ..))⟩
    have hw (a : ℕ) (ha : a ≤ C) : B^a ≤ power B ^ C :=
      (Nat.pow_le_pow_right (by omega : 0 < B) ha).trans (Nat.pow_le_pow_left hp _)
    refine (hm.rare.weaken ((two_pow_expand (2*p) hB).trans (hw _ (le_max_right ..)))).mono ?_
    intro h hn hi
    refine hn fun g hg => ?_
    have hg' := hg.mono (hw _ (le_max_left ..))
    exact (T.step hg.upper (hm.cost_le g hg.upper hg'.lin (by simpa using hg'.offset))
      (T.interior_mono (Nat.one_le_pow _ _ (by omega)) hi)).1
  choose! t ht ht' using build
  exact ⟨t, fun {_} => ht _, fun {_} => ht' _⟩

namespace Plan

variable [NeZero N] (F : Plan K ι n N)

lemma frame_step (g : AGL ι ℤ) (h : AGL ι (ZMod N)) :
    F.deck.frame (step N g h) = AGL.map (Int.castRingHom _) g * F.deck.frame h := by
  let φ := ZMod.castHom F.dvd (ZMod n)
  change AGL.map φ (AGL.map (Int.castRingHom (ZMod N)) g * h) = _
  rw [map_mul, AGL.map_map,
    show φ.comp _ = Int.castRingHom (ZMod n) from Subsingleton.elim _ _]
  rfl

lemma good [NeZero n] (hcard : N ^ Fintype.card (AGL.Coord ι) ≤ (n*A)^c)
    (ht : ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((F.tiles B h).coord z).natAbs ≤ B^c) :
    F.deck.Good F.base c A where
  card := AGL.card_le.trans (by rwa [ZMod.card])
  small := ht
  frame_gal := by
    intro σ h
    let φ := ZMod.castHom F.dvd (ZMod n)
    have hm : GeneralLinearGroup.map φ (F.base.galMod N σ) = F.base.galMod n σ := by
      change GeneralLinearGroup.map (φ.comp (ZHat.mod N)) (F.base.gal σ) = _
      rw [ZHat.eq_mod _ (φ.comp (ZHat.mod N))]
      rfl
    change AGL.map φ (AGL.linear (F.base.galMod N σ) * (show AGL ι (ZMod N) from h)) = _
    rw [map_mul, AGL.map_linear, hm]
    rfl
  frame_move := by
    intro u h
    change F.deck.frame (step N (AGL.shift u) h) = _
    rw [frame_step, AGL.map_shift]
    rfl
  move_add := by
    intro u v
    change step N (AGL.shift (u + v)) = _
    rw [AGL.shift_add, map_mul]
    rfl

end Plan

variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}

/-- All translations deployable implies readiness. -/
lemma Deploy.ready (h : Deploy b Q x x (fun a => AGL.shift a)) :
    x.Ready Q := by
  obtain ⟨l, hl⟩ := h
  apply ready_of_runs l
  intro p hp
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨r, hr⟩ := stable_exists b p c
  let C := max ((r+1)*c) ((r+1)*Fintype.card (AGL.Coord ι))
  have hc' : (r+1)*c ≤ C := le_max_left ..
  have h2 : 2 ≤ C :=
    hc.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hc')
  have hr' : r ≤ C :=
    (Nat.le_succ r).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < c)).trans hc')
  refine ⟨C, h2, ?_⟩
  intro n A _ hn hA
  obtain ⟨N, hN, hd, hle, T, hT, htile⟩ := hr hn hA
  have : NeZero N := ⟨by omega⟩
  obtain ⟨t, ht, hw⟩ := h hN hA
  let F : Plan K ι n N := ⟨x, hd, T, t⟩
  have hb : A ≤ n*A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (d : ℕ) (hd : 1 ≤ d) : N*d*A ≤ (n*d*A)^(r+1) := calc
    _ ≤ n*A^r*d*A := by gcongr 2
    _ = n*d*A*A^r := by ring
    _ ≤ _ := by
      rw [pow_succ']
      gcongr
      exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨F.deck, F.good ?_ ?_, ht, ?_⟩
  · have h1 : N ≤ (n*A)^(r+1) := by
      have h' := hpow 1 le_rfl
      rw [mul_one, mul_one] at h'
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < A)).trans h'
    exact exp_expand (by omega) h1 (le_max_right ..)
  · intro B hB hBA h z
    exact (htile hB hBA h z).trans (Nat.pow_le_pow_right (by omega) hr')
  · intro J _ _ ρ d m s hm hρ e
    have hd := s.d_ge
    have hy := hpow d (by omega)
    have s' : Scale N d A c m :=
      ⟨hN, hd, hA, hc, s.expand hy hc'⟩
    exact hw s' hm hρ (s.pay (by positivity) (by exact_mod_cast hy) hc') F hT e

end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Erase
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_symm_reindex _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Erasing rare cells

From support on short unitriangular moves to localization, up to
erasure of a small fraction of columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Affine

open Matrix MatrixApprox Mobile.Layout

section

variable {I J : Type*} {den : ℕ}

lemma lowRank_rare_cols {k : Type*} [Field k] [Fintype J]
    (hd : 0 < den) {P : J → Prop} (h : Rare den P) {M : Matrix I J k}
    (hm : ∀ i j, ¬P j → M i j = 0) :
    LowRank ((Fintype.card J : ℝ) / den) M := by
  classical
  refine (LowRank.of_cols P hm).mono ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ)<den), mul_comm,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast h

end

namespace Plan

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    (F : Plan K ι n N)

variable {F} {ρ : AGL ι ℂ →* Matrix J J ℂ} {b : ι → ℕ} {y x : Vertex K ι}
    {L B : ℕ} {M M₀ : Matrix (F.deck.State m J) (F.deck.State m J) ℂ}

lemma Supported.localizedBlock (h : F.Supported ρ b y x L M)
    (a' a : F.deck.H × Fin m)
    (hs : StableTile b L (F.tiles B) a.1) :
    ∃ t : ℂ, (t ≠ 0 → F.deck.center B a'.1 = F.deck.center B a.1) ∧
      blk M a' a = t • ρ (relative (F.station y) (F.station x)
        (F.tiles B a'.1 * (F.tiles B a.1)⁻¹)) := by
  let s := {g | Short b L g ∧ a'.1 = step N g a.1}
  have hm := h a' a
  rcases s.eq_empty_or_nonempty with hem|hne
  · unfold s at hem
    rw [hem, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
    exact ⟨0, by simp [hm]⟩
  have ht (g) (hg : g ∈ s) : F.tiles B a'.1 = g * F.tiles B a.1 :=
    hg.2.symm ▸ hs g hg.1
  have hcenter : F.deck.center B a'.1 = F.deck.center B a.1 := by
    obtain ⟨g, hg⟩ := hne
    let r := AGL.map (ι := ι) (Int.castRingHom (ZMod n))
    change (r (F.tiles B a'.1))⁻¹ * F.deck.frame a'.1 =
      (r (F.tiles B a.1))⁻¹ * F.deck.frame a.1
    rw [ht g hg, hg.2, frame_step, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let T := F.tiles B a'.1 * (F.tiles B a.1)⁻¹
  have hz : blk M a' a ∈ ℂ ∙ ρ (relative (F.station y) (F.station x) T) := by
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨g, hg, rfl⟩
    have hg' : T = g := by unfold T; rw [ht g hg, mul_inv_cancel_right]
    exact Set.mem_singleton_iff.mpr (by rw [hg'])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨t, fun _ => hcenter, ht.symm⟩

lemma Supported.erase (h : F.Supported ρ b y x (B^c) M)
    (hp : 1 ≤ p) (hB : 2 ≤ B) (hBA : B ≤ A) (hs : Stable b p A c F.tiles)
    {z : ℝ}
    (hn : Near ((Fintype.card (F.deck.State m J) : ℝ) / (2*p*B)) z M₀ M) :
    ∃ N, Localized ρ (F.station y) (F.station x) B N ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / ((p:ℝ)*B)) z M₀ N := by
  classical
  let good := StableTile b (B^c) (F.tiles B)
  let L := Matrix.of fun i j => if good j.1.1 then M i j else 0
  refine ⟨L, ?_, ?_⟩
  · intro a' a
    by_cases hg : good a.1
    · rw [show blk L a' a = blk M a' a by ext; simp [blk_apply, L, hg]]
      exact h.localizedBlock _ _ hg
    · refine ⟨0, by simp, ?_⟩
      ext
      simp [blk_apply, L, hg]
  · have hl : LowRank ((Fintype.card (F.deck.State m J) : ℝ) / ↑(2*p*B)) (M - L) := by
      apply lowRank_rare_cols (by positivity) (((hs hB hBA).fst (Fin m)).fst J)
      intro i j hj
      have : good j.1.1 := not_not.mp hj
      simp [L, this]
    push_cast at hl
    refine (hn.trans_lowRank hl).mono ?_ le_rfl
    rw [mul_assoc, ← add_div, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma supported_aimed {g : AGL ι ℤ} (hg : Short b L g) :
    F.Supported ρ b y x L (aimed ρ (F.station y) (F.station x) m (F.cmd g)) := by
  intro a' a
  rw [aimed, blk_routed]
  split
  · subst a'
    exact Submodule.subset_span ⟨g, ⟨hg, rfl⟩, rfl⟩
  · exact Submodule.zero_mem _

end Plan
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Fixed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From path generators to translations

If the vertex has a fixed integral direction, we can translate along it:
the ideal gate is itself arithmetic. By transporting such directions
along paths and taking sums we can get all translations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Affine

open Matrix MatrixApprox

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}

variable {v : ι → ℤ}

lemma Fixed.smul (h : Fixed x v) (z : ℤ) : Fixed x (z • v) := by
  have e (R : Type) [CommRing R] : (fun i => ((z • v) i : R)) = z • (fun i => (v i : R)) := by
    ext
    simp
  exact ⟨by rw [e, mulVec_smul, h.dR], fun N _ σ => by rw [e, mulVec_smul, h.gal]⟩

lemma Fixed.shift_dR (h : Fixed x v) :
    x.dR (AGL.shift v) = AGL.map (Int.castRingHom _) (AGL.shift v) := by
  rw [Vertex.dR_shift, h.dR, AGL.map_shift]
  rfl

lemma Fixed.shift_step (h : Fixed x v) (σ : GK K) (u : AGL ι (ZMod N)) :
    step N (AGL.shift v) (Affine.gal N x σ u) = Affine.gal N x σ (step N (AGL.shift v) u) := by
  let g := AGL.linear (x.galMod N σ)
  let f := AGL.map (Int.castRingHom (ZMod N)) (AGL.shift v)
  change f * (g * u) = g * (f * u)
  have he : g * f * g⁻¹ = f := by
    unfold f g
    rw [AGL.map_shift, AGL.conj_shift, AGL.lin_linear]
    exact congrArg AGL.shift (h.gal N σ)
  rw [← mul_assoc, ← mul_assoc, (mul_inv_eq_iff_eq_mul.mp he)]

variable {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}

lemma Fixed.exact_gate (h : Fixed x v)
    (F : Plan K ι n N)
    (hρ : SmallRep d ρ) {H : ℝ}
    (hs : MatSmall H (ρ (x.dR (AGL.shift v)))) :
    ∃ M : Matrix (F.deck.State m J) (F.deck.State m J) qbar,
      M.map qbar.val = aimed ρ (F.station x) (F.station x) m (F.cmd (AGL.shift v)) ∧
      Covariant (F.station x) (F.station x) M ∧
      ∀ (w : Arith.Emb qbar) i j, w.abv (M i j) ≤ Real.exp (w.arch H) := by
  let g := AGL.shift v
  obtain ⟨r, hr⟩ := hρ.integral g
  rw [← h.shift_dR] at hr
  let M : Matrix (F.deck.State m J) (F.deck.State m J) qbar :=
    Matrix.of fun ((h', b'), j') ((h, b), j) =>
      if h' = (F.cmd g).2 h ∧ b' = b then (r j' j : qbar) else 0
  refine ⟨M, ?_, ?_, ?_⟩
  · apply Matrix.ext
    rintro ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    rw [aimed_apply]
    simp only [M, of_apply, map_apply]
    split
    · rw [map_intCast]
      exact congrFun (congrFun hr j') j
    · exact map_zero _
  · rintro σ ⟨⟨u', b'⟩, j'⟩ ⟨⟨u, b⟩, j⟩
    let G : Equiv.Perm F.deck.H := Affine.gal N x σ
    change _ = M ((G u', b'), j') ((G u, b), j)
    simp only [M, of_apply, apply_ite (σ : GQ), map_intCast, map_zero]
    refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
    have he : (F.cmd g).2 (G u) = G ((F.cmd g).2 u) := h.shift_step σ u
    rw [he]
    exact G.injective.eq_iff.symm
  · rintro w ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    simp only [M, of_apply]
    split
    · apply w.abv_intCast_le
      rw [← Complex.norm_intCast]
      rw [← hr] at hs
      exact hs j' j
    · rw [map_zero]; positivity

lemma short_shift (b : ι → ℕ) {L : ℕ} (hL : 1 ≤ L) (hv : ∀ i, (v i).natAbs ≤ L) :
    Short b L (AGL.shift v) := by
  refine ⟨AGL.shift_mem_upper .., ?_, hv⟩
  intro i j
  by_cases h : i = j <;> simp [one_apply, h, hL]

lemma Fixed.deploy (hv : Fixed x v) (i : ι) :
    Deploy b Q x x (fun a => AGL.shift (a i • v)) := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => (v i).natAbs)).bddAbove
  have bound {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) (j : ι) :
      ((z • v) j).natAbs ≤ t * B := by
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (ht (Set.mem_range_self j)) hz
  refine ⟨1, fun p hp => ⟨t+2, by omega, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H s _ hρ _ n F stable e
  have size (a : Cube ι A) : MatSmall ((m:ℝ)-1) (ρ (x.dR (AGL.shift (a.1 i • v)))) := by
    rw [(hv.smul _).shift_dR, AGL.map_shift]
    refine (hρ.bound_shift (by positivity) ?_).mono (s.shift_room le_rfl le_rfl)
    intro j
    rw [Function.comp_apply, Int.coe_castRingHom, Complex.norm_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs]
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast bound (a.2 i) j
  choose M mapM cov htM using (fun a => (hv.smul _).exact_gate (m := m) F hρ (size a))
  refine e.atom M cov ?_ size ?_ ?_
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    exact ⟨_, (Arith.Emb.Budget.arch (sub_nonneg.mpr hm)).mono
      ((sub_le_self _ zero_le_one).trans e.cost), fun w a => htM a w⟩
  · intro a
    rw [mapM, sub_self]
    exact MatSmall.zero
  · intro a B hB hBA ha
    rw [mapM]
    have hs : Short b (B^(t+2)) (AGL.shift (a.1 i • v)) := by
      refine short_shift _ (Nat.one_le_pow _ _ (by omega)) fun j => ?_
      exact (bound (ha i) j).trans ((two_pow_expand t hB).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Plan.supported_aimed hs).erase hp hB hBA stable
      ((Near.refl _ _).mono (by positivity) le_rfl)

lemma Fixed.direction (hv : Fixed x v) :
    v ∈ directions b Q x :=
  fun i z => (hv.smul z).deploy i

lemma direction_transport {g : GL ι ℤ}
    (hf : Deploy b Q y x (fun _ => AGL.linear g))
    (hr : Deploy b Q x y (fun _ => AGL.linear g⁻¹))
    (hv : v ∈ directions b Q x) :
    g.val *ᵥ v ∈ directions b Q y := by
  intro i z
  simpa only [map_inv, AGL.conj_shift, AGL.lin_linear, mulVec_smul] using
    (hf.mul (hv i z)).mul hr

lemma ready_of_directions (h : directions b Q x = ⊤) : x.Ready Q := by
  apply Deploy.ready (b := b)
  have aux (s : Finset ι) :
      Deploy b Q x x (fun a => AGL.shift (∑ i ∈ s, Pi.single i (a i))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty, AGL.shift_zero]
      exact Deploy.one
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Deploy.shift_add (w := fun a => Pi.single i (a i)) ?_ ih
      have he : Pi.single i 1 ∈ directions b Q x := by rw [h]; trivial
      simpa only [one_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using he i 1
  simpa only [Finset.univ_sum_single] using aux Finset.univ

end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Spectator
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a spectator register to a matrix

A matrix `M` on one register acts on a larger register split by `e`, using
the identity on the second factor (the spectator). We record estimates in
the form we will use them, including that this does not raise the joint
affine height and that it preserves relative rank losses.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)

lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)

lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]

lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp

variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}

lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity

lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e

end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Step
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A path step

Executing one path move by using the square cut of the corresponding arc.
Includes the splitting off of a spectator register: a frame's offset in
its own coordinates is unchanged in this step.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MatrixApprox Arc Curves.Continuation
open scoped Kronecker

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace AGL
variable {S : Type} [CommRing S]

lemma spectator_left (f : GL ι S) (g : AGL ι S) :
    (linear f * g).spectator = g.spectator := by
  simp [spectator, ← map_inv]

lemma eq_left_mul (f : GL ι S) (h g : AGL ι S) :
    h = linear f * g ↔ h.lin = f * g.lin ∧ h.spectator = g.spectator := by
  rw [← splitLeft.injective.eq_iff, Prod.ext_iff]
  simp [splitLeft, spectator_left]

end AGL

namespace Drive

variable {K : IntermediateField ℚ ℂ} {J : Type} [DecidableEq J] [Fintype J]
    {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}

/-- Select the test representation induced by a drive register. -/
lemma SmallRep.exists_test (h : SmallRep d ρ) (grade : ι → ℕ) :
    ∃ p, Test grade d p ∧ ∀ g, run p g = ρ (AGL.linear g) := by
  have hp (i j) : Representable glEntries d (fun g => ρ (AGL.linear g) i j) := by
    apply ((smallRep_iff.mp h).2 i j).restrict AGL.linear
    rintro (x|x|x|x)
    · exact .inr (.inr ⟨(false, _, _), fun _ => rfl⟩)
    · exact .inr (.inr ⟨(true, _, _), fun _ => rfl⟩)
    · exact .inl fun _ => rfl
    · exact .inl (fun _ => by rw [AGL.coord, ← map_inv]; rfl)
  choose P hdeg hnorm hP using hp
  let p := Matrix.of P
  have hr (g) : run p g = ρ (AGL.linear g) := by
    ext i j
    rw [run_apply]
    exact hP i j g
  exact ⟨p, ⟨hdeg, hnorm, h.card, by simp [hr], fun _ _ _ _ => by simp [hr]⟩, hr⟩

namespace Affine

variable {n N m : ℕ} [NeZero N]
    {x y : Vertex K ι} {t : Transition ι} {b : ι → ℕ}
    (F : Plan K ι n N)

lemma EndpointMatch.orient_one {src : Arc.Endpoint ι} (h : EndpointMatch x src) :
    src.orient 1 N = 1 := by simpa using h.orient 1 N

lemma Fits.step_iff (ht : Fits b y x t) (g : GL ι ℤ) (u' u : AGL ι (ZMod N)) :
    u' = step N (AGL.linear g) u ↔
      u'.lin = t.step 1 N g * u.lin ∧ u'.spectator = u.spectator := by
  change u' = AGL.map (Int.castRingHom _) (AGL.linear g) * u ↔ _
  rw [AGL.map_linear, AGL.eq_left_mul]
  simp [Transition.step, ht.src.orient_one, ht.dst.orient_one]

lemma Fits.relative_eq (ht : Fits b y x t) (g : GL ι ℤ) :
    relative (F.station y) (F.station x) (AGL.linear g) = AGL.linear (t.dR 1 g) := by
  rw [relative, AGL.map_linear, Transition.dR, ht.src.period, ht.dst.period,
    map_mul, map_mul, map_inv]
  rfl

omit [DecidableEq J] [Fintype J] in
lemma Plan.lift_apply {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S)
    (u' : AGL ι (ZMod N)) (b' j') (u : AGL ι (ZMod N)) (b j) :
    F.lift M ((u', b'), j') ((u, b), j) =
      if u'.spectator = u.spectator then M ((u'.lin, j'), b') ((u.lin, j), b) else 0 :=
  withSpectator_apply ..

namespace Fits

variable {p : Poly ι J}

lemma lift_simultaneous (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    (g : GL ι ℤ) :
    F.lift (simultaneous t 1 N p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      aimed ρ (F.station y) (F.station x) m (F.cmd (AGL.linear g)) := by
  apply Matrix.ext
  rintro ⟨⟨u', r'⟩, j'⟩ ⟨⟨u, r⟩, j⟩
  rw [Plan.lift_apply, aimed_apply]
  change _ = if u' = step N (AGL.linear g) u ∧ r' = r then
    ρ (relative (F.station y) (F.station x) (AGL.linear g)) j' j else 0
  rw [ht.relative_eq]
  simp only [kroneckerMap_apply, simultaneous, of_apply, one_apply, ht.step_iff, hp]
  split_ifs <;> simp_all

lemma lift_support (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    {s S : ℕ} (hs : s ≤ S) {M : Matrix (Index ι N J m) (Index ι N J m) ℂ}
    (h : M ∈ allowed m m
      (simultaneous t 1 N p '' {g | g ∈ t.moves 1 ∧ IsSmall s g})) :
    F.Supported ρ b y x S (F.lift M) := by
  rintro ⟨(u' : AGL ι _), r'⟩ ⟨(u : AGL ι _), r⟩
  by_cases hu : u'.spectator = u.spectator
  · have he : Mobile.Layout.blk (F.lift M) (u', r') (u, r) =
        M.submatrix (fun j => ((u'.lin, j), r')) (fun j => ((u.lin, j), r)) := by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, ite_eq_left hu]
      rfl
    rw [he]
    refine Submodule.span_mono ?_ (allowed_register h _ _ _ _)
    rintro _ ⟨g, ⟨⟨hg, hg'⟩, he⟩, rfl⟩
    refine ⟨AGL.linear g, ⟨⟨?_, ?_, ?_⟩, (ht.step_iff ..).mpr ⟨he, hu⟩⟩, ?_⟩
    · exact ht.upper g hg
    · exact fun i j => (hg' (false,i,j)).trans hs
    · simp
    · simp only [hp, ht.relative_eq]
  · rw [show Mobile.Layout.blk (F.lift M) (u', r') (u, r) = 0 by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, ite_eq_right hu]
      rfl]
    exact Submodule.zero_mem _

variable {k c a : ℕ} {h h' : Hol ι}

lemma lift_square_covariant (ht : Fits b y x t)
    (R : Realization t h h' k c N a m) (hh : Light t c h) (hh' : Light t c h') :
    Covariant (F.station y) (F.station x) (F.lift (R.square p)) := by
  rintro σ ⟨⟨(u' : AGL ι _), r'⟩, j'⟩ ⟨⟨(u : AGL ι _), r⟩, j⟩
  change _ = F.lift (R.square p) ((AGL.linear (y.galMod N σ) * u', r'), j')
    ((AGL.linear (x.galMod N σ) * u, r), j)
  rw [Plan.lift_apply, Plan.lift_apply, AGL.spectator_left, AGL.spectator_left]
  split
  · rw [AGL.lin_mul, AGL.lin_mul, AGL.lin_linear, AGL.lin_linear,
      ← ht.src.orient, ← ht.dst.orient]
    exact congrFun (congrFun
      (R.square_invariant (p := p) hh hh' ht.delta ⟨σ, GK_antitone ht.field σ.property⟩)
      ((u'.lin, j'), r')) ((u.lin, j), r)
  · exact map_zero _

end Fits
end Affine
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Primitive
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive readiness from arc packets

Main quantitative step: `Affine.Fits.deploy`. Given a path packet
(`Arc.Available`), the corresponding path move can be deployed. We
execute this move using the arc cut, with accuracy parameter widened
in order to pay for the norm of the jet translation and to be able to
also erase tile boundaries. Constants in the polynomial losses (on
space and jet length), budgets, and thresholds are all independent
of the growing representation.

Together with the direction transport argument this gives readiness
whenever the moves (and inverses) connect the vertex with one at which
there is a fixed direction, and the transports of that direction generate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox Arc

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : Type} [DecidableEq J] [Fintype J]
    {N A d m c C : ℕ} {t : Transition ι}

namespace Scale

variable (s : Scale N d A C m)
include s

lemma d_base : d ≤ N*d*A :=
  (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) s.n_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))

lemma n_base : N ≤ N*d*A :=
  (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))

lemma arc_size {q : ℕ} (hc : (q+1)*c + 1 ≤ C) : (N*(q*A))^c * d ≤ m := by
  have hy : N*(q*A) ≤ (N*d*A)^(q+1) := by
    rw [mul_left_comm]
    refine le_trans ?_ (two_pow_expand q s.two)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)))
  refine le_trans ?_ ((Nat.pow_le_pow_right s.one hc).trans s.m_ge)
  rw [pow_succ, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hy _) s.d_base

omit [DecidableEq J] in
lemma arc_dim [NeZero N] (hj : (Fintype.card J : ℝ) ≤ Real.exp d)
    (hc : Fintype.card ι * Fintype.card ι + c ≤ C)
    {l : ℕ} (hl : l ≤ c * m) :
    logIndex ι N J l ≤ m := by
  let h := Fintype.card (Sheet ι N)
  have hN : N ≤ N*A :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge)
  have hb := s.n_ge.trans hN
  have hh : h * c ≤ (N*A)^C := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N*A) hc)
    rw [pow_add]
    exact Nat.mul_le_mul ((card_sheet_le ..).trans (Nat.pow_le_pow_left hN _))
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
  have hd := s.dim hh hj
  simp only [logIndex, Index, Fintype.card_prod, Fintype.card_fin]
  change Real.log (↑(h * Fintype.card J * l : ℕ)) ≤ _
  rcases Nat.eq_zero_or_pos (h * Fintype.card J * l) with h0 | h0
  · simp [h0]
  refine le_trans (Real.log_le_log (by positivity) ?_)
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hd)
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hl).trans_eq (by ring))

lemma arc_jet {l : ℕ} (hl : l ≤ c*m) :
    jetCost c d l ≤ jetFee c * m * Real.log ((N:ℝ)*d*A) := by
  let L := Real.log ((N:ℝ)*d*A)
  have hd := s.d_ge
  have hlog : 1 + Real.log d ≤ 2*L := by
    rw [two_mul]
    exact add_le_add s.log (Real.log_le_log (by positivity) (by exact_mod_cast s.d_base))
  have hm := s.degree
  have hd' : (d:ℝ) ≤ m*L :=
    (Nat.cast_le.mpr (by omega : d ≤ m)).trans (le_mul_of_one_le_right (by positivity) s.log)
  have hl' : (l:ℝ) ≤ c*m := by exact_mod_cast hl
  have := Real.log_natCast_nonneg d
  unfold jetCost jetFee
  calc
    _ ≤ (m*L + m*L + c*m*L) + ((m*L)*c + c*(c*m)*(2*L)) := by
      have := hl'.trans (le_mul_of_one_le_right (by positivity) s.log)
      have : 1 ≤ L := s.log
      gcongr
    _ = _ := by unfold L; ring

lemma arc_height [NeZero N] (hc : 2 ≤ c)
    (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    (hfee : arcFee c t ≤ C) {p : Poly ι J} {h h' : Hol ι} {k a : ℕ}
    (R : Realization t h h' k c N a m)
    (hh : Light t c h) (hh' : Light t c h') (hp : Test t.grade d p) :
    SmallHeight (budget N d A C m) (R.square p) := by
  refine (R.square_height hh hh' hp).mono ?_
  let L := Real.log ((N:ℝ)*d*A)
  have hn := s.n_ge
  have hm : m ≤ c*m := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Real.log N ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast s.n_base)
  let w := 1 + Arith.height t.delta
  have hw : 0 ≤ w := add_nonneg zero_le_one (Arith.height_nonneg _)
  have hml : (m:ℝ) ≤ m*L := le_mul_of_one_le_right (by positivity) s.log
  calc
    _ ≤ jetFee c * m * L + c * m * L + m*L + jetFee c * m * L + m*L +
        w * (m*L) + m*L :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (s.arc_jet hm) (mul_le_mul_of_nonneg_left hlog (by positivity)))
        ((s.arc_dim hp.card hdim hm).trans hml)) (s.arc_jet R.le))
        ((s.arc_dim hp.card hdim R.le).trans hml))
        (mul_le_mul_of_nonneg_left hml hw))
        ((s.arc_dim hp.card hdim R.le).trans hml)
    _ = arcFee c t * m * L := by unfold arcFee w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity))
      (zero_le_one.trans s.log)

end Scale

namespace Affine

variable {K : IntermediateField ℚ ℂ} {x y : Vertex K ι}
    {b : ι → ℕ} {n k q : ℕ}

section

variable [NeZero N]

omit [DecidableEq J] [Fintype J] in
lemma Plan.map_lift (F : Plan K ι n N)
    (M : Matrix (Index ι N J m) (Index ι N J m) qbar) :
    (F.lift M).map qbar.val = F.lift (M.map qbar.val) :=
  withSpectator_map _ _ _ (map_zero _)

lemma Fits.localized (ht : Fits b y x t)
    (s : Scale N d A C m) (hk : 1 ≤ k)
    (hq : 2*k ≤ q) (hu : k + (2 + ‖emb 1 t.delta‖) ≤ q)
    (hc : (q+1)*c + 1 ≤ C) (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    {h h' : Hol ι} (R : Realization t h h' k c N (q*A) m)
    {p : Poly ι J} (hp : Test t.grade d p)
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
    (hr : ∀ g, run p g = ρ (AGL.linear g))
    {F : Plan K ι n N} (hs : Stable b k A C F.tiles)
    {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) :
    ∃ L, Localized ρ (F.station y) (F.station x) B L ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / (k*B))
        (-((k:ℝ)*B*m)) ((F.lift (R.square p)).map qbar.val) L := by
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hb : 2 ≤ q*B := hB.trans (Nat.le_mul_of_pos_left _ (by omega))
  let u := ‖emb 1 t.delta‖
  have hu0 : 0 ≤ u := norm_nonneg _
  obtain ⟨L, hL, hn⟩ := R.square_loc hp hd (s.arc_size hc) 1 ht.valid hb
    (Nat.mul_le_mul_left q hBA) hu0
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : (q*B)^c ≤ B^C :=
    exp_expand (by omega) (two_pow_expand q hB) (by omega)
  rw [Plan.map_lift]
  refine (ht.lift_support F hr he hL).erase hk hB hBA hs ?_
  apply withSpectator_loc
  refine hn.mono ?_ ?_
  · push_cast
    gcongr
    exact_mod_cast hq
  · push_cast
    have hL' := s.arc_dim hp.card hdim R.le
    have hw : 2 + u ≤ (q:ℝ)*B - k*B := by
      rw [← sub_mul]
      exact (le_mul_of_one_le_right (show 0 ≤ 2+u by positivity)
        (show (1:ℝ) ≤ B by exact_mod_cast show 1 ≤ B by omega)).trans
        (mul_le_mul_of_nonneg_right (le_sub_comm.mpr (by linarith only [hu])) (by positivity))
    linarith only [hL', mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)]

end

variable {Q : Prop}

open Filter in
theorem Fits.deploy (ht : Fits b y x t) (hav : Available t Q) :
    Deploy b Q y x (fun _ => AGL.linear t.target) := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨c, h, h', hc, hh, hh', hR⟩ := hav k
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((k:ℝ) + (2 + ‖emb 1 t.delta‖))
  let q := max (2*k) q₀
  have hq : 2*k ≤ q := le_max_left ..
  have hu := hq₀.le.trans (Nat.cast_le.mpr (le_max_right (2*k) q₀))
  have hq1 : 1 ≤ q := by omega
  let g := AGL.linear (t.dR 1 t.target)
  obtain ⟨r, hr⟩ := (Set.finite_range fun z => ‖g.coord z‖).bddAbove
  obtain ⟨f, hf⟩ := exists_nat_gt r
  have hgb (z) : ‖g.coord z‖ ≤ Real.exp f :=
    ((hr (Set.mem_range_self z)).trans hf.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨fee, hfee⟩ := exists_nat_gt (Scale.arcFee c t)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((q+1)*c + 1),
    eventually_ge_atTop (Fintype.card ι * Fintype.card ι + c),
    eventually_ge_atTop (f+2), eventually_ge_atTop fee]
    with C h2 hC hdC hfC hfeeC
  refine ⟨h2, ?_⟩
  intro N A _ hN hA
  have ha : 2 ≤ q*A := hA.trans (Nat.le_mul_of_pos_left _ hq1)
  obtain ⟨t₀, ht₀, hR'⟩ := hR hN ha
  refine ⟨t₀, ht₀, ?_⟩
  intro J _ _ ρ d m H s hm₀ hρ hH n F hs e
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hm := s.arc_size hC
  obtain ⟨R⟩ := hR' ((Nat.le_mul_of_pos_right _ hd).trans hm) hm₀
  obtain ⟨p, hp, hp'⟩ := hρ.exists_test t.grade
  refine e.atom (fun _ => F.lift (R.square p)) (fun _ => ht.lift_square_covariant F R hh hh')
    ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((s.arc_height hc hdC (hfee.le.trans (Nat.cast_le.mpr hfeeC)) R hh hh' hp).mono hH).const
  · intro
    change MatSmall _ (ρ (relative _ _ (AGL.linear t.target)))
    rw [ht.relative_eq]
    refine (hρ.bound (by positivity) hgb).mono (le_trans ?_ (s.shift_room le_rfl hfC))
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast show 1 ≤ A by omega)
  · intro
    rw [Plan.map_lift, ← ht.lift_simultaneous F hp']
    exact withSpectator_ref _ (R.square_ref hp hd hm ht.valid ha)
  · exact fun _ _ hB hBA _ => ht.localized s hk hq hu hC hdC R hp hp' hs hB hBA

/-- Readiness criterion for a path vertex.

Here `x` is an auxiliary source (at which we have a fixed integral vector),
and `y` the vertex of interest. The `i`'s can index paths from `x` to `y`.
We need arc packets for both directions, and a spanning hypothesis. -/
theorem ready_of_arcs {I : Type*} (f r : I → Transition ι)
    (hf : ∀ i, Fits b y x (f i) ∧ Available (f i) Q)
    (hr : ∀ i, Fits b x y (r i) ∧ Available (r i) Q)
    (hinv : ∀ i, (r i).target = (f i).target⁻¹)
    {v : ι → ℤ} (hv : Fixed x v)
    (span : Submodule.span ℤ (Set.range fun i => (f i).target.val *ᵥ v) = ⊤) :
    y.Ready Q := by
  apply ready_of_directions (b := b)
  apply top_unique
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact direction_transport ((hf i).1.deploy (hf i).2)
    (by rw [← hinv]; exact (hr i).1.deploy (hr i).2) hv.direction

end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Drive_Path
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.finiteDimensional_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.isGalois_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Cover.normal_fiberField _root_.OAI.NumberTheory.Transcendence.Curves.Line.cuspAlgebra _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The drive on path frames

We show that on covers, the concrete path vertices are ready. The
weak approximation needed to plan the chains uses only one place here,
so density of the number field suffices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Path

open Curves Arc Matrix

variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))

variable [Finite α] [DecidableEq α] (n : ℕ)

variable [NumberField K]

lemma endpointMatch [ProGalois] (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m)) (F.b.gal_apply n F.x z τ (galRes_liftGQ _)).symm

variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))

lemma fits [ProGalois] :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n x
  dst := endpointMatch F h n y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id

open Cover Continuation

variable [ProGalois] [Curves.Perfect] [CurveTopo]
include h

lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m

variable [FrameSheets] [WindowKit]

theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits .., (route F h n F.x F.y q).available hT hc⟩)
    (fun q => ⟨fits .., (route F h n F.y F.x q.symm).available hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n)
    ((family F h).span n () F.xc F.yc)

omit h

theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc

end OAI.NumberTheory.Transcendence.Drive.Path
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_CurvePeriodFoundations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Curve Period Foundations -/

section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_ZetaAndExponentials
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zeta And Exponentials -/

section

theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841_oai :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled_s841)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841_oai := @OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841_oai
