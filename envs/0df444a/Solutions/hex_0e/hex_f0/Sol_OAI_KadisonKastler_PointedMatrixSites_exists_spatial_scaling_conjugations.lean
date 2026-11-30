-- Prove2me | solution 1 for OAI.KadisonKastler.PointedMatrixSites.exists_spatial_scaling_conjugations
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T14:31:22.020194+00:00
-- url     : https://prove2.me/submissions/503f2ce8-947b-46cf-a9d5-7c59feb39f9f

import Mathlib
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Spectrum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sublists
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation
import Definitions.hex_cf.hex_c4.Def_Q260K044
import Theorems.hex_4e.hex_2c.Thm_OAI_KadisonKastler_PointedMatrixSites_exists_scaling_coisometry_near
import Theorems.hex_9c.hex_03.Thm_OAI_KadisonKastler_PointedMatrixSites_remoteCopy_commutes_stage
import Theorems.hex_2f.hex_57.Thm_OAI_KadisonKastler_PointedMatrixSites_remoteCopy_scales
import Theorems.hex_d3.hex_2e.Thm_OAI_KadisonKastler_PointedMatrixSites_spatialMatrix_reference_approximation
import Theorems.hex_4e.hex_3d.Thm_OAI_KadisonKastler_StateScales_spatialRight
import Theorems.hex_f1.hex_4d.Thm_OAI_KadisonKastler_coisometry_conjugation_error_le
import Theorems.hex_93.hex_25.Thm_OAI_KadisonKastler_local_scaling_adjoint_commutator_tendsto
import Theorems.hex_61.hex_71.Thm_OAI_KadisonKastler_local_scaling_commutator_tendsto
import Theorems.hex_0c.hex_5c.Thm_OAI_KadisonKastler_spatialMatrixHom_mem

section
-- module Solutions.OAIQ075_KS.KadisonKastler_SpatialMatrix
attribute [-instance] _root_.OAI.BoundedHochschild.WeakAlgebra.closedSubalgebra_starOrderedRing _root_.OAI.Generator.MatrixUnitSystem.initialHilbertSpace_complete _root_.OAI.HochschildCStarQuotient.quotientNormedRing _root_.OAI.HochschildCStarQuotient.quotientSeminormedRing _root_.OAI.HochschildComparison.PartialUnitary.instZero _root_.OAI.KadisonKastler.FullMatrixCorner.spatialTransportSubspaceComplete _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.matrixSignedGroup_finite _root_.OAI.KadisonKastler.rationalCoreModule _root_.OAI.KadisonKastler.spatialHilbert_nontrivial _root_.OAI.KadisonKastler.spatialHilbert_separable _root_.OAI.KadisonSimilarity.isClosed_comap_subtype _root_.OAI.KadisonSimilarity.tensorScalarsInnerProductSpace _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_isClosed _root_.OAI.KadisonSimilarity.vonNeumannAlgebra_smulMemClass _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions _root_.OAI.KadisonSimilarity.vonNeumann_closed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace OAI

/-! # Finite matrix amplification in a spatial tensor product

An actual matrix-unit system in the second tensor factor gives a star
representation of operator-valued matrices. Its norm is the C-star matrix
norm: multiplying on both sides by matrix units recovers each coefficient,
so the representation is faithful whenever the second Hilbert space is
nonzero. No assertion about amplification of an ordinary algebra gap is
used here.
-/

namespace KadisonKastler

open UnitalTomsWinter Generator
open scoped BigOperators TensorProduct InnerProductSpace

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.KadisonKastler.spatialMatrixStarOrder
theorem spatialMatrixHom_apply (E : MatrixUnitSystem ι (K →L[ℂ] K))
    (X : CStarMatrix ι ι (H →L[ℂ] H)) :
    spatialMatrixHom E X = ∑ i, ∑ j, spatialTensorOp (X i j) (E.entry i j) := by
  change (∑ i, ∑ j, spatialLeft (K := K) (X i j) *
    spatialRight (H := H) (E.entry i j)) = _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change spatialTensorOp (X i j) 1 * spatialTensorOp 1 (E.entry i j) = _
  rw [← spatialTensorOp_mul, mul_one, one_mul]

end

end KadisonKastler

end OAI
end

section
-- module Solutions.OAIQ075_KS.KadisonKastler_SpatialMatrixImage
attribute [-instance] _root_.OAI.KadisonKastler.centralSequenceAlgebra_complete _root_.OAI.KadisonKastler.centralSequenceAlgebra_cstar _root_.OAI.KadisonKastler.factorizationCyclicSpace_complete _root_.OAI.KadisonKastler.generatedExtension_cstar _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.normUltraproductCStarAlgebra _root_.OAI.KadisonKastler.spatialHilbert_nontrivial _root_.OAI.KadisonKastler.spatialHilbert_separable _root_.OAI.KadisonKastler.stateCentralSequenceAlgebra_complete _root_.OAI.KadisonKastler.stateCentralSequenceAlgebra_cstar _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace OAI

/-! # Finite spatial matrix images and their unit balls -/

namespace KadisonKastler

open UnitalTomsWinter Generator
open scoped BigOperators

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] OAI.KadisonKastler.spatialImageOperatorStarOrder
local instance spatialImageAlgebraOrder_rb8cf58_1 (M : VonNeumannAlgebra H) :
    PartialOrder (Algebra M) := CStarAlgebra.spectralOrder _
attribute [local instance] OAI.KadisonKastler.spatialImageOperatorOrder
local instance spatialImageAlgebraStarOrder_rb8cf58_1 (M : VonNeumannAlgebra H) :
    StarOrderedRing (Algebra M) := CStarAlgebra.spectralOrderedRing _
theorem spatialMatrixAlgebraHom_apply (M : VonNeumannAlgebra H)
    (E : MatrixUnitSystem ι (K →L[ℂ] K)) (X : CStarMatrix ι ι (Algebra M)) :
    spatialMatrixAlgebraHom M E X =
      ∑ i, ∑ j, spatialTensorOp (X i j).val (E.entry i j) :=
  spatialMatrixHom_apply E (coefficientMatrixMap M.toStarSubalgebra.subtype X)

theorem spatialMatrixAlgebra_le_product (M : VonNeumannAlgebra H) (D : VonNeumannAlgebra K)
    (E : MatrixUnitSystem ι (K →L[ℂ] K)) (hE : ∀ i j, E.entry i j ∈ D) :
    spatialMatrixAlgebra M E ≤ (spatialProductAlgebra M D).toStarSubalgebra := by
  rintro T ⟨X, rfl⟩
  exact spatialMatrixHom_mem M D E hE
    (coefficientMatrixMap M.toStarSubalgebra.subtype X) (fun i j => (X i j).property)

end

end KadisonKastler

end OAI
end

section
-- module Solutions.OAIQ075_KS.KadisonKastler_SpatialLocalScaling
attribute [-instance] _root_.OAI.KadisonKastler.factorizationCyclicSpace_complete _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.normUltraproductCStarAlgebra _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

namespace OAI

/-! # Remote scaling in an arbitrary spatial product

Finite matrix stages are used only in the second leg. The first algebra
is arbitrary and retains its original cyclic separating representation.
-/

namespace KadisonKastler

open Generator UnitalTomsWinter Filter
open scoped Topology BigOperators

noncomputable section

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem spatialMatrix_commutes_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : VonNeumannAlgebra H) (E : MatrixUnitSystem ι (K →L[ℂ] K))
    (v : K →L[ℂ] K) (hv : ∀ i j, Commute (E.entry i j) v)
    (b : spatialMatrixAlgebra M E) : Commute b.val (spatialRight (H := H) v) := by
  obtain ⟨X,hX⟩ := b.property
  change Commute b.val (spatialTensorOp 1 v)
  rw [← hX]
  change Commute (spatialMatrixAlgebraHom M E X) (spatialTensorOp 1 v)
  rw [spatialMatrixAlgebraHom_apply]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  change spatialTensorOp (X i j).val (E.entry i j)*spatialTensorOp 1 v =
    spatialTensorOp 1 v*spatialTensorOp (X i j).val (E.entry i j)
  rw [← spatialTensorOp_mul,← spatialTensorOp_mul,mul_one,one_mul,(hv i j).eq]

namespace PointedMatrixSites

variable {N : VonNeumannAlgebra K} {ξ : K}
  (S : PointedMatrixSites N ξ twoRatioSiteParameter)
  (M : VonNeumannAlgebra H) (Ω : H)

theorem spatial_remote_commutator_tendsto
    (hsep : Function.Injective (algebraVectorMap M Ω))
    (s : ℕ → ℝ) (v : ℕ → Algebra N)
    (hv : ∀ n, v n*star (v n)=1)
    (hs : ∀ n, StateScales N ξ (s n) (v n).val) (hs1 : ∀ n, s n ≤ 1)
    (a : Algebra (spatialProductAlgebra M N)) (η : SpatialHilbert H K) :
    Tendsto (fun n =>
      (a*spatialRightAlgebraHom M N (S.remoteCopy n (v n))-
        spatialRightAlgebraHom M N (S.remoteCopy n (v n))*a).val η) atTop (𝓝 0) := by
  let w (n : ℕ) := spatialRightAlgebraHom M N (S.remoteCopy n (v n))
  have hw (n : ℕ) : w n*star (w n)=1 := by
    simp only [w,← map_star,← map_mul,hv,map_one]
  apply local_scaling_commutator_tendsto
    (separating_spatialProduct_vector_of_separating M N Ω ξ hsep S.separating)
    (fun n => spatialMatrixAlgebra M (S.twoRatioMatrix n))
    (fun n => spatialMatrixAlgebra_le_product M N (S.twoRatioMatrix n)
      (fun i j => S.twoRatioMatrix_le n ((S.twoRatioMatrix n).entry_mem i j)))
    (fun a ε hε => S.spatialMatrix_reference_approximation M Ω a hε)
    s w hw (fun n => (S.remoteCopy_scales n (v n) (hs n)).spatialRight) hs1
    ?_ a η
  intro k b n hkn
  apply spatialMatrix_commutes_right
  intro i j
  exact S.remoteCopy_commutes_stage n (v n) ((S.twoRatioMatrix k).entry i j)
    (S.twoRatioMatrix_increasing hkn ((S.twoRatioMatrix k).entry_mem i j))

theorem spatial_remote_adjoint_commutator_tendsto
    (hsep : Function.Injective (algebraVectorMap M Ω))
    (d : ModularConjugationData (spatialProductAlgebra M N) (tensorVector ξ Ω))
    (s : ℕ → ℝ) (v : ℕ → Algebra N)
    (hv : ∀ n, v n*star (v n)=1)
    (hs : ∀ n, StateScales N ξ (s n) (v n).val)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcs : ∀ᶠ n in atTop, c ≤ s n)
    (a : Algebra (spatialProductAlgebra M N)) (η : SpatialHilbert H K) :
    Tendsto (fun n =>
      (a*star (spatialRightAlgebraHom M N (S.remoteCopy n (v n)))-
        star (spatialRightAlgebraHom M N (S.remoteCopy n (v n)))*a).val η)
      atTop (𝓝 0) := by
  let w (n : ℕ) := spatialRightAlgebraHom M N (S.remoteCopy n (v n))
  have hw (n : ℕ) : w n*star (w n)=1 := by
    simp only [w,← map_star,← map_mul,hv,map_one]
  apply local_scaling_adjoint_commutator_tendsto d
    (separating_spatialProduct_vector_of_separating M N Ω ξ hsep S.separating)
    (fun n => spatialMatrixAlgebra M (S.twoRatioMatrix n))
    (fun n => spatialMatrixAlgebra_le_product M N (S.twoRatioMatrix n)
      (fun i j => S.twoRatioMatrix_le n ((S.twoRatioMatrix n).entry_mem i j)))
    (fun a ε hε => S.spatialMatrix_reference_approximation M Ω a hε)
    s w hw (fun n => (S.remoteCopy_scales n (v n) (hs n)).spatialRight)
    ?_ hc hc1 hcs a η
  intro k b n hkn
  apply spatialMatrix_commutes_right
  intro i j
  exact S.remoteCopy_commutes_stage n (v n) ((S.twoRatioMatrix k).entry i j)
    (S.twoRatioMatrix_increasing hkn ((S.twoRatioMatrix k).entry_mem i j))

end PointedMatrixSites

end

end KadisonKastler

end OAI
end

section
-- module Solutions.OAIQ075_KS.KadisonKastler_SpatialModularCoisometries
attribute [-instance] _root_.OAI.KadisonKastler.factorizationCyclicSpace_complete _root_.OAI.KadisonKastler.hilbertULiftInner _root_.OAI.KadisonKastler.normUltraproductCStarAlgebra _root_.OAI.KadisonKastler.normUltraproductNontrivial _root_.OAI.KadisonKastler.instMeasurableSpaceListNat_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace OAI

/-! # Modular coisometries after adjoining an arbitrary tensor factor

These are the concrete sequences used in the state-shifting argument.
Their scaling identity is for the modular conjugation of the full product,
so no tensor-product formula for that conjugation is assumed.
-/

namespace KadisonKastler

open Generator UnitalTomsWinter Filter
open scoped Topology

noncomputable section

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {Ω : H} {ξ : K}

namespace PointedMatrixSites

variable (S : PointedMatrixSites N ξ twoRatioSiteParameter)

include S in
theorem exists_spatial_scaling_conjugations_oai
    (hsep : Function.Injective (algebraVectorMap M Ω))
    (d : ModularConjugationData (spatialProductAlgebra M N) (tensorVector ξ Ω))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ (s : ℕ → ℝ) (w : ℕ → Algebra (spatialProductAlgebra M N)),
      Tendsto s atTop (𝓝 r) ∧
      (∀ n, 0 < s n ∧ s n < 1 ∧ w n*star (w n)=1 ∧
        StateScales (spatialProductAlgebra M N) (tensorVector ξ Ω) (s n) (w n).val) ∧
      (∀ (a : Algebra (spatialProductAlgebra M N)) (η : SpatialHilbert H K),
        Tendsto (fun n => (a*w n-w n*a).val η) atTop (𝓝 0)) ∧
      (∀ (a : Algebra (spatialProductAlgebra M N)) (η : SpatialHilbert H K),
        Tendsto (fun n => (w n*a*star (w n)).val η) atTop (𝓝 (a.val η))) := by
  choose s v hpos hlt hclose hco hscale using
    (fun n : ℕ => S.exists_scaling_coisometry_near hr hr1
      (show 0 < (1 : ℝ)/(n+1) by positivity))
  have hs : Tendsto s atTop (𝓝 r) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (hclose n).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hk.le)
  let w (n : ℕ) := spatialRightAlgebraHom M N (S.remoteCopy n (v n))
  have hw (n : ℕ) : w n*star (w n)=1 := by
    simp only [w,← map_star,← map_mul,hco,map_one]
  refine ⟨s,w,hs,?_,?_,?_⟩
  · intro n
    exact ⟨hpos n,hlt n,hw n,(S.remoteCopy_scales n (v n) (hscale n)).spatialRight⟩
  · intro a η
    exact S.spatial_remote_commutator_tendsto M Ω hsep s v hco hscale
      (fun n => (hlt n).le) a η
  · intro a η
    have hc : 0 < r/2 := by positivity
    have hc1 : r/2 ≤ 1 := by linarith
    have hcs : ∀ᶠ n in atTop, r/2 ≤ s n :=
      (hs.eventually (eventually_gt_nhds (show r/2 < r by linarith))).mono
        (fun _ h => h.le)
    have ht := S.spatial_remote_adjoint_commutator_tendsto M Ω hsep d s v hco hscale
      hc hc1 hcs a η
    have hn (n : ℕ) : ‖(w n*a*star (w n)-a).val η‖ ≤
        ‖(a*star (w n)-star (w n)*a).val η‖ :=
      coisometry_conjugation_error_le (w n) a (hw n) η
    have hz := squeeze_zero (fun n => norm_nonneg ((w n*a*star (w n)-a).val η)) hn
      (by simpa only [norm_zero] using ht.norm)
    have hout := (tendsto_zero_iff_norm_tendsto_zero.mpr hz).add_const (a.val η)
    simpa only [AddSubgroupClass.coe_sub,sub_apply,sub_add_cancel,zero_add] using hout

end PointedMatrixSites

end

end KadisonKastler

end OAI
end

theorem solution.{u} : type_of% @OAI.KadisonKastler.PointedMatrixSites.exists_spatial_scaling_conjugations_oai.{u} := @OAI.KadisonKastler.PointedMatrixSites.exists_spatial_scaling_conjugations_oai.{u}
