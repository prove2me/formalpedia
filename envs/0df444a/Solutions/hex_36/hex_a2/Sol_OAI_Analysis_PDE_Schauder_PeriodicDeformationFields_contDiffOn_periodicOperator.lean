-- Prove2me | solution 1 for OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.contDiffOn_periodicOperator
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:03:20.199182+00:00
-- url     : https://prove2.me/submissions/e6a221f0-4018-4ce5-a5fe-353b9a5b1750

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_fe.hex_c1.Def_OAIQ538LSB009

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Bilinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}

/-- Polynomial operations on Hölder fields are smooth in the Banach norm. -/
theorem contDiff_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : HolderMap X F α × HolderMap X G α ↦ HolderMap.bilinear hα L p.1 p.2) :=
  (HolderMap.bilinearCLM hα L).isBoundedBilinearMap.contDiff

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Polynomial
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

section ComplexProducts

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiff_listProduct (hα : 0 ≤ α) (l : List ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.listProduct hα l (fun i ↦ f i y)) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hp : ContDiff ℝ n (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))) :=
      (hf i).prodMk ih
    change ContDiff ℝ n ((fun p : HolderMap X ℂ α × HolderMap X ℂ α ↦
      HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) p.1 p.2) ∘
      (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))))
    exact (HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.mul ℝ ℂ) n).comp hp

theorem contDiff_finiteProduct (hα : 0 ≤ α) (s : Finset ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.finiteProduct hα s (fun i ↦ f i y)) :=
  HolderMap.contDiff_listProduct hα s.toList n hf

end ComplexProducts
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderLattice
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

omit [NormedSpace ℝ E] in
theorem continuous_zeroExtension_evaluation (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) := by
  by_cases hx : x ∈ K
  · simp only [boundedZeroExtension_apply _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) = fun _ ↦ 0 := by
      funext f
      simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
    rw [heq]
    exact continuous_const

omit [Fintype ι] in
theorem isClosed_latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeBCF (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    boundedZeroExtension f (e.symm ((e x).1 + (l : P), (e x).2)) = boundedZeroExtension f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (continuous_zeroExtension_evaluation _) (continuous_zeroExtension_evaluation x)

omit [Fintype ι] in
theorem isClosed_latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeHolder (K := K) (α := α) e b : Set (HolderMap K ℝ α)) :=
  (isClosed_latticeBCF e b).preimage OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous

instance instCompleteSpaceLatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (LatticeHolderSpace (K := K) (α := α) e b) :=
  (isClosed_latticeHolder (K := K) (α := α) e b).isComplete.completeSpace_coe

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Moore
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.LinearAlgebra.Moore

variable {X : Type*} [MetricSpace X] {α : ℝ}

theorem contDiff_pfaffianField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (pfaffianField (X := X) hα n) := by
  unfold pfaffianField
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_finiteProduct hα Finset.univ k (fun i ↦
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (skewEntryCLM n (σ (i, 0)) (σ (i, 1)))).contDiff)

theorem contDiff_mooreDetField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDetField (X := X) hα n) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM Complex.reCLM).contDiff.comp (contDiff_pfaffianField hα n k)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Operator_ClosedSubspace_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness can be checked after the isometric inclusion of a complete linear
subspace.  Closedness enters through limits of difference quotients, not through
any assumed differentiability of a choice of inverse. -/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u

variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_of_isometry (e : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, LinearIsometry.norm_map] using h

theorem exists_hasFDerivAt_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) D x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = D := by
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : D v ∈ e.toLinearMap.range := by
    apply hclosed.mem_of_tendsto (h.lim v tendsto_norm_atTop_atTop)
    exact Filter.Eventually.of_forall fun t : ℝ ↦
      ⟨t • (f (x + t⁻¹ • v) - f x), by simp⟩
  let L : E →L[ℝ] F := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict e.toLinearMap.range hmem)
  have heq : e.toContinuousLinearMap.comp L = D := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := e.equivRange.apply_symm_apply ⟨D v, hmem v⟩
    exact congrArg Subtype.val hv
  exact ⟨L, hasFDerivAt_of_isometry e (heq.symm ▸ h), heq⟩

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

section
-- module Solutions.OAIQ538LS.Normed_Operator_ClosedSubspace_CalculusClosedSubspace
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiffOn_nat_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S) (n : ℕ)
    (h : ContDiffOn ℝ n (fun x => e (f x)) S) : ContDiffOn ℝ n f S := by
  induction n generalizing F G with
  | zero =>
      change ContDiffOn ℝ 0 f S
      rw [contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
      apply e.isometry.isEmbedding.continuous_iff.mpr
      exact continuousOn_iff_continuous_domRestrict.mp h.continuousOn
  | succ n ih =>
      have hd x (hx : x ∈ S) : ∃ L : E →L[ℝ] F,
          HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = fderiv ℝ (fun y => e (f y)) x :=
        exists_hasFDerivAt_of_isometry e
          (((h x hx).contDiffAt (hS.mem_nhds hx)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).hasFDerivAt
      classical
      let L (x : E) : E →L[ℝ] F := if hx : x ∈ S then (hd x hx).choose else 0
      have hL x (hx : x ∈ S) : HasFDerivAt f (L x) x ∧
          e.toContinuousLinearMap.comp (L x) = fderiv ℝ (fun y => e (f y)) x := by
        simpa only [L,dite_eq_left hx] using (hd x hx).choose_spec
      have hD : ContDiffOn ℝ n (fderiv ℝ (fun y => e (f y))) S :=
        h.fderiv_of_isOpen hS (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hLC : ContDiffOn ℝ n L S := ih (postcompIsometry e) (hD.congr
        (fun x hx => (hL x hx).2))
      rw [show (↑(n+1) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
      exact ⟨by simp, L,hLC,fun x hx => (hL x hx).1.hasFDerivWithinAt⟩

theorem contDiffOn_infty_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S)
    (h : ContDiffOn ℝ ∞ (fun x => e (f x)) S) : ContDiffOn ℝ ∞ f S := by
  rw [contDiffOn_infty] at h ⊢
  exact fun n => contDiffOn_nat_of_isometry e hS n (h n)

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_TransformedHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Polynomial action of the first two derivatives of a coordinate map
on an unknown function's first two jets. All fields are evaluated at the
same point; no composition operator on a rough Hölder space is used. -/

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : ℝ}
local notation "D" => E →L[ℝ] ℝ
local notation "A" => E →L[ℝ] E
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ
local notation "K" => E →L[ℝ] E →L[ℝ] E

attribute [local instance] OAI.Analysis.PDE.Schauder.transformedDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedEndSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedMapSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.transformedMapSecondSpace
theorem contDiffOn_transformedHessianField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X A α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X K α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X D α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X H α}
    (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedHessianField hα (J y) (T y) (p y) (B y)) S := by
  have hright := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E E D) q).comp_contDiffOn (hB.prodMk hJ)
  have hleft := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp_contDiffOn hJ
  have hprincipal := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E D D) q).comp_contDiffOn (hleft.prodMk hright)
  have hpost := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp_contDiffOn hp
  have hcurvature := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E A D) q).comp_contDiffOn (hpost.prodMk hT)
  exact hprincipal.add hcurvature

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_TransformedBackground
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundEndSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundMapGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.backgroundMapSpace
theorem contDiffOn_transformedBackgroundMooreField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {B₀ : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α}
    {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hB₀ : ContDiffOn ℝ q B₀ S) (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedBackgroundMooreField hα (B₀ y) (J y) (T y) (p y) (B y)) S := by
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  have hH := hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB)
  have hQ := L.contDiff.comp_contDiffOn hH
  exact (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := X) hα n q).comp_contDiffOn hQ

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Operator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
variable {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}

attribute [local instance] OAI.Analysis.PDE.Schauder.deformationDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationEndSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationMapGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationMapSpace
theorem DeformationFields.contDiffOn_mooreOperator
    (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α) :
    ContDiffOn ℝ ∞ (C.mooreOperator hα D₁ D₂) {p | p.1 ∈ I} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.background p.1) {p | p.1 ∈ I} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.jacobian p.1) {p | p.1 ∈ I} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.curvature p.1) {p | p.1 ∈ I} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.source p.1) {p | p.1 ∈ I} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₁ p.2) {p | p.1 ∈ I} :=
    (D₁.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₂ p.2) {p | p.1 ∈ I} :=
    (D₂.contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_transformedBackgroundMooreField hα hB₀ hJ hT hp hB).sub hF

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_DeformationOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

theorem PeriodicDeformationFields.coe_periodicOperator
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : ℝ × OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hp : p.1 ∈ I) :
    (C.periodicOperator J hr hα p).val = C.fields.mooreOperator hα J.first J.second p := by
  simp only [PeriodicDeformationFields.periodicOperator,dite_eq_left hp]

theorem PeriodicDeformationFields.contDiffOn_periodicOperator_oai
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (hI : IsOpen I) :
    ContDiffOn ℝ ∞ (C.periodicOperator J hr hα) {p | p.1 ∈ I} := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiffOn_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ
    (hI.preimage continuous_fst)
  exact (C.fields.contDiffOn_mooreOperator hα J.first J.second).congr
    (fun p hp => C.coe_periodicOperator J hr hα p hp)

end OAI.Analysis.PDE.Schauder
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.contDiffOn_periodicOperator_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.contDiffOn_periodicOperator_oai.{u_1, u_2, u_3}
