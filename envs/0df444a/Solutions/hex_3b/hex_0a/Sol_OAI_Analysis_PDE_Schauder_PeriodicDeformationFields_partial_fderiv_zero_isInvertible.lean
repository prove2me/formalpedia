-- Prove2me | solution 1 for OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:03:23.721957+00:00
-- url     : https://prove2.me/submissions/571cd870-a1f4-4b8a-b716-0ea9685200a4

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
import Definitions.hex_91.hex_82.Def_OAIQ538LSB008
import Definitions.hex_fe.hex_c1.Def_OAIQ538LSB009
import Definitions.hex_1a.hex_7c.Def_OAIQ538LSB010
import Theorems.hex_46.hex_f3.Thm_OAI_Analysis_PDE_Schauder_PeriodicDeformationFields_coe_partial_fderiv_zero

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Bilinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem contDiff_nat_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} (n : ℕ)
    (h : ContDiff ℝ n (fun x ↦ e (f x))) : ContDiff ℝ n f := by
  induction n generalizing F G with
  | zero =>
    exact contDiff_zero.mpr (e.isometry.isEmbedding.continuous_iff.mpr h.continuous)
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h
    choose L hL heq using fun x ↦ exists_hasFDerivAt_of_isometry e (hd x)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨L, ?_, hL⟩
    apply ih (postcompIsometry e)
    simpa only [postcompIsometry_apply, heq] using hD

theorem contDiff_infty_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F}
    (h : ContDiff ℝ ∞ (fun x ↦ e (f x))) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty] at h ⊢
  exact fun n ↦ contDiff_nat_of_isometry e n (h n)

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderNonlinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Dirichlet.nonlinearC2NormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.nonlinearC2NormedSpace
local instance nonlinearC2Module_rb2df3a_1 : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance nonlinearC2BoundedSMul_rb2df3a_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance nonlinearC2ContinuousSMul_rb2df3a_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem contDiff_mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDirichletOperator (hΩK := hΩK) hα e) :=
  (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField hα m k).comp (quaternionHessianField hΩK α e).contDiff

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2NormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2NormedSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2Module
local instance periodicC2BoundedSMul_rb2df3a_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance periodicC2ContinuousSMul_rb2df3a_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
/-- The actual periodic nonlinear operator is smooth into the closed periodic
Hölder space, not merely after forgetting periodicity. -/
theorem contDiff_periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))) :
    ContDiff ℝ ∞ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiff_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
    (hΩK := hΩK) (α := α) e b ↦ mooreDirichletOperator hα slots (v + u.val))
  let inclusion : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hin : ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
      (hΩK := hΩK) (α := α) e b ↦ v + inclusion u) :=
    contDiff_const.add inclusion.contDiff
  exact (contDiff_mooreDirichletOperator hα slots ∞).comp hin

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderSubtypeDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The derivative of a map restricted between linear subspaces is the
ambient derivative, after applying the two inclusion maps. -/
theorem derivative_commuting_inclusions
    {X Y E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : X →L[ℝ] E) (j : Y →L[ℝ] G)
    (F : X → Y) (H : E → G) (v : E) (u w : X)
    (hF : DifferentiableAt ℝ F u) (hH : DifferentiableAt ℝ H (v + i u))
    (heq : ∀ z, j (F z) = H (v + i z)) :
    j (fderiv ℝ F u w) = fderiv ℝ H (v + i u) (i w) := by
  have hleft : HasFDerivAt (fun z ↦ j (F z)) (j.comp (fderiv ℝ F u)) u :=
    j.hasFDerivAt.comp u hF.hasFDerivAt
  have hin : HasFDerivAt (fun z ↦ v + i z) i u := i.hasFDerivAt.const_add v
  have hright : HasFDerivAt (fun z ↦ j (F z))
      ((fderiv ℝ H (v + i u)).comp i) u := by
    simp_rw [heq]
    exact hH.hasFDerivAt.comp u hin
  exact congrArg (fun T : X →L[ℝ] G ↦ T w) (hleft.unique hright)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

attribute [local instance] OAI.Analysis.PDE.Dirichlet.derivativeC2NormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.derivativeC2NormedSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.derivativeC2Module
local instance derivativeC2BoundedSMul_rb2df3a_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance derivativeC2ContinuousSMul_rb2df3a_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
/-- Forgetting the periodic codomain after differentiation gives exactly the
ambient derivative applied to the inclusion of the periodic Dirichlet
direction. Both subtype restrictions are accounted for. -/
theorem fderiv_periodicMooreDirichletOperator_coe
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (mooreDirichletOperator hα slots) (v + u.val) w.val := by
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b
  let iX : X →L[ℝ] OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  let iY : Y →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α := (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := K) (α := α) e b).subtypeL
  let F : X → Y := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : DifferentiableAt ℝ F u :=
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).differentiable
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) u
  have hout : DifferentiableAt ℝ (mooreDirichletOperator hα slots) (v + u.val) :=
    (contDiff_mooreDirichletOperator hα slots 1).differentiable (by norm_num) _
  exact derivative_commuting_inclusions iX iY F (mooreDirichletOperator hα slots)
    v u w hF hout (fun _ ↦ rfl)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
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
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α

attribute [local instance] OAI.Analysis.PDE.Schauder.inverseDualGroup
local instance inverseDualSpace_rb2df3a_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseSecondGroup_rb2df3a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSecondSpace_rb2df3a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.inverseC2Group
local instance inverseC2Space_rb2df3a_1 : NormedSpace ℝ H := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.inverseC2Module
attribute [local instance] OAI.Analysis.PDE.Schauder.inverseC2AddZero
local instance inverseC2Bounded_rb2df3a_1 : IsBoundedSMul ℝ H := NormedSpace.toIsBoundedSMul
local instance inverseC2Continuous_rb2df3a_1 : ContinuousSMul ℝ H := IsBoundedSMul.continuousSMul
/-- The transformed operator has exactly the original linearization. This
identity assumes only the actual C2 Holder jets, not C3 regularity. -/
theorem PeriodicDeformationFields.partial_fderiv_zero
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : H) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : X) (hbase : C.fields.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (C.periodicOperator J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ X) =
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.coe_partial_fderiv_zero J hr hα hI h0 hΦ g v₀ w hbase
  have hright := OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_coe
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg (0 : X) w
  have heq : g + (0 : X).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : H => fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) z w.val) heq).symm.trans
      hright.symm)

theorem PeriodicDeformationFields.partial_fderiv_zero_isInvertible_oai
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : H) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : X) (hbase : C.fields.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (hinv : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.periodicOperator J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)).IsInvertible := by
  rw [C.partial_fderiv_zero J hr hα hI h0 hΦ hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv

end OAI.Analysis.PDE.Schauder
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible_oai.{u_1, u_2, u_3}
