-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:18:22.651948+00:00
-- url     : https://prove2.me/submissions/a6f2655a-1f75-4a27-8967-ac351e5b0aea

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007
import Theorems.hex_00.hex_25.Thm_OAI_Analysis_PDE_Elliptic_exists_uniform_fourth_holder_of_operator

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual third Fréchet derivatives and the derivative of the quaternionic Hessian. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The derivative of the gradient is the Riesz representative of the
genuine second Fréchet derivative. -/
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order chain rule in the real Hessian-operator form. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w

theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w

/-- The principal part transforms by Jacobian congruence; the remaining
term is exactly the old operator applied to the frozen differential of u
acting on the coordinate map. -/
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InversePullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he

theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]

theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]

theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LocalExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localization of the boundary estimate. No extension of a solution or its
equation through the artificial outer edge of a chart is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ellipticTrace_congr_germ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : ellipticTrace A f x = ellipticTrace A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [ellipticTrace, hgrad.fderiv_eq (𝕜 := ℝ)]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order commutator for a variable tangent vector field. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT

end Calculus

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w

theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm

theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Correction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The lower-order term in a tangent-field normal derivative is genuinely
Lipschitz under the already available C² bounds. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem second_fderiv_norm_le_iterated {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

end Norms

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Fields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate tangent fields are pushed forward by the genuine boundary chart.
Their differentiated scalar fields are exactly mixed derivatives in flat coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiff_chartTangentField {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (chartTangentField F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
theorem chart_field_comp {F P : E → E} {u : E → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (e z : E)
    (hinv : P (F z) = z) :
    fieldDerivative u (chartTangentField F P e) (F z) =
      fderiv ℝ (fun y => u (F y)) z e := by
  rw [show fderiv ℝ (fun y => u (F y)) z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) from
      ((hu (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv]
  simp only [fieldDerivative, chartTangentField, hinv, ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ E] in
theorem chart_field_normal_eq {F P : E → E} {u : E → ℝ}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (e v z : E) (hinv : (fun y => P (F y)) =ᶠ[𝓝 z] id) :
    chartFieldNormal u (chartTangentField F P e) F v z =
      fderiv ℝ (fderiv ℝ (fun y => u (F y))) z v e := by
  have hT := contDiff_chartTangentField hF hP e
  have hW : ContDiff ℝ 2 (fieldDerivative u (chartTangentField F P e)) :=
    contDiff_fieldDerivative hu hT (by norm_num)
  have hcomp : (fun y => fieldDerivative u (chartTangentField F P e) (F y)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun q => u (F q)) y e) := by
    filter_upwards [hinv] with y hy
    exact chart_field_comp (hF.differentiable (by norm_num))
      (hu.differentiable (by norm_num)) e y hy
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  have hl : fderiv ℝ (fun y => fieldDerivative u (chartTangentField F P e) (F y)) z =
      (fderiv ℝ (fieldDerivative u (chartTangentField F P e)) (F z)).comp (fderiv ℝ F z) :=
    ((hW.differentiable (by norm_num) (F z)).hasFDerivAt.comp z
      (hF.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hUF : ContDiff ℝ 3 (fun y => u (F y)) := hu.comp hF
  have hDUF : ContDiff ℝ 2 (fderiv ℝ (fun y => u (F y))) := hUF.fderiv_right (by norm_num)
  have hr := ((hDUF.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z)).fderiv
  rw [hl, hr] at hder
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hder
  simpa [chartFieldNormal] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_TangentChartDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact local conversion between twice differentiating in the extended
periodic tangent fields and the corresponding coordinate second derivative. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem twice_fieldDerivative_eq_chart_second
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G z) =
      fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z w v := by
  have he : OAI.Analysis.PDE.Elliptic.fieldDerivative u T =ᶠ[𝓝 (G z)]
      OAI.Analysis.PDE.Elliptic.fieldDerivative u (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) := by
    filter_upwards [hT] with y hy
    simp only [OAI.Analysis.PDE.Elliptic.fieldDerivative, hy]
  change fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) (G z) (S (G z)) = _
  rw [he.fderiv_eq, hS.eq_of_nhds]
  simpa only [OAI.Analysis.PDE.Elliptic.chartFieldNormal, OAI.Analysis.PDE.Elliptic.chartTangentField, hinv.eq_of_nhds, id_eq] using
    OAI.Analysis.PDE.Elliptic.chart_field_normal_eq hG hP hu v w z hinv

omit [FiniteDimensional ℝ E] in
theorem twice_fieldDerivative_chart_germ
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    (fun y ↦ OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G y)) =ᶠ[𝓝 z]
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun x ↦ u (G x))) y w v) := by
  have hTn := (hG.continuous.tendsto z).eventually hT.eventuallyEq_nhds
  have hSn := (hG.continuous.tendsto z).eventually hS.eventuallyEq_nhds
  filter_upwards [hinv.eventuallyEq_nhds, hTn, hSn] with y hy hTy hSy
  exact twice_fieldDerivative_eq_chart_second hG hP hu v w y hy hTy hSy

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_HolderPullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder pullback by a fixed Lipschitz coordinate map. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem exists_holder_lipschitz_pullback (hα : 0 ≤ α)
    (f : HolderMap Y F α) (g : X → Y) (hg : Continuous g)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, dist (g x) (g y) ≤ L*dist x y) :
    ∃ P : HolderMap X F α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ∧
      ‖P‖ ≤ max 1 (L^α)*‖f‖ := by
  let b : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hg)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x))
  have hh (x y : X) : ‖b x-b y‖ ≤ (L^α*‖f‖)*dist x y^α := by
    calc
      _ ≤ ‖f‖*dist (g x) (g y)^α := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)
      _ ≤ ‖f‖*(L*dist x y)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hLip x y) hα) (norm_nonneg f)
      _ = _ := by rw [Real.mul_rpow hL dist_nonneg]; ring
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (by positivity) hh).trans
  have hbn : ‖b‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg f) _
  exact (max_le_max hbn le_rfl).trans_eq
    (by rw [max_mul_of_nonneg _ _ (norm_nonneg f), one_mul])

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Recovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal-normal recovery is stable under a bounded inverse chart and an
explicit lower-order change-of-coordinate error. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith

theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Curvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The curvature term in the Hessian chain rule is Lipschitz using only
two derivatives of the solution and three derivatives of the fixed chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_norm_le_of_inner_unit (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw

theorem chartCurvature_inner {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (chartCurvature u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [chartCurvature, inner_fderiv_gradient_at hL.contDiffAt,
    second_fderiv_linear_comp _ hG.contDiffAt]

theorem chartCurvature_difference {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply operator_norm_le_of_inner_unit _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, chartCurvature_inner hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))

attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions
omit [FiniteDimensional ℝ E] in
theorem third_fderiv_norm_le_iterated {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := second_fderiv_norm_le_iterated (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Error
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FixedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform ellipticity in boundary coordinates is derived from the actual
inverse Jacobians. Only the original physical operator bounds are inputs. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- A fixed smooth coordinate change preserves the original Hölder
exponent and the linear size of the coefficient norm. -/
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Curvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondSpace
/-- The lower-order Hessian chart error is linear in the solution's
lower-jet bound; the chart constants are kept separate. -/
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith

theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of the Newtonian convolution on the compact smooth data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_HolderPullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Isometric pullback of the actual Hölder Banach spaces. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationCurvature
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart estimate on any bounded convex set. `D` records only the
fixed conversion from Lipschitz differences to exponent `α`. -/
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature u G y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature u G x-OAI.Analysis.PDE.Elliptic.chartCurvature u G y) := by abel
    rw [hid]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- Uniform first-derivative control for a composition. -/
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity

attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstSpace
/-- Analytic chart estimate before any closed-domain jet is supplied. -/
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T] <;> positivity
  have hH : 0 ≤ H := by dsimp [H] <;> positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B] <;> positivity
  have hb₀ : 1 ≤ B := by dsimp [B] <;> nlinarith
  have hb₁ : L ≤ B := by dsimp [B] <;> nlinarith
  have hb₂ : T ≤ B := by dsimp [B] <;> nlinarith
  have hbH : H ≤ B := by dsimp [B] <;> nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B] <;> nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B] <;> nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))

/-- A fixed C³ chart sends exact closed-domain jets to bounded local
Hölder jets. The constant is chosen before the solution or its norm. -/
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L] <;> linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LowerJetHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual local derivative bounds as Hölder fields. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderFirstGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderFirstSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderSecondGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderSecondSpace
theorem exists_lower_jet_holder {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M) :
    ∃ (D : HolderMap S (E →L[ℝ] ℝ) α) (H : HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x) ∧
      ‖D‖ ≤ M ∧ ‖H‖ ≤ M := by
  obtain ⟨D, hD, hDn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).continuousOn hb.first hb.first_sub
  have h₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨H, hH, hHn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ (fderiv ℝ u))
    (h₁.continuous_fderiv one_ne_zero).continuousOn hb.second hb.second_sub
  exact ⟨D, H, hD, hH, hDn, hHn⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoordinateTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedSpace
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd

attribute [local instance] OAI.Analysis.PDE.Dirichlet.instNormedSpaceRealContinuousLinearMapId_solutions_2
theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e A B h)
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm

theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

theorem norm_second_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometryEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)

@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)

theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]

theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)

section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The genuine Hessian operator transforms by the same isometric conjugation. -/
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _

/-- Exact transport of the actual nondivergence elliptic equation. -/
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (e x) := by
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]

end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Drift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]

/-- The transformed nondivergence equation has a genuine first-order
drift whose coefficients involve no derivatives of the original A. -/
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the lower-order commutator. The coefficient
and solution enter only through their existing C^α first and second jets. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder InnerProductSpace

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

omit [FiniteDimensional ℝ E] in
theorem holderEvaluate_norm_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖holderEvaluate A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_DoubleTangentChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleTangent1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleTangent2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.doubleTangent2Space
/-- A closed C²,α jet of the genuine twice-tangential derivative gives
the flat-coordinate second-derivative Hölder field needed for normal
reconstruction. The transport constant depends only on the fixed chart. -/
theorem exists_double_tangent_chart_holder
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (u : E → ℝ) (T W : E → E),
      ContDiff ℝ 4 u → ContDiff ℝ 3 T → ContDiff ℝ 2 W →
      ∀ v w : E,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ S, T =ᶠ[𝓝 (G z)] chartTangentField G P v) →
      (∀ z ∈ S, W =ᶠ[𝓝 (G z)] chartTangentField G P w) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u T) W x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ (fieldDerivative (fieldDerivative u T) W) x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
        fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) →
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w)) x) ∧
        ‖H‖ ≤ C*‖U‖ := by
  obtain ⟨C,hC,hchart⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hSc hGK
    (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro u T W hu hT hW v w hinv hTg hWg U hU₀ hU₁ hU₂
  let q := fieldDerivative (fieldDerivative u T) W
  have hq₁ : ContDiff ℝ 3 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hq : ContDiff ℝ 2 q := contDiff_fieldDerivative hq₁ hW (by norm_num)
  have hb := hchart q hq U hU₀ hU₁ hU₂
  obtain ⟨D,H,_,hH,_,hHn⟩ := OAI.Analysis.Normed.Function.Holder.exists_lower_jet_holder hα (mul_nonneg hC.le (norm_nonneg U))
    (q ∘ G) (hq.comp (hG.of_le (by norm_num))) hb
  refine ⟨H,?_,hHn⟩
  intro x
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ hG hP (hu.of_le (by norm_num)) v w (x : E)
    (hinv x x.property) (hTg x x.property) (hWg x x.property)
  have huG : ContDiff ℝ 2 (u ∘ G) := (hu.of_le (by norm_num)).comp (hG.of_le (by norm_num))
  have he' : (q ∘ G) =ᶠ[𝓝 (x : E)] OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w := by
    filter_upwards [he] with y hy
    change fieldDerivative (fieldDerivative u T) W (G y) = _
    rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice huG]
    exact hy
  exact (hH x).trans he'.fderiv.fderiv_eq

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_HolderComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite directional Hölder estimates control the full derivative tensor. -/

noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x := by
  ext i j
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v i j x
  rw [he, OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt v i j] at ht

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFourthSpace
theorem HasFourthHolderBound.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : HasFourthHolderBound S α u M) (hMN : M ≤ N) : HasFourthHolderBound S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthTensorThirdSpace
/-- Differentiation in a fixed direction commutes with the full third
derivative of a C⁴ function. Only four derivatives are needed. -/
theorem fourth_derivative_directional_third
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v) =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) := by
    funext y
    exact OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u (hu.of_le (by norm_num)) y v
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_clm_apply ((h₃.differentiable (by norm_num)) x) (differentiableAt_const v)] at hd
  have hc : fderiv ℝ (fun _ : E => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hc, ContinuousLinearMap.comp_zero, zero_add] at hd
  ext w a b
  have hs := ((h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq v w
  have hvw := congrArg (fun L => L w a b) hd
  exact (congrArg (fun L => L a b) hs).trans hvw

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient bound for a fixed smooth chart is chosen before the
coefficient field. In particular it requires only its Hölder norm, not
derivatives or smoothness of the field. -/
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C] <;> nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Trace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp <;> ring

theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))

theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))

/-- A quantitative C^α bound for the first-order chart drift, using
only C^α control of the principal coefficient and Lipschitz fixed tensors. -/
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_DriftHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondSpace
/-- The first-order term created by flattening a smooth boundary has a
uniform C^α bound linear in the original C^α coefficient norm. No
derivatives of the coefficient enter the bound. -/
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C] <;> nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C] <;> linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartSource
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource1Space
omit [FiniteDimensional ℝ E] in
theorem double_directional_fderiv {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (v w x h : E) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w) x h =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x h w v := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w =
      fun y => fderiv ℝ (fderiv ℝ u) y w v := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) w v y
  rw [he]
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h2 := h1.clm_apply (hasFDerivAt_const v x)
  rw [h2.fderiv]
  simp

variable {X : Type*} [MetricSpace X] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthSource3Space
omit [FiniteDimensional ℝ E] in
theorem holderDoubleDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderDoubleDirectionalDrift hα D V v w‖ ≤ 2*‖D‖*‖V‖ := by
  exact (holderEvaluate_norm_le _ hv).trans
    ((holderEvaluate_norm_le _ hw).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα D V))

/-- Transport an actual second-field equation into a coordinate equation.
The only additional source is the lower-order drift, controlled by D³f. -/
theorem exists_double_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 2 G)
    (hP : ContDiff ℝ 1 P) {q f : E → ℝ} (hq : ContDiff ℝ 2 q)
    (hf : ContDiff ℝ 3 f) {S : Set E} (hα : 0 ≤ α)
    (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S, (q ∘ G) =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = ellipticTrace A q (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  refine ⟨F + holderDoubleDirectionalDrift hα D V v w, ?_, ?_⟩
  · intro x
    have hg := heq x x.property
    rw [← ellipticTrace_congr_germ _ hg]
    have ht := ellipticTrace_inverse_chart_with_drift A
      (hP.differentiable (by norm_num) (G x)) hG.contDiffAt hq.contDiffAt
      (hinv x x.property)
    change ellipticTrace _ (fun y => q (G y)) x = _
    rw [ht]
    change ellipticTrace A q (G x) + fderiv ℝ (q ∘ G) x
      (inverseChartDrift A G P x) = _
    rw [hg.fderiv_eq, double_directional_fderiv hf]
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) w v
    rw [hF,hD,hV]
  · exact (norm_add_le _ _).trans (add_le_add le_rfl
      (holderDoubleDirectionalDrift_norm_le hα D V hv hw))

/-- Specialization to the actual twice differentiated physical potential.
The chart fields may be normal: tangency is needed for boundary estimates,
but not for this equation or its lower-jet source bound. -/
theorem exists_double_field_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G)
    (hP : ContDiff ℝ 3 P) {u : E → ℝ} (hu : ContDiff ℝ 4 u)
    {T W : E → E} (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {S : Set E} (hα : 0 ≤ α) (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hTg : ∀ x ∈ S, T =ᶠ[𝓝 (G x)] chartTangentField G P v)
    (hWg : ∀ x ∈ S, W =ᶠ[𝓝 (G x)] chartTangentField G P w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x =
      ellipticTrace A (fieldDerivative (fieldDerivative u T) W) (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  have hq : ContDiff ℝ 2 (fieldDerivative (fieldDerivative u T) W) :=
    contDiff_fieldDerivative (contDiff_fieldDerivative hu hT (by norm_num)) hW (by norm_num)
  apply exists_double_chart_source A (hG.of_le (by norm_num)) (hP.of_le (by norm_num))
    hq ((hu.comp hG).of_le (by norm_num)) hα v w hv hw hinv ?_ F D V hF hD hV
  intro x hx
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ (hG.of_le (by norm_num)) hP
    (hu.of_le (by norm_num)) v w x (hinv x hx) (hTg x hx) (hWg x hx)
  filter_upwards [he] with y hy
  change fieldDerivative (fieldDerivative u T) W (G y) = _
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice ((hu.comp hG).of_le (by norm_num))]
  exact hy

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem directional_isometry_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v = (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) ∘ e := by
  funext x
  exact OAI.Analysis.PDE.Dirichlet.fderiv_isometry_comp e u hu x v

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_FourthCoordinateSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem double_directional_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (v w : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w =
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) ∘ e := by
  rw [directional_isometry_comp e u (hu.differentiable (by norm_num)),
    directional_isometry_comp e (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v))
      ((OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 1) (by norm_num) _).differentiable (by norm_num))]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The true twice-coordinate equation and its source norm survive the
orthonormal coordinate change used to single out a normal direction. -/
theorem exists_double_equation_isometry (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (v w : E) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (heq : ∀ x : S, OAI.Analysis.PDE.Elliptic.ellipticTrace A
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) ℝ α, ‖Q‖ ≤ ‖R‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (e y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x := by
  let g : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simpa only [g,Subtype.dist_eq] using e.isometry.dist_eq (x : E) (y : E)
  refine ⟨holderIsometricPullback hα g hg R, norm_holderIsometricPullback_le hα g hg R, ?_⟩
  intro x
  rw [double_directional_isometry_comp e u (hu.of_le (by norm_num)),
    OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e A _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _)]
  exact heq (g x)

attribute [local instance] OAI.Analysis.PDE.Schauder.fourthCoordinateF1Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthCoordinateF1Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthCoordinateF2Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthCoordinateF2Space
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The Hessian of a twice-tangential field has the same Hölder bound in
orthonormal coordinates; C² regularity of that field suffices. -/
theorem exists_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (q : F → ℝ) (hq : ContDiff ℝ 2 q) {S : Set F} {α : ℝ} (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ q) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (q ∘ e)) x) ∧ ‖H‖ ≤ ‖B‖ := by
  have hq' : ContDiff ℝ 1 (fderiv ℝ (q ∘ e)) :=
    (hq.comp e.contDiff).fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα (norm_nonneg B) _
    (hq'.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp e q hq, ← hB ⟨e x,hx⟩]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B _
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_sub_isometry_comp e q hq, ← hB ⟨e x,hx⟩, ← hB ⟨e y,hy⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B ⟨e x,hx⟩ ⟨e y,hy⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_ThirdIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Schauder.isoFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.isoFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.isoSecondSpace
theorem trilinear_norm_le_of_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w z, ‖T v w z‖ ≤ C*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro v
  apply (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro w
  exact (T v w).opNorm_le_bound (by positivity) (h v w)

attribute [local instance] OAI.Analysis.PDE.Schauder.isoSecondGroup
theorem trilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply trilinear_norm_le_of_apply T (norm_nonneg _)
  intro v w z
  rw [h]
  calc
    _ ≤ ‖U (e v) (e w)‖*‖e z‖ := (U (e v) (e w)).le_opNorm (e z)
    _ ≤ (‖U (e v)‖*‖e w‖)*‖e z‖ :=
      mul_le_mul_of_nonneg_right ((U (e v)).le_opNorm (e w)) (norm_nonneg _)
    _ ≤ ((‖U‖*‖e v‖)*‖e w‖)*‖e z‖ := by
      gcongr
      exact U.le_opNorm (e v)
    _ = _ := by simp only [e.norm_map]

theorem third_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) v]
  have hh := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between _
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v))
    e.toContinuousLinearEquiv.toContinuousLinearMap x w z
  simpa only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu] using! hh

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_FourthIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Schauder.fourthIso1Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthIso1Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthIso2Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthIso2Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthIso3Space
theorem quadrilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply T.opNorm_le_bound (norm_nonneg U)
  intro q
  calc
    ‖T q‖ ≤ ‖U (e q)‖ := trilinear_norm_le_isometric_pullback e (T q) (U (e q)) (h q)
    _ ≤ ‖U‖*‖e q‖ := U.le_opNorm (e q)
    _ = ‖U‖*‖q‖ := by rw [e.norm_map]

theorem quadrilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (quadrilinear_norm_le_isometric_pullback e T U h)
  apply quadrilinear_norm_le_isometric_pullback e.symm U T
  intro q v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (h (e.symm q) (e.symm v) (e.symm w) (e.symm z)).symm

theorem fourth_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x q v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x) (e q) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) q]
  rw [third_fderiv_isometry_comp e _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e q))]
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third u hu]

theorem norm_fourth_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)‖ :=
  quadrilinear_norm_eq_isometric_pullback e _ _ (fourth_fderiv_isometry_comp e u hu x)

theorem norm_fourth_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e y)‖ := by
  apply quadrilinear_norm_eq_isometric_pullback e
  intro q v w z
  simp only [sub_apply,fourth_fderiv_isometry_comp e u hu]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_FourthHolderTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport1Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport1Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport2Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport2Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport3Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport3Space
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport4Group
attribute [local instance] OAI.Analysis.PDE.Schauder.fourthTransport4Space
/-- The full fourth-order Hölder estimate is unchanged by an isometry.
No fifth derivative is required. -/
theorem fourth_holder_isometry (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α M : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (h : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound K α u M) :
    OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (e ⁻¹' K) α (u ∘ e) M := by
  obtain ⟨T,hT,hTn⟩ := h
  have hM : 0 ≤ M := (norm_nonneg T).trans hTn
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ (u ∘ e)) := (hu.comp e.contDiff).fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u ∘ e))) := hu₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) := hu₂.fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα hM _
    (hu₃.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [norm_fourth_isometry_comp e u hu,← hT ⟨e x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro x hx y hy
    rw [norm_fourth_sub_isometry_comp e u hu,← hT ⟨e x,hx⟩,← hT ⟨e y,hy⟩]
    have hh := (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨e x,hx⟩ ⟨e y,hy⟩).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using hh

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_IsometryRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Isometric conjugation preserves the actual coefficient Hölder norm. -/
theorem exists_operator_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (a : F → F →L[ℝ] F)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F) α)
    (hA : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) :
    ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E) α, ‖B‖ ≤ ‖A‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e x)) := by
  let ι : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : (e ⁻¹' S) → E →L[ℝ] E := fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))
  have hf : Continuous f :=
    continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous.comp hι).clm_comp continuous_const)
  have hn (x : e ⁻¹' S) : ‖f x‖ ≤ ‖A‖ := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))‖ ≤ _
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A _
  have hh (x y : e ⁻¹' S) : ‖f x-f y‖ ≤ ‖A‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e _-OAI.Analysis.PDE.Dirichlet.isometryConjugate e _‖ ≤ _
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι,Subtype.dist_eq,e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A (ι x) (ι y)
  let v := BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖A‖ hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh,?_,?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg A) hh).trans
    exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf (norm_nonneg A) hn) le_rfl
  · intro x
    change OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x)) = _
    rw [hA]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem exists_double_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 4 u) (v w : E) {S : Set F} {α : ℝ}
    (hα : 0 ≤ α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w))) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ ‖B‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w)) x := by
  have hq : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (by norm_num) _
  obtain ⟨H,hH,hHn⟩ := OAI.Analysis.PDE.Schauder.exists_second_holder_isometry e _ hq hα B hB
  refine ⟨H,hHn,?_⟩
  intro x
  rw [OAI.Analysis.PDE.Schauder.double_directional_isometry_comp e u (hu.of_le (by norm_num))]
  exact hH x

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

/-- Normal fourth-order recovery is intrinsic: any orthonormal coordinate
frame in the physical space has the same estimate as the Euclidean frame. -/
theorem exists_uniform_fourth_holder_in_frame
    (e : X ≃ₗᵢ[ℝ] E) {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set E) (u : E → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : E → E →L[ℝ] E) (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
        (R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : Fin m × Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single j 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (e (EuclideanSpace.single k 1)))
        (e (EuclideanSpace.single k 1))) →
      (∀ i (x : S), ellipticTrace a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single k 1))) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_operator (m := m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨A',hA'n,hA'⟩ := exists_operator_holder_isometry e hα a A hA
  have hRex (i : Fin m) := OAI.Analysis.PDE.Schauder.exists_double_equation_isometry e a u hu hα
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (R i) (heq i)
  choose R' hR'n hR' using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (X →L[ℝ] X →L[ℝ] ℝ) α, ‖H‖ ≤ M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) (EuclideanSpace.single p.1 1))
            (EuclideanSpace.single p.2 1))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨H,hHn,hH⟩ := exists_double_second_holder_isometry e u hu
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) hα (B p)
      (hB p.1 hi p.2 hj)
    exact ⟨H,hHn.trans (hBn p.1 hi p.2 hj),fun _ _ => hH⟩
  choose B' hB'n hB' using hBex
  have hflat := hrecover (e ⁻¹' S) (u ∘ e) (hu.comp e.contDiff) k
    (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e y))) A' R' B' hA' (hA'n.trans hAn)
    (fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ (hsym ⟨e x,x.property⟩))
    (fun i hi j hj => hB' (i,j) hi hj) M Q hM hQ
    (fun i _ j _ => hB'n (i,j)) (fun i => (hR'n i).trans (hRn i))
    (fun x => by rw [OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate]; exact hpos ⟨e x,x.property⟩) hR'
  have hphys := OAI.Analysis.PDE.Schauder.fourth_holder_isometry e.symm hα (u ∘ e) (hu.comp e.contDiff) hflat
  have hset : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  have hfun : (u ∘ e) ∘ e.symm = u := by funext x; simp
  rw [hset,hfun] at hphys
  exact hphys

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ChartAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

theorem pullback_operator_isSymmetric (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthAssembly2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthAssembly2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthAssembly3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthAssembly3Space
/-- Full fourth-order chart control from the genuine twice-tangential
Dirichlet estimates and the genuine normal differentiated equations.
Only the third jet occurs in the chart drift. All constants precede u. -/
theorem exists_fourth_chart_bound
    (e : X ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α μ N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (Ac : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Ac x =
        pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) → ‖Ac‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x : S, μ ≤ inner ℝ
        (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
          (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1))) →
      ∀ (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) →
      ∀ M Q : ℝ, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ i, ‖F i‖ ≤ Q) →
      (∀ i (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) (G x)) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+2*‖D‖*‖V‖)) := by
  classical
  obtain ⟨Ct,hCt,hchart⟩ := exists_double_tangent_chart_holder
    (hG.of_le (by norm_num)) hP hS hSc hGK (hΩK := hΩK) hα hα1
  obtain ⟨Cr,hCr,hrecover⟩ := exists_uniform_fourth_holder_in_frame e hα hμ hN
  refine ⟨Cr*(Ct+1),mul_pos hCr (by linarith),?_⟩
  intro u hu T hT k hinv hTg A Ac hAc hAcn hsym hpos D V hD hV M Q hM hQ hjets F hFn hF
  have hv (i : Fin m) : ‖e (EuclideanSpace.single i 1)‖ ≤ 1 := by simp
  have hRex (i : Fin m) := exists_double_field_chart_source A hG hP hu
    (hT i) ((hT k).of_le (by norm_num)) hα
    (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single k 1)) (hv i) (hv k)
    hinv (hTg i) (hTg k) (F i) D V (hF i) hD hV
  choose R hR hRn using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ Ct*M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) (e (EuclideanSpace.single p.1 1)))
            (e (EuclideanSpace.single p.2 1)))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨U,hUn,hU₀,hU₁,hU₂⟩ := hjets p.1 hi p.2 hj
    obtain ⟨H,hH,hHn⟩ := hchart u (T p.1) (T p.2) hu (hT p.1)
      ((hT p.2).of_le (by norm_num))
      (e (EuclideanSpace.single p.1 1)) (e (EuclideanSpace.single p.2 1))
      hinv (hTg p.1) (hTg p.2) U hU₀ hU₁ hU₂
    exact ⟨H,hHn.trans (mul_le_mul_of_nonneg_left hUn hCt.le),fun _ _ => hH⟩
  choose B hBn hB using hBex
  have hQ' : 0 ≤ Q+2*‖D‖*‖V‖ := by positivity
  have hbound := hrecover S (u ∘ G) (hu.comp hG) k
    (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
    Ac R B hAc hAcn
    (fun x => pullback_operator_isSymmetric _ _ (hsym (G x) (hGK x.property)))
    (fun i hi j hj => hB (i,j) hi hj) (Ct*M) (Q+2*‖D‖*‖V‖)
    (mul_nonneg hCt.le hM) hQ' (fun i _ j _ => hBn (i,j))
    (fun i => (hRn i).trans (add_le_add (hFn i) le_rfl)) hpos hR
  apply hbound.mono
  calc
    Cr*(Ct*M+(Q+2*‖D‖*‖V‖)) ≤ Cr*((Ct+1)*(M+Q+2*‖D‖*‖V‖)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCt.le hQ']
    _ = Cr*(Ct+1)*(M+Q+2*‖D‖*‖V‖) := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ChartFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Chart coefficient fields from an actual Hölder coefficient on the
physical closed domain. No continuity off that domain is assumed. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_holder_on_of_bounds {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)

attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceChartEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceChartEndSpace
theorem exists_chart_holder_fields_on
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => pullbackEllipticOperator (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => inverseChartDrift A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletChartEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quantitative ellipticity under a fixed chart. Both Jacobians enter
only through their uniform norm bounds. -/
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_PhysicalData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
theorem exists_fixed_chart_pullback_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S K : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hGK : MapsTo G S K)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ U : OAI.Analysis.Normed.Function.Holder.HolderMap K F α, ∃ V : OAI.Analysis.Normed.Function.Holder.HolderMap S F α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = OAI.Analysis.Normed.Function.Holder.HolderMap.value U ⟨G x,hGK x.property⟩) ∧
      ‖V‖ ≤ C*‖U‖ := by
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 R
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  let g : S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hLip (x y : S) : dist (g x) (g y) ≤ L*dist x y := by
    have he := hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z)
      (fun z hz => (hR z hz).trans (le_max_right 1 R)) y.property x.property
    simpa only [g,Subtype.dist_eq,dist_eq_norm] using he
  refine ⟨max 1 (L^α),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U
  exact OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα U g hg hL hLip

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalFourth3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalFourth3Space
/-- The boundary fourth-order estimate with only physical coefficient and
source data as inputs. Coordinate ellipticity, coefficient transport and
all chart drift terms are constructed internally and uniformly. -/
theorem exists_fourth_chart_bound_of_physical_data_oai
    (e : X ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {α ell Λ N : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) → ‖a‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∀ D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      ∀ M Q L : ℝ, 0 ≤ M → 0 ≤ Q → 0 ≤ L → ‖D‖ ≤ L →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α, (∀ i, ‖R i‖ ≤ Q) →
      (∀ i (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) x) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+L)) := by
  obtain ⟨Cc,hCc,hcoeff⟩ := exists_chart_holder_fields_on G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hS hSc hGK hdiam hα hα1
  obtain ⟨Cp,hCp,hpull⟩ := exists_fixed_chart_pullback_bound (F := ℝ) G
    (hG.of_le (by norm_num)) hS hSc hGK hα
  obtain ⟨J₀,hJ₀⟩ := hS.exists_bound_of_continuousOn
    ((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn
  obtain ⟨D₀,hD₀⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv (by norm_num)).continuousOn
  let B := max 1 (max J₀ D₀)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hJ z (hz : z ∈ S) : ‖fderiv ℝ P (G z)‖ ≤ B :=
    (hJ₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDG z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ B :=
    (hD₀ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμ : 0 < ell/B^2 := div_pos hell (sq_pos_of_pos hB)
  obtain ⟨Cr,hCr,hchart⟩ := exists_fourth_chart_bound e hG hP hS hSc hGK
    (hΩK := hΩK) hα hα1 hμ (mul_nonneg hCc.le hN)
  refine ⟨Cr*(1+Cp+2*Cc*N),mul_pos hCr (by positivity),?_⟩
  intro u hu T hT k hTg A a ha han hsym hlo hhi D hD M Q L hM hQ hL hDn hjets R hRn hR
  obtain ⟨Ac,V,hAcn,hVn,hAc,hV⟩ := hcoeff A a ha
  have hnormal (x : S) : ell/B^2 ≤ inner ℝ
      (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
        (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1)) := by
    have hi : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E :=
      clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
        (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
        (hinv x x.property))
    have he := (pullbackEllipticOperator_uniform_bounds _ _ _ hi hB
      (hJ x x.property) (hDG x x.property) hell.le hΛ
      (hlo (G x) (hGK x.property)) (hhi (G x) (hGK x.property))
      (e (EuclideanSpace.single k 1))).1
    rw [real_inner_comm]
    simpa only [e.norm_map,PiLp.norm_single,norm_one,one_pow,mul_one] using he
  have hRex (i : Fin m) := hpull (R i)
  choose R' hR' hR'n using hRex
  have hb := hchart u hu T hT k hinv hTg A Ac hAc
    (hAcn.trans (mul_le_mul_of_nonneg_left han hCc.le)) hsym hnormal
    D V hD hV M (Cp*Q) hM (mul_nonneg hCp.le hQ) hjets R'
    (fun i => (hR'n i).trans (mul_le_mul_of_nonneg_left (hRn i) hCp.le))
    (fun i x => (hR' i x).trans (hR i ⟨G x,hGK x.property⟩))
  have hVbound : ‖V‖ ≤ Cc*N := hVn.trans (mul_le_mul_of_nonneg_left han hCc.le)
  have hCN : 0 ≤ 2*Cc*N := by positivity
  apply hb.mono
  calc
    Cr*(M+Cp*Q+2*‖D‖*‖V‖) ≤ Cr*(M+Cp*Q+(2*Cc*N)*L) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ) ≤ 2))
        hVbound (norm_nonneg V) (by positivity : 0 ≤ 2*L)
      nlinarith
    _ ≤ Cr*((1+Cp+2*Cc*N)*(M+Q+L)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCp.le hM,mul_nonneg hCN hM,
        mul_nonneg hCN hQ,mul_nonneg hCp.le hL]
    _ = Cr*(1+Cp+2*Cc*N)*(M+Q+L) := by ring

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data_oai.{u_1} := @OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data_oai.{u_1}
