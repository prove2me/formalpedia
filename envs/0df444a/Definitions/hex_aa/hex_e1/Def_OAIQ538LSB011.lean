-- Prove2me | Definitions.hex_aa.hex_e1.Def_OAIQ538LSB011
-- name    : OAIQ538LSB011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:28:02.653092+00:00
-- url     : https://prove2.me/theorems/aae12a7b-a978-5ec9-9485-693cacbe0d18
-- title:
--   Definitions bundle OAIQ538LSB011 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 23 declarations of OpenAI's Lean: 14 definitions, 2 inductive types or structures and 7 theorems. The definitions and types are `OAI.Analysis.PDE.Elliptic.BoundaryLogSolution`, `OAI.Analysis.PDE.Elliptic.BoundaryLogSolution.flatFunction`, `OAI.Analysis.PDE.Schauder.BoundaryThirdPathData`, `OAI.Analysis.PDE.Schauder.BoundaryThirdPathData.toBoundaryLogSolution`, `OAI.Analysis.PDE.Schauder.boundaryLiftCLM`, `OAI.Analysis.PDE.Schauder.boundaryLiftLinear`, `OAI.Analysis.PDE.Schauder.cutoffJetForcing`, `OAI.Analysis.PDE.Schauder.mooreThirdThirdGroup`, `OAI.Analysis.PDE.Schauder.mooreThirdThirdSpace`, `OAI.Analysis.PDE.Variational.periodicCellPullback`, `OAI.Analysis.PDE.Variational.periodicH1Pair`, `OAI.Analysis.PDE.Variational.periodicLoad`, `OAI.Analysis.PDE.Variational.periodicRepresentative`, `OAI.Analysis.PDE.Variational.periodicValue`, `OAI.Analysis.PDE.Variational.testValueMap`, `OAI.LinearAlgebra.Moore.quaternionMatrixEntryCLM`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: [`Moore_Concavity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/Moore/Concavity.lean), [`PDE_Elliptic_Calculus_Boundary_Solution`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Elliptic/Calculus/Boundary/Solution.lean), [`PDE_Schauder_Boundary_Jet_LiftBounded`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Schauder/Boundary/Jet/LiftBounded.lean), [`PDE_Schauder_Calculus_Boundary_PathData`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Schauder/Calculus/Boundary/PathData.lean), [`PDE_Schauder_Calculus_Boundary_PathSolution`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Schauder/Calculus/Boundary/PathSolution.lean), [`PDE_Schauder_Calculus_Interior_MooreThird`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Schauder/Calculus/Interior/MooreThird.lean), [`PDE_Schauder_Calculus_Schauder_JetForcing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Schauder/Calculus/Schauder/JetForcing.lean), [`PDE_Variational_CoordinateWrap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Variational/CoordinateWrap.lean), [`PDE_Variational_LaxMilgram`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Variational/LaxMilgram.lean), [`PDE_Variational_LocalH1`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Variational/LocalH1.lean), [`PDE_Variational_PeriodicRepresentative`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Variational/PeriodicRepresentative.lean), [`PDE_Variational_Tests`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Variational/Tests.lean).
--
--   **Imports.** It imports the bundles `OAIQ538LSB008`, `OAIQ538LSB009` and `OAIQ538LSB010` of this split.
--
--   **Imported by** (directly, in this split): the statement `OAI.Analysis.PDE.Elliptic.nonlinear_boundary_third_estimate`; the proofs of `OAI.Analysis.PDE.Dirichlet.exists_periodic_moore_dirichlet_C4`, `OAI.Analysis.PDE.Dirichlet.exists_smooth_moore_dirichlet_solution`, `OAI.Analysis.PDE.Dirichlet.uniform_periodic_moore_schauder`, `OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact`, `OAI.Analysis.PDE.Elliptic.nonlinear_boundary_third_estimate`, `OAI.Analysis.PDE.Elliptic.uniform_boundary_third_schauder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.boundary_third_estimate` and `OAI.Analysis.PDE.Schauder.moore_interior_third_physical_schauder`.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory at commit 3344da5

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
import Mathlib.Analysis.Calculus.Deriv.Abs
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

section
-- module Solutions.OAIQ538LS.Moore_Concavity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Inverse variation and concavity of the logarithmic Moore determinant. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology

def quaternionMatrixEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (quaternionMatrixEntryLinear a b).toContinuousLinearMap

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_Solution
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Explicit varying data for the nonlinear boundary third-derivative
estimate. No third-derivative norm or differentiated PDE is assumed. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "X" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstSpace
local instance boundarySolutionSecondGroup_r03c3a3_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondSpace_r03c3a3_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndSpace
structure BoundaryLogSolution (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {Ω K : Set E} (hΩK : Ω ⊆ K) (S : Set E) (G : E → E) (B₀ : E → ℝ)
    (α R N Z ell Λ : ℝ) where
  u : E → ℝ
  f : E → ℝ
  U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
  A : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α
  W : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] ℝ) α
  smooth : ContDiff ℝ 4 u
  norm_U : ‖U‖ ≤ R
  norm_A : ‖A‖ ≤ N
  norm_W : ‖W‖ ≤ Z
  value_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x
  first_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x
  second_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x
  value_A : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)
  value_W : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x
  source_differentiable : ∀ x ∈ S, DifferentiableAt ℝ f (G x)
  equation : ∀ x ∈ S,
    (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f
  lower : ∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v)
  upper : ∀ x ∈ K, ∀ v, inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v) ≤ Λ*‖v‖^2
  trace : ∀ x ∈ Metric.ball (0 : X) (1/2), x k = 0 → u (G (e x)) = B₀ (G (e x))

namespace BoundaryLogSolution

variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstSpace
local instance boundarySolutionSecondGroup_r03c3a3_2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondSpace_r03c3a3_2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndSpace
def flatFunction (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  ((fun y => p.u y-B₀ y) ∘ G) ∘ e

end BoundaryLogSolution
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.boundedLiftOpen
theorem boundaryLift_value (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose_spec x

def boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →ₗ[ℝ] GlobalC2Holder m α where
  toFun := boundaryLift hα hαone e he hR
  map_add' := by
    intro h g
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (h + g)) x =
      OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x + OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR g) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_add]
  map_smul' := by
    intro c h
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (c • h)) x =
      c • OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_smul]

theorem continuous_boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) :
    Continuous (boundaryLiftLinear hα hαone e he hR) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u h W hu hW
  apply globalC2_ext
  intro x
  have ha := ((globalC2Evaluation (α := α) x).continuous.tendsto W).comp hW
  have hb := ((compactBoundaryLiftEvaluation (α := α) e R x).continuous.tendsto h).comp hu
  have heq : (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n))) =
      (fun n ↦ compactBoundaryLiftEvaluation e R x (u n)) := by
    funext n
    simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply]
    exact boundaryLift_value hα hαone e he hR (u n) x
  change Tendsto (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n)))
    atTop (𝓝 (globalC2Evaluation x W)) at ha
  rw [heq] at ha
  have hv := tendsto_nhds_unique ha hb
  simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply] at hv
  exact hv.trans (boundaryLift_value hα hαone e he hR h x).symm

/-- The actual compactly supported normal-jet lift is a bounded linear operator.
Boundedness follows by closed graph from its pointwise integral formula. -/
def boundaryLiftCLM (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] GlobalC2Holder m α :=
  ⟨boundaryLiftLinear hα hαone e he hR, continuous_boundaryLiftLinear hα hαone e he hR⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_PathData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathFirstSpace
local instance boundaryPathSecondGroup_r03c3a3_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondSpace_r03c3a3_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathEndSpace
/-- Actual bounded log-coefficient and log-density-gradient fields for
the original path, retaining its already chosen Hölder exponent. -/
structure BoundaryThirdPathData
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) where
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  gradientBound : ℝ
  gradientBound_pos : 0 < gradientBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  coefficients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) d.exponent
  gradients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) d.exponent
  coefficient_norm : ∀ s, ‖coefficients s‖ ≤ coefficientBound
  gradient_norm : ∀ s, ‖gradients s‖ ≤ gradientBound
  coefficient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficients s) x =
    OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
  gradient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (gradients s) x =
    (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t) x
  ellipticity : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : E), r x ≤ 0 → ∀ v : E,
    lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_PathSolution
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

local instance pathSolutionFirstGroup_r03c3a3_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathSolutionFirstSpace_r03c3a3_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondGroup_r03c3a3_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondSpace_r03c3a3_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Every actual path solution supplies the nonlinear boundary-estimate
record. The differentiated equation is not a premise: only the original
Moore equation, already part of `SmoothPathSolution`, is used. -/
def BoundaryThirdPathData.toBoundaryLogSolution
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E) (k : Fin m)
    (S : Set E) (G : E → E) (hGΩ : MapsTo G S {x | r x < 0})
    (hboundary : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1/2),
      x k = 0 → r (G (e₀ x)) = 0)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.PDE.Elliptic.BoundaryLogSolution e₀ k hΩK S G B₀ d.exponent d.normBound
      b.coefficientBound b.gradientBound b.lower b.upper where
  u := fun y => B₀ y+s.u y
  f := OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t
  U := d.jets s
  A := b.coefficients s
  W := b.gradients s
  smooth := hB₀.add s.smooth
  norm_U := d.jet_norm s
  norm_A := b.coefficient_norm s
  norm_W := b.gradient_norm s
  value_U := d.jet_value s
  first_U := d.jet_first s
  second_U := d.jet_second s
  value_A := b.coefficient_value s
  value_W := b.gradient_value s
  source_differentiable := fun x _ => (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num) (G x)
  equation := by
    intro x hx
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds (hGΩ hx)] with y hy
    exact s.equation y hy
  lower := fun x hx v => (b.ellipticity s x hx v).1
  upper := fun x hx v => (b.ellipticity s x hx v).2
  trace := by
    intro x hx hxk
    rw [s.zero _ (hboundary x hx hxk),add_zero]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_JetForcing
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The localized right-hand side is bounded by the lower-order Hölder jets. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def cutoffJetForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    cutoffValueOperator hα hα1 A χ hχ hχc U + cutoffGradientOperator hα hα1 A χ hχ hχc V

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreThird
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Schauder.mooreThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.mooreThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.mooreThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.mooreThirdSecondSpace
local instance mooreThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mooreThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Tests
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def testValueMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b u (periodicTest_contDiff u).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def periodicValue (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  completedValue (testGradientMap a b Ω P) (testValueMap a b Ω P)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CoordinateWrap
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.cellEuclideanReindex_single _root_.OAI.Analysis.PDE.Dirichlet.rawCellEuclidean_apply _root_.OAI.Analysis.PDE.Variational.periodicCellIsometry_test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem measurable_coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Measurable (coordinateWrap J a L) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i∈J
  · simp only [coordinateWrap,ite_eq_left hi]
    fun_prop
  · simpa only [coordinateWrap,ite_eq_right hi] using measurable_pi_apply i

theorem coordinateWrap_periodic (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (hL : ∀ i∈J, 0<L i) (z : J→ℤ) (x : CellCoordinates m) :
    coordinateWrap J a L (x+coordinatePeriodShift J L z)=coordinateWrap J a L x := by
  ext i
  by_cases hi : i∈J
  · have hLi := (hL i hi).ne'
    have hs : coordinatePeriodShift J L z i=(z ⟨i,hi⟩:ℝ)*L i :=
      coordinatePeriodShift_apply J L z ⟨i,hi⟩
    simp only [coordinateWrap,ite_eq_left hi,Pi.add_apply,hs]
    have heq : (x i+(z ⟨i,hi⟩:ℝ)*L i-a i)/L i = (x i-a i)/L i+(z ⟨i,hi⟩:ℝ) := by
      field_simp
      ring
    rw [heq,Int.floor_add_intCast,Int.cast_add]
    ring
  · have hs : coordinatePeriodShift J L z i=0 := by
      change (if hi : i∈J then _ else _)=0
      simp [hi]
    simp only [coordinateWrap,ite_eq_right hi,Pi.add_apply,hs,add_zero]

theorem coordinateWrap_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    coordinateWrap J a (b-a) x=x := by
  ext i
  by_cases hi : i∈J
  · have hLi : 0<b i-a i := sub_pos.mpr (hL i hi)
    have hf : ⌊(x i-a i)/(b i-a i)⌋=0 := by
      apply Int.floor_eq_zero_iff.mpr
      refine ⟨div_nonneg (sub_nonneg.mpr (hx i).1.le) hLi.le, ?_⟩
      apply (div_lt_one hLi).mpr
      linarith [(hx i).2]
    simp only [coordinateWrap,ite_eq_left hi,Pi.sub_apply,hf,Int.cast_zero,zero_mul,sub_zero]
  · simp only [coordinateWrap,ite_eq_right hi]

theorem coordinateWrap_ae_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) :
    coordinateWrap J a (b-a) =ᵐ[volume.restrict (Icc a b)] id := by
  filter_upwards [ae_cellInterior a b] with x hx
  exact coordinateWrap_eq_self J a b hL hx

/-- Wrapping any shifted cell into the reference cell preserves Lebesgue
measure. In particular this respects all L² equivalence classes. -/
theorem measurePreserving_coordinateWrap
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    MeasurePreserving (coordinateWrap J a (b-a))
      (volume.restrict (Icc c d)) (volume.restrict (Icc a b)) := by
  refine ⟨measurable_coordinateWrap J a (b-a), ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_coordinateWrap J a (b-a)) hs]
  have hperiod (z : J→ℤ) (x : CellCoordinates m) :
      s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) (x+coordinatePeriodShift J (b-a) z)) =
        s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x) := by
    rw [coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]
  have heq := periodic_cell_lintegral_eq J a b c d hL hlen ha hb
    (fun x ↦ s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x)) hperiod
  have href : (∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞))
      (coordinateWrap J a (b-a) x)) = (volume.restrict (Icc a b)) s := by
    calc
      _ = ∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
        apply lintegral_congr_ae
        filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
        rw [hx]; rfl
      _ = _ := by rw [lintegral_indicator hs]; simp
  rw [href] at heq
  rw [heq]
  change (volume.restrict (Icc c d)) ((coordinateWrap J a (b-a)) ⁻¹' s) = _
  rw [← lintegral_indicator_one ((measurable_coordinateWrap J a (b-a)) hs)]
  congr 1

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LaxMilgram
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def periodicLoad (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (periodicValue a b Ω P)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LocalH1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

def periodicH1Pair (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] OAI.Analysis.PDE.Weak.H1Pair m :=
  ((cellZeroExtensionL2 a b).comp (periodicValue a b Ω P)).prod
    ((cellZeroExtensionL2 a b).comp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_PeriodicRepresentative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : CellCoordinates m→H :=
  f ∘ coordinateWrap J a (b-a)

def periodicCellPullback {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume.restrict (Icc c d)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (coordinateWrap J a (b-a))
    (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)).toContinuousLinearMap

end OAI.Analysis.PDE.Variational
end
end


