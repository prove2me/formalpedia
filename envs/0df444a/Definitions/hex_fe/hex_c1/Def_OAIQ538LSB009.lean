-- Prove2me | Definitions.hex_fe.hex_c1.Def_OAIQ538LSB009
-- name    : OAIQ538LSB009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:24:57.816942+00:00
-- url     : https://prove2.me/theorems/fec17b99-6dab-5f4a-a847-ea12fa44ad16
-- title:
--   Definitions bundle OAIQ538LSB009 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 46 declarations of OpenAI's Lean: 21 definitions, 2 inductive types or structures and 23 theorems. The definitions and types are `OAI.Analysis.PDE.Dirichlet.smoothDataC2Group`, `OAI.Analysis.PDE.Dirichlet.uniformInverseC2Space`, `OAI.Analysis.PDE.Elliptic.FlatThirdEquation`, `OAI.Analysis.PDE.Elliptic.holderFourthComposeComponent`, `OAI.Analysis.PDE.Elliptic.holderFourthComposeTerms`, `OAI.Analysis.PDE.Schauder.BoundaryFrozenData`, `OAI.Analysis.PDE.Schauder.BoundaryThirdPathEstimate`, `OAI.Analysis.PDE.Schauder.DeformationFields.PositiveAt`, `OAI.Analysis.PDE.Schauder.DeformationFields.hessianField`, `OAI.Analysis.PDE.Schauder.DeformationFields.mooreOperator`, `OAI.Analysis.PDE.Schauder.DeformationFields.toPeriodic`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.periodicOperator`, `OAI.Analysis.PDE.Schauder.baseC2Group`, `OAI.Analysis.PDE.Schauder.baseC2Space`, `OAI.Analysis.PDE.Schauder.boundaryLift`, `OAI.Analysis.PDE.Schauder.cutoffGradientOperator`, `OAI.Analysis.PDE.Schauder.cutoffValueOperator`, `OAI.Analysis.PDE.Schauder.deformationHessianSecondGroup`, `OAI.Analysis.PDE.Schauder.mooreThirdSecondSpace`, `OAI.Analysis.PDE.Schauder.smallBoundarySecondSpace`, `OAI.Analysis.PDE.Variational.coefficientCellFlux`, `OAI.Analysis.PDE.Variational.coordinateWrap`, `OAI.LinearAlgebra.Moore.quaternionMatrixEntryLinear`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Moore_Concavity`, `PDE_Dirichlet_Boundary_UniformInverse`, `PDE_Dirichlet_Rough_Moore_SmoothData`, `PDE_Elliptic_Boundary_Fourth_CompositionHolder`, `PDE_Elliptic_Calculus_Boundary_ThirdData`, `PDE_Schauder_Boundary_Jet_LiftBounded`, `PDE_Schauder_Boundary_Jet_LiftCompact`, `PDE_Schauder_Boundary_Jet_LiftData`, `PDE_Schauder_Boundary_Jet_LiftRaw`, `PDE_Schauder_Calculus_Boundary_FrozenOperator`, `PDE_Schauder_Calculus_Boundary_KernelIntegral`, `PDE_Schauder_Calculus_Boundary_KernelJets`, `PDE_Schauder_Calculus_Boundary_MollifierEstimates`, `PDE_Schauder_Calculus_Boundary_MollifierKernel`, `PDE_Schauder_Calculus_Boundary_MollifierSmooth`, `PDE_Schauder_Calculus_Boundary_MollifierThree`, `PDE_Schauder_Calculus_Boundary_MollifierUnit`, `PDE_Schauder_Calculus_Boundary_SmallCoefficients`, `PDE_Schauder_Calculus_Deformation_Base`, `PDE_Schauder_Calculus_Deformation_Hessian`, `PDE_Schauder_Calculus_Deformation_Operator`, `PDE_Schauder_Calculus_Deformation_Periodic`, `PDE_Schauder_Calculus_Interior_MooreThird`, `PDE_Schauder_Calculus_Periodic_DeformationOperator`, `PDE_Schauder_Calculus_PositiveImplicitCurve`, `PDE_Schauder_Calculus_Schauder_CutoffOperators`, `PDE_Schauder_Dirichlet_PathThirdGlobal`, `PDE_Variational_CoordinateWrap`, `PDE_Variational_LocalEquation`, `PDE_Variational_Tests`.
--
--   **Imports.** It imports the bundles `OAIQ538LSB005`, `OAIQ538LSB006` and `OAIQ538LSB007` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ538LSB011`; the statements `OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit`, `OAI.Analysis.PDE.Elliptic.holderFourthComposeTerms_bound`, `OAI.Analysis.PDE.Schauder.DeformationFields.positiveAt_zero_of_quadratic`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.boundary_third_estimate`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.coe_partial_fderiv_zero`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.contDiffOn_periodicOperator`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.exists_positive_implicit_curve`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.exists_smooth_geometric_curve`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible` and `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.periodicOperator_zero_of_equation`; the proofs of `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.nonempty_physicalPacketSolution_of_local_smooth`, `OAI.Analysis.Fourier.WavePackets.positive_packet_solvability`, `OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit`, `OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_restricted_inverse_bound`, `OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth`, `OAI.Analysis.PDE.Dirichlet.hasGeometricSolutionCurves_of_invertible`, `OAI.Analysis.PDE.Elliptic.exists_composed_fourth_holder`, `OAI.Analysis.PDE.Elliptic.holderFourthComposeTerms_bound`, `OAI.Analysis.PDE.Schauder.DeformationFields.positiveAt_zero_of_quadratic`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing_half`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_subtracted_chart_jets`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.coe_partial_fderiv_zero`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.contDiffOn_periodicOperator`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.exists_positive_implicit_curve`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.exists_smooth_geometric_curve`, `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.partial_fderiv_zero_isInvertible` and `OAI.Analysis.PDE.Schauder.PeriodicDeformationFields.periodicOperator_zero_of_equation`.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory at commit 3344da5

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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007

section
-- module Solutions.OAIQ538LS.Moore_Concavity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Inverse variation and concavity of the logarithmic Moore determinant. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology

def quaternionMatrixEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := quaternionMatrix q a b
  map_add' p q := by rw [quaternionMatrix_add]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (quaternionMatrix_real_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_Tests
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

theorem periodicTest_contDiff {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ ∞ (u : CellCoordinates m → ℝ) := u.property.1

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_LocalEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : CellCoordinates m → CellVectors m :=
  cellZeroExtension a b (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_CoordinateWrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The canonical, measurable representative modulo the rectangular lattice. -/
def coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (x : CellCoordinates m) : CellCoordinates m :=
  fun i ↦ if i∈J then x i-(⌊(x i-a i)/L i⌋:ℝ)*L i else x i

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_FrozenOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniformly chosen scale at which every coefficient in an elliptic
Hölder family becomes an absorbable boundary-preserving perturbation. -/

noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

structure BoundaryFrozenData {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r P ell Λ : ℝ) where
  L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  c : ℝ
  c_pos : 0 < c
  normal : ∀ x, L x k = c * x k
  norm_L : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ
  norm_inv : ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹
  norm_B : ‖B‖ ≤ 1
  small_B : P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2
  support_B : ∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0
  equation : ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
    ∀ x, ‖x‖ ≤ 1 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun y => u (x₀ + L (r • y))) x =
      r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L (r • x))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffOperators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded cutoff operators on the lower-order Hölder jets, independent of the unknown Hessian. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def cutoffValueOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

def cutoffGradientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single j 1)) +
    (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single i 1)))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SmallCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From the flat Poisson estimate to a genuinely uniform small-coefficient estimate. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

local instance smallBoundaryFirstGroup_r52b084_1 (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundaryFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundarySecondGroup
local instance smallBoundarySecondSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_KernelIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiating smooth compact kernels against a merely continuous weight.+No derivative of the weight is required. -/

noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

theorem contDiffOn_weighted_kernel_integral_nat (n : ℕ) {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (OAI.Analysis.PDE.Green.partialFirstDerivative K) (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).fderiv

theorem contDiffOn_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_weighted_kernel_integral_nat n hU hΩ K hK s hs w hw hdom

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierKernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual moving-scale smoothing kernel and its change-of-variables formula. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

theorem regularizedTrace_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t z = ∫ y, boundarySmoothingKernel m ((t, z), y) * h y := by
  let f := fun y : EuclideanSpace ℝ (Fin m) =>
    (boundaryMollifier m).normed volume (t⁻¹ • y) * h (z - y)
  have hi := Measure.integral_comp_smul volume f t
  have he : (fun y => f (t • y)) =
      (fun y => (boundaryMollifier m).normed volume y * h (z - t • y)) := by
    funext y
    simp only [f, inv_smul_smul₀ ht]
  rw [he] at hi
  change regularizedTrace h t z = _ at hi
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow, smul_eq_mul] at hi
  rw [hi]
  have hs := integral_sub_left_eq_self f volume z
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [boundarySmoothingKernel, f, sub_sub_cancel]
  ring

theorem boundarySmoothingKernel_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z y : EuclideanSpace ℝ (Fin m)) (hy : |t| + ‖z‖ < ‖y‖) :
    boundarySmoothingKernel m ((t, z), y) = 0 := by
  suffices hzero : (boundaryMollifier m).normed volume (t⁻¹ • (z - y)) = 0 by
    simp only [boundarySmoothingKernel, hzero, mul_zero]
  by_contra hn
  have hm : t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
    rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
    exact hn
  have hb : ‖z - y‖ < |t| := by
    have hh := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hm) (abs_pos.mpr ht)
    rw [← Real.norm_eq_abs t, ← norm_smul, smul_inv_smul₀ ht, mul_one] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hn := norm_sub_le z (z - y)
  rw [sub_sub_cancel] at hn
  linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Genuine joint smoothness of moving-scale regularization off scale zero. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

theorem regularizedTrace_eq_ball_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ smoothingParameterSet m R) :
    regularizedTrace h p.1 p.2 =
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, boundarySmoothingKernel m (p, y) * h y := by
  rw [regularizedTrace_kernel h hp.1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : R < ‖y‖ := lt_of_not_ge (fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [boundarySmoothingKernel_eq_zero hp.1 p.2 y (hp.2.trans hn), zero_mul]

theorem contDiffOn_regularizedTrace_parameterSet {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
      (smoothingParameterSet m R) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.fst)
  have hs := contDiffOn_weighted_kernel_integral (μ := ν)
    (isOpen_smoothingParameterSet m R) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun t : K => h t) (hh.comp continuous_subtype_val)
    (fun p hp _ => hp.1)
  apply hs.congr
  intro p hp
  rw [regularizedTrace_eq_ball_kernel h hp]
  have he := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
    (fun y => boundarySmoothingKernel m (p, y) * h y)
  simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
    smul_eq_mul, mul_comm] using he.symm

theorem contDiffAt_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h q.1 q.2) p := by
  let R := |p.1| + ‖p.2‖ + 1
  have hmem : p ∈ smoothingParameterSet m R := ⟨hp, by dsimp [R] <;> linarith⟩
  exact (contDiffOn_regularizedTrace_parameterSet h hh R p hmem).contDiffAt
    ((isOpen_smoothingParameterSet m R).mem_nhds hmem)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_KernelJets
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Three actual derivatives of a weighted smooth kernel integral. -/

noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green

universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]

attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.kernelJetThirdSpace
local instance kernelJetFirstComplete_r52b084_1 : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetSecondComplete_r52b084_1 : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetThirdComplete_r52b084_1 : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
omit [CompleteSpace F] in
theorem weighted_kernel_integral_three_derivatives {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    let I := fun y => ∫ t, w t • K (y, s t) ∂μ
    fderiv ℝ I x = (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ I) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K) (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K)) (x, s t) ∂μ) := by
  dsimp only
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have h₁ (y : E) (hy : y ∈ U) :=
    (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hy (μ := μ)).fderiv
  have h₂ (y : E) (hy : y ∈ U) :
      fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) y =
        ∫ t, w t • K₂ (y, s t) ∂μ := by
    have he : (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) =ᶠ[𝓝 y]
        (fun z => ∫ t, w t • K₁ (z, s t) ∂μ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using h₁ z hz
    rw [he.fderiv_eq]
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₁ hK₁ s hs w hw hdom hy (μ := μ)).fderiv
  refine ⟨h₁ x hx, h₂ x hx, ?_⟩
  have he : (fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ))) =ᶠ[𝓝 x]
      (fun z => ∫ t, w t • K₂ (z, s t) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz using h₂ z hz
  rw [he.fderiv_eq]
  exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₂ hK₂ s hs w hw hdom hx (μ := μ)).fderiv

omit [CompleteSpace F] in
theorem exists_weighted_kernel_three_bound {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    ∃ C > 0, ∀ (w : T → ℝ), Continuous w → ∀ W, 0 ≤ W → (∀ t, |w t| ≤ W) →
      let I := fun y => ∫ t, w t • K (y, s t) ∂μ
      ‖fderiv ℝ I x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ I) x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x‖ ≤ C * W := by
  have hsect {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E × A → G) (hg : ContinuousOn g Ω) : Continuous (fun t => g (x, s t)) := by
    rw [← continuousOn_univ]
    exact hg.comp (continuous_const.prodMk hs).continuousOn (fun t _ => hdom x hx t)
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  let K₃ := OAI.Analysis.PDE.Green.partialFirstDerivative K₂
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have hK₃ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₂
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₁ hK₁.continuousOn).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₂ hK₂.continuousOn).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₃ hK₃.continuousOn).continuousOn
  let M := |M₁| + |M₂| + |M₃| + 1
  have hM : 0 < M := by dsimp [M] <;> positivity
  have hm₁ : ∀ t, ‖K₁ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₁ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hm₂ : ∀ t, ‖K₂ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₂ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]
  have hm₃ : ∀ t, ‖K₃ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₃ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₃, abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨(μ.real univ + 1) * M, mul_pos (by positivity) hM, ?_⟩
  intro w hw W hW hsup
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := weighted_kernel_integral_three_derivatives hU hΩ K hK s hs w hw hdom hx (μ := μ)
  rw [h₁, h₂, h₃]
  have hbound : μ.real univ * (W * M) ≤ (μ.real univ + 1) * M * W := by
    nlinarith [mul_nonneg hW hM.le]
  exact ⟨(norm_weighted_integral_le _ w hm₁ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₂ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₃ hsup hM.le).trans hbound⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierUnit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform unit-scale bounds for the first three smoothing derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Schauder.unitJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.unitJetFirstSpace
local instance unitJetSecondGroup_r52b084_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.unitJetSecondSpace
local instance unitJetThirdGroup_r52b084_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_unit_three_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) →
      let S := fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2
      ‖fderiv ℝ S (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ S) (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (1, 0)‖ ≤ C * W := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst.fst
  have hx : (1, (0 : EuclideanSpace ℝ (Fin m))) ∈ smoothingParameterSet m 3 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hb⟩ := exists_weighted_kernel_three_bound (μ := ν)
    (isOpen_smoothingParameterSet m 3) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun p hp _ => hp.1) hx
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup
  have hbounds := hb (fun t : K => h t) (hh.comp continuous_subtype_val) W hW
    (fun t => hsup t (mem_closedBall_zero_iff.mp t.property))
  have he : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) =ᶠ[𝓝 (1, 0)]
      (fun p => ∫ t : K, h t • boundarySmoothingKernel m (p, t) ∂ν) := by
    filter_upwards [(isOpen_smoothingParameterSet m 3).mem_nhds hx] with p hp
    rw [regularizedTrace_eq_ball_kernel h hp]
    have hi := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
      (fun y => boundarySmoothingKernel m (p, y) * h y)
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
      smul_eq_mul, mul_comm] using hi.symm
  dsimp only
  rw [he.fderiv_eq, he.fderiv.fderiv_eq, he.fderiv.fderiv.fderiv_eq]
  exact hbounds

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierEstimates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_add _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_zero _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exponent-preserving estimates for moving-scale smoothing of Hölder data. -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_regularizedTrace_unit_iterated_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
        (1, 0)‖ ≤ C * W := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_three_bound m
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup n hn hn3
  obtain ⟨h₁, h₂, h₃⟩ := hb h hh W hW hsup
  interval_cases n
  · simpa only [norm_iteratedFDeriv_one] using h₁
  · rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₂
  · rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
      show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₃

theorem exists_regularizedTrace_holder_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2) p‖ ≤
        C * ‖h‖ * |p.1| ^ (α - (n : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_iterated_bound m
  refine ⟨C * (3 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro h p hp n hn hn3
  let g := fun y : EuclideanSpace ℝ (Fin m) => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2
  have hg : Continuous g := ((OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous.comp
    (continuous_const.add (continuous_id.const_smul p.1))).sub continuous_const
  have hsup : ∀ y, ‖y‖ ≤ 3 → |g y| ≤ ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by
    intro y hy
    have ht := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (p.2 + p.1 • y) p.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht
    have hh := Real.rpow_le_rpow (mul_nonneg (abs_nonneg p.1) (norm_nonneg y))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg p.1)) hα
    calc
      |g y| ≤ ‖h‖ * (|p.1| * ‖y‖) ^ α := by simpa only [g, Real.norm_eq_abs] using ht
      _ ≤ ‖h‖ * (|p.1| * 3) ^ α := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by rw [Real.mul_rpow (abs_nonneg _) (by norm_num)]; ring
  have hunit := hb g hg (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) (by positivity) hsup n hn hn3
  rw [show g = (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2) by rfl,
    regularizedTrace_derivative_scaling _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous hp p.2 (by omega)] at hunit
  have htp : 0 < |p.1| := abs_pos.mpr hp
  have hpow : |p.1| ^ (α - (n : ℝ)) * |p.1| ^ n = |p.1| ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add htp]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos htp n)).mp
  calc
    _ ≤ C * (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) := hunit
    _ = |p.1| ^ n * (C * (3 : ℝ) ^ α * ‖h‖ * |p.1| ^ (α - (n : ℝ))) := by
      rw [← hpow]
      ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierThree
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The smoothing estimates in the nested Fréchet-derivative convention. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

attribute [local instance] OAI.Analysis.PDE.Schauder.smoothingFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothingFirstSpace
local instance smoothingSecondGroup_r52b084_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothingSecondSpace
local instance smoothingThirdGroup_r52b084_1 (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_three_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 →
      let S := fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
      ‖fderiv ℝ S p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 1) ∧
      ‖fderiv ℝ (fderiv ℝ S) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 3) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_holder_derivative_bound m hα
  refine ⟨C, hC, ?_⟩
  intro h p hp
  dsimp only
  have h₁ := hb h p hp 1 (by omega) (by omega)
  have h₂ := hb h p hp 2 (by omega) (by omega)
  have h₃ := hb h p hp 3 (by omega) (by omega)
  simp only [norm_iteratedFDeriv_one, Nat.cast_one] at h₁
  rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
    show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₃
  exact ⟨h₁, by norm_num only [Nat.cast_add, Nat.cast_one] at h₂; exact h₂,
    by norm_num only [Nat.cast_add, Nat.cast_one] at h₃; exact h₃⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftData
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_add _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_zero _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "P" => ℝ × E

attribute [local instance] OAI.Analysis.PDE.Schauder.dataFirstGroup
local instance dataFirstSpace_r52b084_1 : NormedSpace ℝ (P →L[ℝ] ℝ) := inferInstance
local instance dataSecondGroup_r52b084_1 : NormedAddCommGroup (P →L[ℝ] P →L[ℝ] ℝ) := inferInstance
local instance dataSecondSpace_r52b084_1 : NormedSpace ℝ (P →L[ℝ] P →L[ℝ] ℝ) := inferInstance
local instance dataThirdGroup_r52b084_1 : NormedAddCommGroup (P →L[ℝ] P →L[ℝ] P →L[ℝ] ℝ) := inferInstance
local instance dataThirdSpace_r52b084_1 : NormedSpace ℝ (P →L[ℝ] P →L[ℝ] P →L[ℝ] ℝ) := inferInstance
theorem regularizedTrace_three_derivatives (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (p : P) (hp : p.1 ≠ 0) :
    let S := fun q : P ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
    HasFDerivAt S (fderiv ℝ S p) p ∧
      HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) p) p ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ S)) (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p) p := by
  dsimp only
  have hs := contDiffAt_regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous p hp
  have hs1 := hs.fderiv_right (m := 2) (by norm_num)
  have hs2 := hs1.fderiv_right (m := 1) (by norm_num)
  exact ⟨(hs.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).hasFDerivAt,
    (hs1.differentiableAt (by norm_num)).hasFDerivAt,
    (hs2.differentiableAt (by norm_num)).hasFDerivAt⟩

theorem exists_boundaryLiftRegularization (hα : 0 ≤ α) (e : E) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ∃ a : BoundaryLiftRegularization (innerSL ℝ e) α,
      a.s = (fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) ∧
      a.b = (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_three_derivative_bound m hα
  let L := normalRegularizationMap e
  let S := fun q : P ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
  let D := fun x ↦ precomposeJet L (fderiv ℝ S (L x))
  let DD := fun x ↦ precomposeSecondJet L (fderiv ℝ (fderiv ℝ S) (L x))
  let DDD := fun x ↦ precomposeThirdJet L (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (L x))
  have hL : ‖L‖ ≤ 1 := norm_normalRegularizationMap_le e he
  have hder (x : E) (hx : (innerSL ℝ e) x ≠ 0) :=
    regularizedTrace_three_derivatives h (L x) hx
  refine ⟨{
    s := fun x ↦ S (L x)
    b := fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)
    D := D
    DD := DD
    DDD := DDD
    M := ‖h‖
    H := ‖h‖
    C0 := ‖h‖
    C1 := C * ‖h‖
    C2 := C * ‖h‖
    C3 := C * ‖h‖
    nonneg_M := norm_nonneg h
    nonneg_H := norm_nonneg h
    nonneg_C0 := norm_nonneg h
    nonneg_C1 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C2 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C3 := mul_nonneg hC.le (norm_nonneg h)
    bounded := fun x ↦ norm_regularizedTrace_le h _ _
    holder := ?_
    error := fun x ↦ norm_regularizedTrace_sub_le hα h _ _
    deriv_s := ?_
    deriv_D := ?_
    deriv_DD := ?_
    bound_D := ?_
    bound_DD := ?_
    bound_DDD := ?_
  }, rfl, rfl⟩
  · intro x y
    have hp : ‖normalProjection e x - normalProjection e y‖ ≤ ‖x - y‖ := by
      change ‖normalProjectionMap e x - normalProjectionMap e y‖ ≤ _
      rw [← map_sub]
      exact norm_normalProjection_le e he (x - y)
    have hhb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (normalProjection e x) (normalProjection e y)
    simp only [Real.norm_eq_abs, dist_eq_norm] at hhb
    exact hhb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hp hα) (norm_nonneg h))
  · intro x hx
    exact (hder x hx).1.comp x L.hasFDerivAt
  · intro x hx
    exact hasFDerivAt_precomposeFirstJet L (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S)) x
      (hder x hx).2.1
  · intro x hx
    exact hasFDerivAt_precomposeSecondJet L (fderiv ℝ (fderiv ℝ S))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ S))) x (hder x hx).2.2
  · intro x hx
    exact (norm_precomposeJet_apply L hL _).trans (hb h (L x) hx).1
  · intro x hx
    exact (norm_precomposeSecondJet_apply L hL _).trans (hb h (L x) hx).2.1
  · intro x hx
    exact (norm_precomposeThirdJet L hL _).trans (hb h (L x) hx).2.2

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRaw
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem contDiff_regularizedBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ContDiff ℝ 2 (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha]
  exact a.contDiff_value hℓ hα hαone

local instance rawFirstGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.rawFirstSpace
local instance rawSecondGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance rawSecondSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ∃ C ≥ 0, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x -
        fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  have hn : 0 ≤ a.holderConstant := by
    dsimp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.holderConstant]
    have h0 := a.nonneg_C0
    have h1 := a.nonneg_C1
    have h2 := a.nonneg_C2
    have h3 := a.nonneg_C3
    have hH := a.nonneg_H
    positivity
  refine ⟨a.holderConstant, hn, ?_⟩
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  exact a.second_holder hℓ hα hαone

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftCompact
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem contDiff_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ContDiff ℝ 2 (compactBoundaryLift e R h) :=
  ((contDiff_radialCutoff R).of_le (by norm_num)).mul
    (contDiff_regularizedBoundaryLift hα hαone e he h)

theorem hasCompactSupport_compactBoundaryLift (e : E) {R : ℝ} (hR : 0 < R)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) : HasCompactSupport (compactBoundaryLift e R h) :=
  (hasCompactSupport_radialCutoff hR).mul_right

local instance compactLiftFirstGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.compactLiftFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.compactLiftSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.compactLiftSecondSpace
theorem exists_compactBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x := by
  obtain ⟨C, hC, hh⟩ := exists_regularizedBoundaryLift_hessian_holder hα hαone e he h
  exact OAI.Analysis.PDE.Nonlinear.exists_cutoff_hessian_holder (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (by norm_num)) (hasCompactSupport_radialCutoff hR)
    (contDiff_regularizedBoundaryLift hα hαone e he h) 0
    (r := 2 * R) (R := 2 * R + 1) (by linarith) (by linarith) hα.le hαone.le hC
    (fun x ↦ ⟨radialCutoff_nonneg R x, radialCutoff_le_one R x⟩)
    (by
      intro x hx
      apply radialCutoff_zero hR
      have := not_le.mp (show ¬ ‖x‖ ≤ 2 * R by simpa only [mem_closedBall, dist_zero_right] using hx)
      linarith)
    (fun x _ y _ ↦ hh x y)

theorem exists_globalC2Holder_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) :
    ∃ W : GlobalC2Holder m α,
      ∀ x : E, OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨x, mem_univ x⟩ = compactBoundaryLift e R h x := by
  let f := compactBoundaryLift e R h
  have hf : ContDiff ℝ 2 f := contDiff_compactBoundaryLift hα hαone e he R h
  have hfc : HasCompactSupport f := hasCompactSupport_compactBoundaryLift e hR h
  obtain ⟨H, hH⟩ := exists_compactBoundaryLift_hessian_holder hα hαone e he hR h
  obtain ⟨M0, h0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, h1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  have h2 (x : E) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖H‖ := by
    rw [← hH x]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le H x
  have hh (x y : E) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖H‖ * dist x y ^ α := by
    rw [← hH x, ← hH y]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ (Subset.rfl : (univ : Set E) ⊆ univ) hα.le f hf
    (fun x _ ↦ h0 x) (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) (fun x _ y _ ↦ hh x y),
    fun _ ↦ rfl⟩

end OAI.Analysis.PDE.Schauder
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
def boundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) : GlobalC2Holder m α :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose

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
local instance mooreThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PathThirdGlobal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pathGlobalThirdThirdSpace
/-- The boundary-center estimate needed for the global nonlinear third
derivative bound. The radius is chosen before the small absorption parameter,
and all constants are independent of the actual solution along the path. -/
def BoundaryThirdPathEstimate
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ x₀ : E, r x₀ = 0 → ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
    ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
    ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) d.exponent,
    (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
          (ε*‖T‖+D)*dist x y^d.exponent)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

/-- Verified inputs for the flat boundary estimate. In the nonlinear
application these are constructed from the undifferentiated equation. -/
structure FlatThirdEquation (k : Fin m) (K : Set X) (α ell Λ N B V : ℝ) (u : X → ℝ) where
  coefficient : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α
  source : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α
  norm_coefficient : ‖coefficient‖ ≤ N
  norm_source : ∀ i, ‖source i‖ ≤ B
  positive : (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0).PosDef
  lower : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v)
  upper : ∀ v, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v) ≤ Λ*‖v‖^2
  diagonal : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ell ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient x k k
  trace : ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0
  first : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V
  equation : ∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
    OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (source i) x

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_UniformInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace (n+1) 4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformInverseFirstGroup
local instance uniformInverseFirstSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformInverseC2Group_r52b084_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Space {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_SmoothData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataDualGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataDualSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.smoothDataSecondGroup
local instance smoothDataSecondSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance smoothDataC2Group : NormedAddCommGroup H := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Space
def holderFourthComposeTerms (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (i : Fin 15) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  match i.val with
  | 0 => holderAction₄ hα Q (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 1 => holderAction₃ hα T (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 2 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (J) z)
  | 3 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 4 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (J) z)
  | 5 => holderAction₂ hα H (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) w) (holderEvaluate (J) z)
  | 6 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 7 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 8 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 9 => holderAction₂ hα H (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) z)
  | 10 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 11 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 12 => holderAction₂ hα H (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) w) z)
  | 13 => holderAction₂ hα H (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (holderEvaluate (L) v) w) z)
  | _ => OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate (V) q) v) w) z)

def holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i : Fin 15, holderFourthComposeTerms hα D H T Q J K L V q v w z i


end OAI.Analysis.PDE.Elliptic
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
def DeformationFields.mooreOperator (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α)
    (p : ℝ × Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α :=
  transformedBackgroundMooreField hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (D₁ p.2) (D₂ p.2) - C.source p.1

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Hessian
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianEndSpace
local instance deformationHessianSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianMapGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.deformationHessianMapSpace
def DeformationFields.hessianField (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α)
    (p : ℝ × Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background p.1+transformedHessianField hα (C.jacobian p.1)
      (C.curvature p.1) (D₁ p.2) (D₂ p.2))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Periodic
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def DeformationFields.toPeriodic
    {r : E → ℝ} {α : ℝ} {I : Set ℝ} {Φ : ℝ × E → E} {B₀ f : E → ℝ}
    (C : DeformationFields r α I Φ B₀ f)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbij : ∀ t ∈ I, Function.Bijective (fun x => Φ (t,x)))
    (hper : ∀ t ∈ I, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hpB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fderiv ℝ (fderiv ℝ B₀))) (hpf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    PeriodicDeformationFields r α I Φ B₀ f e b where
  fields := C
  background_periodic t ht := holder_periodic_of_actual e b hr (C.background t)
    (fun x => fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (latticePeriodic_comp_equivariant e b hpB _ (hper t ht)) (C.background_value t ht)
  jacobian_periodic t ht := by
    apply holder_periodic_of_actual e b hr (C.jacobian t) (fun x => OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x))
    · intro x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
      exact OAI.Analysis.PDE.Dirichlet.inverseJacobian_periodic t (hbij t ht) _ (hper t ht l) x
    · exact C.jacobian_value t ht
  curvature_periodic t ht := by
    apply holder_periodic_of_actual e b hr (C.curvature t) (fun x => OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x))
    · intro x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
      exact OAI.Analysis.PDE.Dirichlet.inverseHessian_periodic t (hbij t ht) _ (hper t ht l) x
    · exact C.curvature_value t ht
  source_periodic t ht := holder_periodic_of_actual e b hr (C.source t)
    (fun x => f (Φ (t,x))) (latticePeriodic_comp_equivariant e b hpf _ (hper t ht))
    (C.source_value t ht)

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

theorem PeriodicDeformationFields.mooreOperator_periodic
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    {t : ℝ} (ht : t ∈ I) (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    C.fields.mooreOperator hα J.first J.second (t,v) ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e b := by
  have hmain : transformedBackgroundMooreField hα (C.fields.background t)
      (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v) ∈
      OAI.Analysis.Normed.Function.Holder.latticeHolder e b :=
    transformedBackgroundMooreField_periodic e b hr hα _ _ _ _ _
      (C.background_periodic t ht) (C.jacobian_periodic t ht)
      (C.curvature_periodic t ht) (J.first_periodic v) (J.second_periodic v)
  exact (OAI.Analysis.Normed.Function.Holder.latticeHolder e b).sub_mem hmain (C.source_periodic t ht)

def PeriodicDeformationFields.periodicOperator
    (C : PeriodicDeformationFields r α I Φ B₀ f e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : ℝ × OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if ht : p.1 ∈ I then
    ⟨C.fields.mooreOperator hα J.first J.second p,C.mooreOperator_periodic J hr hα ht p.2⟩
  else 0

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_PositiveImplicitCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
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
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

local instance positiveDualGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance positiveDualSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance positiveSecondGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance positiveSecondSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def DeformationFields.PositiveAt (C : DeformationFields r α I Φ B₀ f)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : ℝ × X) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα J.first J.second p) x) z).re

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] OAI.Analysis.PDE.Schauder.baseDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.baseDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.baseSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.baseSecondSpace
local instance baseEndGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance baseEndSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance baseMapGroup_r52b084_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance baseMapSpace_r52b084_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance baseC2Group : NormedAddCommGroup H := inferInstance
local instance baseC2Space : NormedSpace ℝ H := inferInstance

end OAI.Analysis.PDE.Schauder
end
end


