-- Prove2me | Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
-- name    : OAIQ538LSB005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:22:35.304157+00:00
-- url     : https://prove2.me/theorems/811f7aed-0c73-56af-afed-9a7756f432d9
-- title:
--   Definitions bundle OAIQ538LSB005 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 40 declarations of OpenAI's Lean: 33 definitions, 2 inductive types or structures and 5 theorems. The definitions and types are `OAI.Analysis.PDE.Dirichlet.BanachPathLimit`, `OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit`, `OAI.Analysis.PDE.Dirichlet.HasC4PathLimits`, `OAI.Analysis.PDE.Dirichlet.HasGeometricSolutionCurves`, `OAI.Analysis.PDE.Dirichlet.HasMooreSolutionBound`, `OAI.Analysis.PDE.Dirichlet.HasRestrictedMooreLowerBound`, `OAI.Analysis.PDE.Dirichlet.HasSmoothGeometricSolutionCurves`, `OAI.Analysis.PDE.Dirichlet.IsPathBanachBase`, `OAI.Analysis.PDE.Dirichlet.MooreDirichletSolvable`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasGeometricSolutionFamilies`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.geometricCurvesHolderGroup`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.geometricCurvesHolderSpace`, `OAI.Analysis.PDE.Dirichlet.ParameterDeformation.stationaryDomainDeformation`, `OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable`, `OAI.Analysis.PDE.Dirichlet.adaptedNormalBasis`, `OAI.Analysis.PDE.Dirichlet.continuityStepC2Group`, `OAI.Analysis.PDE.Dirichlet.covectorNormal`, `OAI.Analysis.PDE.Dirichlet.detOperatorFunctional`, `OAI.Analysis.PDE.Dirichlet.detRealOperator`, `OAI.Analysis.PDE.Dirichlet.geometricCurvesHolderGroup`, `OAI.Analysis.PDE.Dirichlet.geometricCurvesHolderSpace`, `OAI.Analysis.PDE.Dirichlet.initialDensity`, `OAI.Analysis.PDE.Dirichlet.inverseEstimateC2Group`, `OAI.Analysis.PDE.Dirichlet.inverseOperatorC2Group`, `OAI.Analysis.PDE.Dirichlet.inverseOperatorC2Module`, `OAI.Analysis.PDE.Dirichlet.inverseOperatorFirstGroup`, `OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator`, `OAI.Analysis.PDE.Dirichlet.mooreLinearization`, `OAI.Analysis.PDE.Dirichlet.normalShearNilpotent`, `OAI.Analysis.PDE.Dirichlet.normalShearRow`, `OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix`, `OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator`, `OAI.Analysis.PDE.Dirichlet.restrictedMooreDerivative`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData`.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `PDE_Dirichlet_AdaptedBasis`, `PDE_Dirichlet_AdaptedContinuous`, `PDE_Dirichlet_Boundary_Continuity_Base`, `PDE_Dirichlet_Boundary_Continuity_Closed`, `PDE_Dirichlet_Boundary_Continuity_Method`, `PDE_Dirichlet_Boundary_Continuity_Step`, `PDE_Dirichlet_Boundary_InverseEstimate`, `PDE_Dirichlet_Boundary_InverseFamilyCompactness`, `PDE_Dirichlet_Boundary_InverseOperator`, `PDE_Dirichlet_C2HolderNonlinear`, `PDE_Dirichlet_C2HolderPeriodicOperator`, `PDE_Dirichlet_C2HolderQuaternion`, `PDE_Dirichlet_InitialDensity`, `PDE_Dirichlet_Linearized`, `PDE_Dirichlet_Moore_RealOperator`, `PDE_Dirichlet_Path_LimitData`, `PDE_Dirichlet_Periodic_Calculus`, `PDE_Dirichlet_RealOperator`, `PDE_Dirichlet_Rough_GeometricCurves`, `PDE_Dirichlet_Rough_Joint_C2Extension`, `PDE_Dirichlet_Rough_Joint_GeometricFamilies`, `PDE_Dirichlet_Rough_Moore_Solvability`, `PDE_Dirichlet_Rough_Parameter_GeometricFamilies`, `PDE_Dirichlet_Rough_SmoothGeometricCurves`, `PDE_Schauder_Calculus_Interior_PathData`.
--
--   **Imports.** It imports the bundle `OAIQ538LSB014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB008`, `OAIQ538LSB009` and `OAIQ538LSB010`; the statements `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.nonempty_physicalPacketSolution_of_local_smooth`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.exists_positive_parameter_family`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets`, `OAI.Analysis.Fourier.WavePackets.positive_packet_solvability`, `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound`, `OAI.Analysis.PDE.Concentration.packet_input_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_output_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution`, `OAI.Analysis.PDE.Dirichlet.BanachPathLimit.exists_closed_fourth_derivative`, `OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional`, `OAI.Analysis.PDE.Dirichlet.exists_smooth_moore_dirichlet_solution`, `OAI.Analysis.PDE.Dirichlet.hasC4PathLimits_of_uniform_fourth`, `OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data`, `OAI.Analysis.PDE.Elliptic.exists_uniform_subtracted_flat_holder`, `OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields`, `OAI.Analysis.PDE.Schauder.DeformationFields.zero_slice_linearization_eq`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_fourth_holder`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_remainder_double_field_bounds`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing_half`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_subtracted_chart_jets`, `OAI.Analysis.PDE.Schauder.LatticeJetLifts.affine_linearization_eq`, `OAI.Analysis.PDE.Schauder.LatticeJetLifts.quaternion_map_eq`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family_open` and `OAI.Analysis.PDE.Schauder.moore_interior_third_physical_schauder`; the proofs of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, `OAI.Analysis.Fourier.LocalSmoothing.logarithmic_refinement`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets`, `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound`, `OAI.Analysis.PDE.Concentration.packet_input_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_output_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution`, `OAI.Analysis.PDE.Dirichlet.BanachPathLimit.exists_closed_fourth_derivative`, `OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet`, `OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data`, `OAI.Analysis.PDE.Elliptic.exists_uniform_fourth_holder_of_operator`, `OAI.Analysis.PDE.Elliptic.exists_uniform_subtracted_flat_holder`, `OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.interior_fourth_estimate`, `OAI.Analysis.PDE.Schauder.LatticeJetLifts.quaternion_map_eq`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family_open` and `OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts`.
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
import Definitions.hex_5c.hex_32.Def_OAIQ538LSB014

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AdaptedBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def normalShearRow {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)

def normalShearNilpotent {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (normalShearRow ν k)

/-- A basis with its distinguished column equal to the normal and its other
columns tangent. Unitarity is unnecessary for the determinant argument. -/
def adaptedNormalBasis {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  OAI.LinearAlgebra.Moore.columnExtension ν k * (1 - normalShearNilpotent ν k)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Linearized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Maximum principles for the actual linearized quaternionic Monge–Ampère operator. -/

open Filter Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

def mooreLinearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AdaptedContinuous
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Topology InnerProductSpace Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

def covectorNormal {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Calculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
theorem LatticePeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LatticePeriodic e b f) : LatticePeriodic e b (_root_.fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (lattice_translate_eq e z (l : P)).symm]
    exact hf z l
  rw [lattice_translate_eq]
  change _root_.fderiv ℝ f (t + x) = _root_.fderiv ℝ f x
  calc
    _ = _root_.fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]

omit [Fintype ι] in
theorem LatticePeriodic.quaternionHessian {n s : ℕ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : CoordinateSpace n s → ℝ} (hf : LatticePeriodic e b f)
    (slots : Fin s → Quaternion ℝ) :
    LatticePeriodic e b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f) := by
  intro x l
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [hf.fderiv.fderiv x l]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderQuaternion
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

theorem quaternionHessianField_eq {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) ⟨x, hΩK hx⟩ =
      quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f ⟨x, hΩK hx⟩
    (coordinateVector i) (coordinateVector j)) = _
  rw [← (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ f hx).2]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderNonlinear
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

local instance nonlinearC2NormedGroup_r568231_1 : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2NormedSpace_r568231_1 : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2Module_r568231_1 : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance nonlinearC2BoundedSMul_r568231_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance nonlinearC2ContinuousSMul_r568231_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
/-- The actual quaternionic Monge–Ampère map on the complete Hölder space. -/
def mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α :=
  OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (quaternionHessianField hΩK α e f)

theorem mooreDirichletOperator_eq (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα e f) ⟨x, hΩK hx⟩ =
      OAI.LinearAlgebra.Moore.mooreDet m (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) := by
  rw [mooreDirichletOperator, OAI.Analysis.Normed.Function.Holder.value_mooreDetField, quaternionHessianField_eq hΩ hΩK α e f hx]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
theorem mooreDirichletOperator_latticePeriodic
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper
    ((hf.quaternionHessian slots).comp (OAI.LinearAlgebra.Moore.mooreDet m))
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact mooreDirichletOperator_eq hΩ hα slots f hx

/-- The genuine nonlinear Dirichlet map with arbitrary lattice-periodic
domain and codomain, translated by a fixed periodic background. -/
def periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b := by
  refine ⟨mooreDirichletOperator hα slots (v + u.val), ?_⟩
  apply mooreDirichletOperator_latticePeriodic hΩ hKΩ hΩper hKper hα slots
  change LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v + OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hv.add u.property.2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

/-- Matrix of an endomorphism with the Hessian's order of its two indices. -/
def operatorCoordinateMatrix {n s : ℕ} :
    (CoordinateSpace n s →L[ℝ] CoordinateSpace n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (coordinateVector i)) (coordinateVector j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (coordinateVector i)) (coordinateVector j) =
      inner ℝ (H (coordinateVector i)) (coordinateVector j) +
        inner ℝ (K (coordinateVector i)) (coordinateVector j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (coordinateVector i)) (coordinateVector j) =
      c * inner ℝ (H (coordinateVector i)) (coordinateVector j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_RealOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

def detOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)

/-- Polynomial real coefficient operator of the determinant equation,
defined and smooth even away from the positive cone. -/
def detRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (detOperatorFunctional A)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Solvability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def MooreDirichletSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat,
    ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, w ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots w) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

local instance continuityBaseFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
def IsPathBanachBase
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_InitialDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- The initial density is the actual determinant of the defining-function
solution, not separately supplied data. -/
def initialDensity {n : ℕ} (B₀ r : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + r y) x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Method
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology

namespace OAI.Analysis.PDE.Dirichlet

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def SmoothPathSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) (t : ℝ) : Prop :=
  ∃ s : SmoothPathSolution e lat r B₀ F₀ F₁, s.t = t

open scoped ComplexOrder Matrix.Norms.Elementwise
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Path_LimitData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

/-- A limit of actual density-path solutions, retaining its closed-domain
jet, equation, boundary values and a convergent subsequence. This records
the outcome of compactness, not an assumption of solvability. -/
structure BanachPathLimit {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (β : ℝ)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ) where
  value : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β
  periodic : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value value))
  boundary : ∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value value x = B₀ x
  admissible : ∀ x : {x | r x ≤ 0},
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x) =
      densityPath F₀ F₁ t x ∧
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x)).PosDef
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  converges : ∀ x : {x | r x ≤ 0},
    Tendsto (fun k ↦ B₀ x + (s (subsequence k)).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value value x))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_PathData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

local instance pathDataFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathDataFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathDataSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathDataSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Uniform lower-order data already proved for the actual nonlinear path.
The constructor theorem below derives this record from the manuscript's
geometric and fixed-density assumptions. -/
structure InteriorThirdPathData (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : E → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
  exponent : ℝ
  exponent_pos : 0 < exponent
  exponent_lt_one : exponent < 1
  normBound : ℝ
  normBound_pos : 0 < normBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  densityBound : ℝ
  densityBound_nonneg : 0 ≤ densityBound
  jets : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : E), r x < 0 → ∀ v : E,
    lower*‖v‖^2 ≤ inner ℝ v
      (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x-fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Closed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace (n+1) 4

local instance continuityClosedFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityClosedFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityClosedSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityClosedSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- The precise regularity conclusion needed in the closedness step.
It concerns the already constructed actual Banach limit. -/
def HasC4PathLimits
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t),
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Step
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance continuityStepFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityStepC2Group {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_InverseOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
local instance inverseOperatorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorC2Group {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseOperatorC2Space_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseOperatorC2Module {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

local instance inverseOperatorC2Bounded_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance inverseOperatorC2Continuous_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
def restrictedMooreDerivative
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap D ℝ α :=
  (fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩD) (α := α) e lat).subtypeL

def HasRestrictedMooreLowerBound
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) : Prop :=
  ∃ C > 0, ∀ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    ‖u‖ ≤ C*‖restrictedMooreDerivative hΩD hα e lat g u‖

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_InverseEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local notation "E" => CoordinateSpace n 4
local instance inverseEstimateFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateC2Group {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance

local instance inverseEstimateC2Space_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
def HasMooreSolutionBound {Ω D : Set E} (hΩD : Ω ⊆ D) {α : ℝ}
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (ψ : E → ℝ)
    (C : ℝ) (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) : Prop :=
  ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖U‖ ≤ C*‖f‖ ∧
    U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
    ∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_InverseFamilyCompactness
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
local notation "E" => CoordinateSpace (n+1) 4

local instance inverseFamilyFirstGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilySecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilySecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyThirdGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyThirdSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyC2Group_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseFamilyC2Space_r568231_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
def HasC3CompactLimit
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) : Prop :=
    ∃ (φ : ℕ → ℕ) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2)) (ψ : E → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (φ k)))) atTop (𝓝 g) ∧
      ContDiff ℝ 3 ψ ∧ LatticePeriodic e lat ψ ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) ∧
      (∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_GeometricCurves
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance geometricCurvesHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.geometricCurvesFirstGroup
local instance geometricCurvesFirstSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondGroup_r568231_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondSpace_r568231_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance

/-- The precise output used from the parameterized implicit-function
argument. It asserts existence of actual Banach-space curves and their
pointwise geometric identity, not spatial differentiability of the solution. -/
def HasGeometricSolutionCurves
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : PeriodicDomainDeformation e b r,
    ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_GeometricFamilies
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance geometricCurvesHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.ParameterDeformation.geometricCurvesFirstGroup
local instance geometricCurvesFirstSpace_r568231_2 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondGroup_r568231_2 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondSpace_r568231_2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance

/-- The precise output used from the parameterized implicit-function
argument. It asserts existence of actual Banach-space curves and their
pointwise geometric identity, not spatial differentiability of the solution. -/
def HasGeometricSolutionFamilies
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
    ∃ U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_GeometricFamilies
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The exact combined external/spatial-flow implicit-family output.
Smoothness is required on one open parameter neighborhood, and the
identity is uniform over the closed physical domain. -/
def HasJointGeometricSolutionFamiliesAt
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) (f : Z × E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) (p₀ : Z) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r,
    ∃ U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ W : Set (Z × T),
      IsOpen W ∧ (p₀,(0:T)) ∈ W ∧ ContDiffOn ℝ ∞ U W ∧
      ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,D.map (p.2,x))

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_C2Extension
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

section Geometric
variable [CompleteSpace T] {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The stationary family is admissible. In particular the geometric-family
property contains a genuine smooth parameter family even before any spatial
flow is selected. -/
def stationaryDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r where
  map := Prod.snd
  radius := 1
  radius_pos := zero_lt_one
  smooth := contDiff_snd
  at_zero := fun _ => rfl
  bijective := fun _ _ => Function.bijective_id
  inverse_smooth := by
    have he : (fun p : T × E => ParameterDeformation.inverseFamily Prod.snd p.1 p.2) = Prod.snd := by
      funext p
      exact Function.leftInverse_invFun Function.injective_id p.2
    rw [he]
    exact contDiff_snd.contDiffOn
  equivariant := fun _ _ _ => rfl
  open_domain := fun _ _ _ => Iff.rfl
  closed_domain := fun _ _ _ => Iff.rfl

end Geometric
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_SmoothGeometricCurves
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

def HasSmoothGeometricSolutionCurves
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : PeriodicDomainDeformation e b r,
    ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))

end OAI.Analysis.PDE.Dirichlet
end
end


