-- Prove2me | Definitions.hex_95.hex_ea.Def_OAIQ538LSB007
-- name    : OAIQ538LSB007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T13:16:33.291294+00:00
-- url     : https://prove2.me/theorems/95eac997-e933-5129-a296-637a1da0d255
-- title:
--   Definitions bundle OAIQ538LSB007 of the split of OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 198 declarations of OpenAI's Lean: 130 definitions, 2 instances and 66 theorems. The definitions and types are `OAI.Analysis.PDE.Elliptic.fourthJetHolderNorm`, `OAI.Analysis.PDE.Elliptic.fourthTanHolderNorm`, `OAI.Analysis.PDE.Schauder.baseDualGroup`, `OAI.Analysis.PDE.Schauder.baseDualSpace`, `OAI.Analysis.PDE.Schauder.baseSecondGroup`, `OAI.Analysis.PDE.Schauder.baseSecondSpace`, `OAI.Analysis.PDE.Schauder.deformationDualGroup`, `OAI.Analysis.PDE.Schauder.deformationDualSpace`, `OAI.Analysis.PDE.Schauder.deformationEndGroup`, `OAI.Analysis.PDE.Schauder.deformationEndSpace`, `OAI.Analysis.PDE.Schauder.deformationHessianDualSpace`, `OAI.Analysis.PDE.Schauder.deformationHessianEndGroup`, `OAI.Analysis.PDE.Schauder.deformationHessianEndSpace`, `OAI.Analysis.PDE.Schauder.deformationHessianMapGroup`, `OAI.Analysis.PDE.Schauder.deformationHessianMapSpace`, `OAI.Analysis.PDE.Schauder.deformationHessianSecondSpace`, `OAI.Analysis.PDE.Schauder.deformationMapGroup`, `OAI.Analysis.PDE.Schauder.deformationMapSpace`, `OAI.Analysis.PDE.Schauder.deformationSecondGroup`, `OAI.Analysis.PDE.Schauder.deformationSecondSpace`, `OAI.Analysis.PDE.Schauder.deformationZeroDualGroup`, `OAI.Analysis.PDE.Schauder.deformationZeroDualSpace`, `OAI.Analysis.PDE.Schauder.deformationZeroEndGroup`, `OAI.Analysis.PDE.Schauder.deformationZeroEndSpace`, `OAI.Analysis.PDE.Schauder.deformationZeroSecondGroup`, `OAI.Analysis.PDE.Schauder.deformationZeroSecondSpace`, `OAI.Analysis.PDE.Schauder.diffC2Module`, `OAI.Analysis.PDE.Schauder.fieldHolderGroup`, `OAI.Analysis.PDE.Schauder.fieldHolderSpace`, `OAI.Analysis.PDE.Schauder.fieldRealHolderGroup`, `OAI.Analysis.PDE.Schauder.fieldRealHolderSpace`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficient1Group`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficient1Space`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficient2Group`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficient2Space`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficientEndGroup`, `OAI.Analysis.PDE.Schauder.fourthPathCoefficientEndSpace`, `OAI.Analysis.PDE.Schauder.frechetHolderGroup`, `OAI.Analysis.PDE.Schauder.frechetHolderSpace`, `OAI.Analysis.PDE.Schauder.globalThirdFirstGroup` and 90 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/LinearAlgebra, lean/OAI/MeasureTheory, in whole or in part: `Moore_NullLagrangian`, `PDE_Elliptic_Boundary_Fourth_Jet`, `PDE_Elliptic_Boundary_Fourth_Tangential`, `PDE_Schauder_Boundary_Jet_LiftGeometry`, `PDE_Schauder_Boundary_Jet_LiftPullback`, `PDE_Schauder_Boundary_Jet_LiftRegularization`, `PDE_Schauder_Calculus_Boundary_EvenExtension`, `PDE_Schauder_Calculus_Boundary_MollifierScaling`, `PDE_Schauder_Calculus_Boundary_Reflection`, `PDE_Schauder_Calculus_Boundary_SmallCoefficients`, `PDE_Schauder_Calculus_Deformation_Base`, `PDE_Schauder_Calculus_Deformation_Differential`, `PDE_Schauder_Calculus_Deformation_Fields`, `PDE_Schauder_Calculus_Deformation_Hessian`, `PDE_Schauder_Calculus_Deformation_Inverse`, `PDE_Schauder_Calculus_Deformation_Operator`, `PDE_Schauder_Calculus_Deformation_Zero`, `PDE_Schauder_Calculus_HolderDerivative`, `PDE_Schauder_Calculus_HolderFDeriv`, `PDE_Schauder_Calculus_HolderTranspose`, `PDE_Schauder_Calculus_Interior_MooreGlobalJet`, `PDE_Schauder_Calculus_Interior_MoorePhysical`, `PDE_Schauder_Calculus_Interior_MooreThird`, `PDE_Schauder_Calculus_Interior_PathThird`, `PDE_Schauder_Calculus_Interior_ThirdPointwise`, `PDE_Schauder_Calculus_LatticeLinearization`, `PDE_Schauder_Calculus_MooreFieldDerivative`, `PDE_Schauder_Calculus_Parameter_Hessian`, `PDE_Schauder_Calculus_Parameter_Inverse`, `PDE_Schauder_Calculus_Parameter_MooreOperator`, `PDE_Schauder_Calculus_Parameter_ValueCore`, `PDE_Schauder_Calculus_Parameter_Zero`, `PDE_Schauder_Calculus_Periodic_ParameterSmooth`, `PDE_Schauder_Calculus_Schauder_BanachData`, `PDE_Schauder_Calculus_Schauder_Cutoff`, `PDE_Schauder_Calculus_Schauder_MatrixFunctional`, `PDE_Schauder_Calculus_Schauder_NearCutoff`, `PDE_Schauder_Calculus_Schauder_Truncation`, `PDE_Schauder_Dirichlet_PathFourthCoefficient`, `PDE_Schauder_Dirichlet_UniformThirdRegularity`, `PDE_Variational_ExtensionMap`, `PDE_Variational_ZeroExtension`, `PDE_Variational_ZeroTraceApproximation`, `PDE_Weak_Boundary_Chart_Coefficient`, `PDE_Weak_Boundary_Chart_Linear`, `PDE_Weak_Boundary_GradientPullback`, `PDE_Weak_Boundary_H1Pullback`, `PDE_Weak_Boundary_H1Translation`, `PDE_Weak_Boundary_OperatorEntries`, `PDE_Weak_Elliptic_BoundaryTraceBox`, `PDE_Weak_Elliptic_Classical_Divergence`, `PDE_Weak_Elliptic_Difference`, `PDE_Weak_Elliptic_GlobalBoundaryGlue`, `PDE_Weak_Elliptic_H1`, `PDE_Weak_Elliptic_H1Subspace`, `PDE_Weak_Elliptic_L2`, `PDE_Weak_Elliptic_SmoothBounded`, `PDE_Weak_Elliptic_TestSupport`.
--
--   **Imports.** It imports the bundles `OAIQ538LSB000`, `OAIQ538LSB001`, `OAIQ538LSB002`, `OAIQ538LSB003` and `OAIQ538LSB004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ538LSB009` and `OAIQ538LSB010`; the statements `OAI.Analysis.PDE.Schauder.DeformationFields.zero_slice_linearization_eq`, `OAI.Analysis.PDE.Schauder.LatticeJetLifts.affine_linearization_eq` and `OAI.Analysis.PDE.Schauder.moore_interior_third_physical_schauder`; the proofs of `OAI.Analysis.Fourier.LocalSmoothing.logarithmic_refinement`, `OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets`, `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound`, `OAI.Analysis.PDE.Concentration.packet_input_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_output_energy_bound`, `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution`, `OAI.Analysis.PDE.Dirichlet.exists_C3_moore_dirichlet_solution_unconditional`, `OAI.Analysis.PDE.Dirichlet.mooreDirichletSolvable_of_uniform_schauder`, `OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data`, `OAI.Analysis.PDE.Elliptic.exists_uniform_fourth_holder_of_operator`, `OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_fourth_holder`, `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family` and `OAI.Analysis.PDE.Schauder.ParameterJetFields.exists_positive_implicit_family_open`.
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
import Definitions.hex_80.hex_6c.Def_OAIQ538LSB000
import Definitions.hex_c2.hex_03.Def_OAIQ538LSB001
import Definitions.hex_d4.hex_0a.Def_OAIQ538LSB002
import Definitions.hex_1f.hex_fa.Def_OAIQ538LSB003
import Definitions.hex_ad.hex_0d.Def_OAIQ538LSB004

section
-- module Solutions.OAIQ538LS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ538LS.Moore_NullLagrangian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The rank-one differential identity of the Moore cofactor, the algebraic
null-Lagrangian input to cofactor divergence. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

def mooreDifferentialCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (mooreDifferentialLinear n A).toContinuousLinearMap

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth even radial cutoffs for the sharp near/far Schauder decomposition. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radialCutoff_nonneg (r : ℝ) (y : E) : 0 ≤ radialCutoff r y := Real.smoothTransition.nonneg _
theorem radialCutoff_le_one (r : ℝ) (y : E) : radialCutoff r y ≤ 1 := Real.smoothTransition.le_one _

theorem radialCutoff_zero {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y‖) : radialCutoff r y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he : ‖r⁻¹ • y‖ = ‖y‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  rw [he]
  have hq : 2 ≤ ‖y‖ / r := (le_div_iff₀ hr).mpr hy
  nlinarith

theorem hasCompactSupport_radialCutoff [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialCutoff (E := E) r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * r))
  intro y hy
  have hn : radialCutoff r y ≠ 0 := hy
  simp only [mem_closedBall, dist_zero_right]
  by_contra hh
  exact hn (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hh)))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Truncation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Globally smooth, even far-field Newtonian kernels and their odd derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def truncatedNewtonianEntry (m : ℕ) (v w : E) (r : ℝ) (y : E) : ℝ :=
  (1 - radialCutoff r y) * newtonianEntry m v w y

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_NearCutoff
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The near contribution with a smooth cutoff has the expected r^α bound. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

def nearSingularPart {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, radialCutoff r y * compensatedNewtonianEntry f x v w y

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BanachData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The closed Banach space of Hölder data supported in a fixed ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

instance instSupportedHolderNormedGroup (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (SupportedHolder m α R) := inferInstance

instance instSupportedHolderNormedSpace (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (SupportedHolder m α R) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_MatrixFunctional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real matrix coefficients as bounded functionals on the genuine Fréchet Hessian. -/

noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

def matrixHessianFunctional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanHessian m →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun B := ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by
      intro B C
      simp only [add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c B
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
    (∑ i : Fin m, ∑ j : Fin m, |A i j|) (by
      intro B
      change |∑ i : Fin m, ∑ j : Fin m,
        A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      calc
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (euclidean_bilinear_entry_le_norm B i j) (abs_nonneg _)
        _ = _ := by simp only [Finset.sum_mul])

theorem matrixHessianFunctional_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : EuclideanHessian m) :
    matrixHessianFunctional A B = ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

@[instance_reducible]
def fourthJetHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Tangential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

@[instance_reducible]
def fourthTanHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Reflection
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reflection and the zero-trace Hölder extension at a flat boundary. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def oddNormalExtension (e : E) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ inner ℝ e x then f x else -f (normalReflection e x)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftGeometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem normalProjection_eq_half (e : E) (he : ‖e‖ = 1) (x : E) :
    normalProjection e x = (1 / 2 : ℝ) • (x + normalReflection e x) := by
  rw [normalReflection_apply e x he]
  dsimp only [normalProjection]
  module

omit [FiniteDimensional ℝ E] in
theorem norm_normalProjection_le (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖normalProjection e x‖ ≤ ‖x‖ := by
  rw [normalProjection_eq_half e he, norm_smul, Real.norm_eq_abs]
  have hn : ‖normalReflection e x‖ = ‖x‖ := (normalReflection e).norm_map x
  have ht := norm_add_le x (normalReflection e x)
  rw [hn] at ht
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

omit [FiniteDimensional ℝ E] in
theorem norm_normalRegularizationMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalRegularizationMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [normalRegularizationMap_apply, Prod.norm_def, max_le_iff, one_mul]
  constructor
  · simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x
  · exact norm_normalProjection_le e he x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftPullback
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

attribute [local instance] OAI.Analysis.PDE.Schauder.pullFGGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pullFGSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.pullEGGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pullEGSpace
local instance pullFFGGroup_rcbf471_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFGSpace_rcbf471_1 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEGGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEGSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.pullEFGGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.pullEFGSpace
local instance pullFFFGGroup_rcbf471_1 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGSpace_rcbf471_1 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEEGGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEEGSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
theorem norm_precomposeJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeJet_apply L hL T

theorem norm_precomposeSecondJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] G) : ‖precomposeSecondJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeJet L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

theorem norm_precomposeSecondJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeSecondJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeSecondJet_apply L hL T

theorem norm_precomposeThirdJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) : ‖precomposeThirdJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeSecondJet (G := G) L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeSecondJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRegularization
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_add _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_zero _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem regularizedTrace_sub {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t x - h x =
      ∫ y, (boundaryMollifier m).normed volume y * (h (x - t • y) - h x) := by
  have hc : h x = ∫ y, (boundaryMollifier m).normed volume y * h x := by
    rw [integral_mul_const, (boundaryMollifier m).integral_normed, one_mul]
  change (∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)) - h x = _
  conv_lhs => rw [hc]
  rw [← integral_sub (integrable_regularizedTrace h hh t x)
    (((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (h x))]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem norm_regularizedTrace_sub_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x| ≤ ‖h‖ * |t| ^ α := by
  rw [regularizedTrace_sub _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous]
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x)‖ ≤
      (boundaryMollifier m).normed volume y * (‖h‖ * |t| ^ α) := by
    filter_upwards with y
    by_cases hy : (boundaryMollifier m).normed volume y = 0
    · simp [hy]
    have hymem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
      rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
      exact hy
    have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hymem).le
    have hd : ‖x - t • y - x‖ ≤ |t| := by
      have he : x - t • y - x = -(t • y) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hynorm (abs_nonneg t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ ((boundaryMollifier m).nonneg_normed y)
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (x - t • y) x
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hα) (norm_nonneg h))
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (‖h‖ * |t| ^ α)
  simpa only [Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_EvenExtension
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Even reflection is a norm-preserving fold onto the closed halfspace. -/

noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def normalFold (e x : E) : E := if 0 ≤ inner ℝ e x then x else normalReflection e x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MollifierScaling
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact affine covariance and cancellation for the boundary regularization. -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

theorem regularizedTrace_sub_const {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (c t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h y - c) t z = regularizedTrace h t z - c := by
  unfold regularizedTrace
  simp_rw [mul_sub]
  rw [integral_sub (integrable_regularizedTrace h hh t z)
    ((boundaryMollifier m).integrable_normed.mul_const c), integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]

theorem regularizedTrace_affine_data {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t s : ℝ) (z x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h (z + t • y)) s x =
      regularizedTrace h (t * s) (z + t • x) := by
  unfold regularizedTrace
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  simp only [smul_sub, smul_smul]
  abel

theorem regularizedTrace_affine_cancel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) =
    (fun p => regularizedTrace h (t • p + (0, z)).1 (t • p + (0, z)).2 - h z) := by
  funext p
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => h (z + t • y)) :=
    hh.comp (continuous_const.add (continuous_id.const_smul t))
  rw [regularizedTrace_sub_const (fun y => h (z + t • y)) hc, regularizedTrace_affine_data]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero,
    add_comm z]

theorem regularizedTrace_derivative_scaling {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) (1, 0)‖ =
    |t| ^ n * ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace h p.1 p.2) (t, z)‖ := by
  rw [regularizedTrace_affine_cancel h hh t z, norm_iteratedFDeriv_sub_const _ _ _ hn]
  have hs := norm_iteratedFDeriv_affine_scalar
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) ht (0, z) (1, 0) n
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add] using hs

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

local instance smallBoundarySecondGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

local instance holderCurveGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance holderCurveSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

def holderNormingEval (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM
  | Sum.inr q => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (OAI.Analysis.Normed.Function.Holder.DistinctPairs X →ᵇ F)).comp
        (OAI.Analysis.Normed.Function.Holder.holderGraph X F α).subtypeL)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Fields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

omit [ProperSpace E] [Fintype I] in
theorem latticePeriodic_comp_equivariant {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {g : E → F} (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (φ : E → E) (hφ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      φ (x+e.symm ((l:P),0)) = φ x+e.symm ((l:P),0)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g ∘ φ) := by
  intro x l
  change g (φ (e.symm ((e x).1+(l:P),(e x).2))) = g (φ x)
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x,hφ l]
  have h := hg (φ x) l
  simpa only [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) (φ x)] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Operator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
local instance deformationDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance deformationDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance deformationEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance deformationEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance deformationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance deformationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance deformationMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance deformationMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_MooreFieldDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {α : ℝ}
local notation "A" => OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α
attribute [local instance] OAI.Analysis.PDE.Schauder.fieldMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.fieldMatrixSpace
local instance fieldHolderGroup : NormedAddCommGroup A := inferInstance
local instance fieldHolderSpace : NormedSpace ℝ A := inferInstance
local instance fieldRealHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) := inferInstance
local instance fieldRealHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Zero
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance deformationZeroDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance deformationZeroDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance deformationZeroEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance deformationZeroEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance deformationZeroSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance deformationZeroSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Hessian
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
local instance deformationHessianDualGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance deformationHessianDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance deformationHessianEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance deformationHessianEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance deformationHessianSecondGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance deformationHessianSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance deformationHessianMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance deformationHessianMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ZeroExtension
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ}

def cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    CellCoordinates m → H := (Icc a b).indicator f

theorem memLp_cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (cellZeroExtension a b f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Difference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation identities for actual difference quotients. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F} (hu : Continuous u) :
    Continuous (differenceQuotient v h u) := by
  exact (hu.comp (continuous_id.add continuous_const) |>.sub hu).const_smul _

theorem contDiff_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : WithTop ℕ∞} (v : E) (h : ℝ) {u : E → F}
    (hu : ContDiff ℝ k u) : ContDiff ℝ k (differenceQuotient v h u) := by
  exact ((hu.comp (contDiff_id.add contDiff_const)).sub hu).const_smul _

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_TestSupport
attribute [-simp] _root_.OAI.Analysis.PDE.Variational.inner_coordinateTestVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem hasCompactSupport_differenceQuotient {u : X → ℝ}
    (hu : HasCompactSupport u) (v : X) (h : ℝ) :
    HasCompactSupport (differenceQuotient v h u) := by
  have ht := hu.comp_isClosedEmbedding (Homeomorph.addRight (h • v)).isClosedEmbedding
  have hs := ht.sub hu
  exact hs.comp_left (by simp : h⁻¹ • (0 : ℝ) = 0)

open OAI.Analysis.PDE.Variational
variable {m : ℕ}

theorem hasCompactSupport_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (OAI.Analysis.PDE.Variational.cellGradient u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht

/-- Distributional divergence equation against genuine smooth compactly
supported tests in the open domain. -/
def WeakDivergenceEquation (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) : Prop :=
  ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) = ∫ x, f x * φ x

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ExtensionMap
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
noncomputable section

namespace OAI.Analysis.PDE.Variational

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem cellZeroExtension_add (a b : CellCoordinates m)
    (f g : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (f+g) =ᵐ[volume] cellZeroExtension a b f + cellZeroExtension a b g := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add f g)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]

theorem cellZeroExtension_smul (a b : CellCoordinates m) (c : ℝ)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (c • f) =ᵐ[volume] c • cellZeroExtension a b f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c f)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]

def cellZeroExtensionLinear (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →ₗ[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) where
  toFun f := (memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_add a b f g)
  map_smul' c f := by
    change _ = c • (memLp_cellZeroExtension a b f).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_smul a b c f)

theorem norm_cellZeroExtensionLinear (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : ‖cellZeroExtensionLinear a b f‖ = ‖f‖ := by
  change ‖(memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)‖ = ‖f‖
  rw [Lp.norm_toLp, cellZeroExtension, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
    Lp.norm_def]

def cellZeroExtensionL2 (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) :=
  (cellZeroExtensionLinear a b).mkContinuous 1 (fun f ↦ by
    rw [norm_cellZeroExtensionLinear, one_mul])

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_L2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [μ.IsAddRightInvariant]

theorem memLp_differenceQuotient (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) : MemLp (differenceQuotient v h u) 2 μ :=
  ((hu.comp_measurePreserving (measurePreserving_add_right μ (h • v))).sub hu).const_smul h⁻¹

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_H1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The graph closure of genuine compactly supported smooth gradients. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) ×
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Variational_ZeroTraceApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational

open OAI.Analysis.PDE.Weak

variable {m : ℕ}

def truncateValue (u : CellCoordinates m→ℝ) (c : ℝ) : CellCoordinates m→ℝ :=
  fun x ↦ valueCutoff c (u x)

end OAI.Analysis.PDE.Variational
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_GradientPullback
attribute [-simp] _root_.OAI.Analysis.PDE.Variational.inner_coordinateTestVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual gradient transformation associated to a boundary chart. -/

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def chartGradientMap (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1)))))

theorem continuous_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ 1 G) : Continuous (chartGradientMap G) := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hp : Continuous (fun x => ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m + 1) => ℝ)).continuous.comp
      (by fun_prop)
  unfold chartGradientMap
  fun_prop

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- A coordinate linear map expressed in the Euclidean gradient space. -/
def coordinateTangentMap (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.toContinuousLinearMap.comp
    (T.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toContinuousLinearMap)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_Chart_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

/-- The genuine symmetric divergence-form coefficient transported through
a chart. The scalar weight will be the absolute Jacobian locally. -/
def chartCoefficient (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  w y • (chartGradientMap P (G y)).adjoint.comp
    ((A (G y)).comp (chartGradientMap P (G y)))

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_H1Pullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The gradient component of the genuine bounded H¹ chart pullback. -/

noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def chartGradientL2 (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) →L[ℝ]
      Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
  (zeroExtendL2 volume U hU).comp
    ((fieldMultiplierCLM (μ := volume.restrict U) (chartGradientMap G)
      (continuous_chartGradientMap hG).aestronglyMeasurable
      ((ae_restrict_iff' hU).mpr (Eventually.of_forall hM))).comp
      (boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap))

def chartH1Pair (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    H1Pair m →L[ℝ] H1Pair m :=
  (chartComposeL2 volume volume U hU G hG.continuous.measurable hc hmap).prodMap
    (chartGradientL2 U hU G hG hc hmap hM)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_H1Translation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation and difference quotients on the genuine H¹ graph closure.
The support statements apply both in the interior and to translations
parallel to a flat Dirichlet boundary. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def differenceH1Pair (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) : H1Pair m →L[ℝ] H1Pair m :=
  (differenceQuotientL2 (V := ℝ) volume v h).prodMap
    (differenceQuotientL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) volume v h)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_SmoothBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coordinateDerivative (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) (i : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellCoordinates m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)

def iteratedCoordinateDerivative : List (Fin (m + 1)) →
    (OAI.Analysis.PDE.Variational.CellCoordinates m → E) → OAI.Analysis.PDE.Variational.CellCoordinates m → E
  | [], f => f
  | i :: α, f => coordinateDerivative (iteratedCoordinateDerivative α f) i

def SmoothBounded (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖iteratedCoordinateDerivative α f x‖ ≤ C

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Boundary_OperatorEntries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Entrywise properties inherited from the actual real elliptic operator,
for use in normal derivative recovery. -/

noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def realOperatorEntry (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (i j : Fin (m + 1)) : ℝ := A (EuclideanSpace.single j 1) i

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_H1Subspace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

abbrev H1Hilbert (m : ℕ) := WithLp 2 (H1Pair m)

def h1HilbertEquiv : H1Hilbert m ≃L[ℝ] H1Pair m :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_BoundaryTraceBox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def traceLower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i - r) j t

def traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i + r) j t

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_Classical_Divergence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

def classicalDivergence (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : ℝ :=
  ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1)

end OAI.Analysis.PDE.Weak
end
end

section
-- module Solutions.OAIQ538LS.PDE_Weak_Elliptic_GlobalBoundaryGlue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension

variable {m : ℕ}

def closedDirichletValue (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := Ω.indicator v

end OAI.Analysis.PDE.Weak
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
local instance baseDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance baseDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance baseSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance baseSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Deformation_Differential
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
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] latticeJetsDualGroup latticeJetsDualSpace
  latticeJetsSecondGroup latticeJetsSecondSpace
local instance diffEndGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance diffEndSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance diffMapGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance diffMapSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance diffC2Module : Module ℝ H := inferInstance

end OAI.Analysis.PDE.Schauder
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
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
local instance inverseDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance inverseDualSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance inverseSecondGroup_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseSecondSpace_rcbf471_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance inverseC2Module : Module ℝ H := inferInstance
local instance inverseC2AddZero : AddZeroClass H := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderFDeriv
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

local instance frechetHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance frechetHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderTranspose
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Schauder.transposeHolderGroup
local instance transposeHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance

attribute [local instance] OAI.Analysis.PDE.Schauder.transposeFunctionGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.transposeFunctionSpace
local instance transposeTargetGroup_rcbf471_1 : NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance transposeTargetSpace_rcbf471_1 : NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
def holderTransposeOperatorLinear :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →ₗ[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) where
  toFun := holderTranspose
  map_add' A B := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl

theorem norm_holderTranspose_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) :
    ‖holderTranspose A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_holderTransposeLinear_le A)

def holderTransposeCLM :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →L[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) :=
  holderTransposeOperatorLinear.mkContinuous 1 (by
    intro A
    rw [one_mul]
    exact norm_holderTranspose_le A)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_ThirdPointwise
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local instance thirdPointwiseSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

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
local instance mooreThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MoorePhysical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m n : ℕ}
local notation "V" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance physicalThirdFirstGroup : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFirstSpace : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondSpace : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdSpace : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreGlobalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m n : ℕ}
local notation "V" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance globalThirdFirstGroup : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance globalThirdFirstSpace : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance globalThirdSecondGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance globalThirdSecondSpace : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance globalThirdThirdGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance globalThirdThirdSpace : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_PathThird
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance pathThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance pathThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_LatticeLinearization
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
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] latticeJetsDualGroup latticeJetsDualSpace
  latticeJetsSecondGroup latticeJetsSecondSpace
local instance latticeLinearC2Module : Module ℝ H := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_ParameterSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

universe u
variable {Z : Type} {E P V : Type*} {F : Type u} {ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

local instance smoothParameterHolderGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
local instance smoothParameterHolderSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterFunctionGroup
local instance smoothParameterTargetGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterFunctionSpace
local instance smoothParameterTargetSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_MooreOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance parameterOpDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterOpDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterOpEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterOpEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance parameterOpMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance parameterOpMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterHessianDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterHessianDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterHessianSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterHessianSecondSpace
local instance parameterHessianEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterHessianEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance parameterHessianMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance parameterHessianMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_Zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
attribute [local instance] latticeJetsDualGroup latticeJetsDualSpace
  latticeJetsSecondGroup latticeJetsSecondSpace
local instance parameterZeroEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterZeroEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance parameterZeroMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance parameterZeroMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
attribute [local instance] latticeJetsDualGroup latticeJetsDualSpace
  latticeJetsSecondGroup latticeJetsSecondSpace
local instance parameterInverseC2Module : Module ℝ H := inferInstance
local instance parameterInverseC2AddZero : AddZeroClass H := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_ValueCore
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Pointwise physical Hessian evaluation, independent of parameter and lattice types. -/
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance parameterCoreDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterCoreDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterCoreEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterCoreEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance parameterCoreMapGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance parameterCoreMapSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_PathFourthCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance fourthPathCoefficient1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficientEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthPathCoefficientEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_UniformThirdRegularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local instance uniformThird1Group_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance uniformThird1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Group_rcbf471_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end OAI.Analysis.PDE.Schauder
end
end


