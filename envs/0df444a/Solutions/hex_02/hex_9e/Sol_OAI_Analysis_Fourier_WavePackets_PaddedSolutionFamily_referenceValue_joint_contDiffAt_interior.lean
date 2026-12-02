-- Prove2me | solution 1 for OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:57.199871+00:00
-- url     : https://prove2.me/submissions/b0749af0-b6df-4531-8ee1-548f96a1afc4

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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
import Definitions.hex_ad.hex_0d.Def_OAIQ538LSB004
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Theorems.hex_d7.hex_5a.Thm_OAI_Analysis_Fourier_WavePackets_PaddedSolutionFamily_hasJointGeometricSolutionFamiliesAt

section
-- module Solutions.OAIQ538LS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- d13f23b's `ContinuousLinearMap.IsInvertible.eventually_nhds`: invertible operators form an open set
(SurfaceImmersion primitives, q249). -/
theorem _root_.ContinuousLinearMap.IsInvertible.eventually_nhds {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E →L[𝕜] F} (hf : f.IsInvertible) : ∀ᶠ g in nhds f, g.IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  exact Filter.mem_of_superset (ContinuousLinearEquiv.nhds e) (by rintro _ ⟨e', rfl⟩; exact ⟨e', rfl⟩)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Inverse
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The explicit biholomorphic inverse in physical fixed-time coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem physicalCoordinates_left_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    physicalFiberInverse a τ (physicalFiberCoordinates a τ q) = q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let z := physicalEmbedding τ q
  have hYz : z none ≠ 0 := hY
  have ht : Real.sqrt 2 • τ = z none - z (some none) := by
    have h := imaginaryTime_physicalEmbedding τ q
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    change (z none - z (some none)) / (Real.sqrt 2 : ℂ) = τ at h
    rw [div_eq_iff hs] at h
    simpa only [Complex.real_smul, mul_comm] using h.symm
  have hH : inverseHeight a τ (physicalFiberCoordinates a τ q) = z none := by
    simp only [inverseHeight, physicalFiberCoordinates, Complex.real_smul, mul_div_cancel₀ _ ha']
    change (Real.sqrt 2 * τ + phi z) / fiberDenominator (ratio z) = z none
    rw [show (Real.sqrt 2 : ℂ) * τ = z none - z (some none) from ht,
      ← fiberDenominator_mul_height z]
    exact mul_div_cancel_left₀ _ hD
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, hH]
    exact physicalEmbedding_first τ q
  | some i =>
    simp only [physicalFiberInverse, physicalFiberCoordinates, hH]
    change ratio z i * z none = q (some i)
    rw [show ratio z i * z none = z (some (some i)) by simp [ratio, hYz]]
    simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]

theorem contDiffAt_physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (physicalFiberInverse a τ) u := by
  have hH : ContDiffAt ℂ ⊤ (inverseHeight a τ) u := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun v => Real.sqrt 2 • inverseHeight a τ v - τ) u
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_const
  | some i =>
    change ContDiffAt ℂ ⊤ (fun v => v (some i) * inverseHeight a τ v) u
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun v : Option (Fin d) → ℂ => v (some i)) u).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Parameters
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed compact parameter ball for the physical fibers. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem contDiffAt_physicalFiberInverse_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberInverse a p.1 p.2) (τ, u) := by
  have hH : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => inverseHeight a p.1 p.2) (τ, u) := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => Real.sqrt 2 • inverseHeight a p.1 p.2 - p.1) (τ, u)
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_fst
  | some i =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i) * inverseHeight a p.1 p.2) (τ, u)
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i)) (τ, u)).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Lattice
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem finite_latticeShiftHom_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖latticeShiftHom e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖latticeShiftHom e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (latticeShiftHom e b z)‖ := by
      simp [latticeShiftHom]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_TangentPeriodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_add (L : T →+ E) (f : E → F) (k : T) (x : E) :
    vectorPeriodization L f (x + L k) = vectorPeriodization L f x := by
  classical
  simpa only [vectorPeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))

omit [NormedSpace ℝ E] in
/-- A discrete injective period group has a uniform gap from zero. -/
theorem exists_positive_period_gap (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual combined energy in the original three real
extended-time coordinates, with ordinary Euclidean fiber volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_JointExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Joint-in-time smooth localization of the rational physical defining
function on any compact set of admissible complex times. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff

theorem contDiff_physicalEmbedding_joint (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
  apply ContDiff.add ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => (Real.sqrt 2)⁻¹ • p.1)
    exact contDiff_fst.const_smul _
  | some b =>
    cases b with
    | none =>
      change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => -(Real.sqrt 2)⁻¹ • p.1)
      exact contDiff_fst.const_smul _
    | some i => exact contDiff_const

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PhysicalTrivialization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

theorem physicalFiberTransport_self {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    physicalFiberTransport a τ τ q = q := by
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (hq.trans (by norm_num))
  exact OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hr.1 hr.2

theorem physicalFiberTransport_inverse {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    physicalFiberTransport a τ τ₀ (physicalFiberTransport a τ₀ τ q) = q := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  unfold physicalFiberTransport
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ _ ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
  exact physicalFiberTransport_self a τ₀ ha ht₀ hq

theorem contDiffAt_physicalCoordinates_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a p.1 p.2)
      (τ, q) := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hY).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (τ, q)
      (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt).div_const _
  | some i =>
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hY i).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (τ, q)
      (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt

theorem contDiffAt_physicalFiberTransport_joint {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a τ₀ p.1 p.2)
      (τ, q) := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀ (hq.trans (by norm_num))
  have hc := (contDiffAt_physicalCoordinates_joint a τ₀ q hr.1).comp (τ, q)
    (contDiffAt_const.prodMk contDiffAt_snd)
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ _ (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    (τ, q) (contDiffAt_fst.prodMk hc)

theorem contDiffAt_physicalFiberTransport_reverse_joint {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a p.1 τ₀ p.2)
      (τ, q) := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ hq
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (hq.trans (by norm_num))
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ₀ _ (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    (τ, q) (contDiffAt_physicalCoordinates_joint a τ q hr.1)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddedTrivialization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

theorem paddedPhysicalTransport_inverse (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ x) = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, paddedPhysicalTransport_split,
    physicalFiberTransport_inverse a τ₀ τ ha ht₀ ht hx]

theorem paddedPhysicalTransport_self (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) : paddedPhysicalTransport d a τ τ x = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, physicalFiberTransport_self a τ ha ht hx]

theorem contDiffAt_paddedPhysicalTransport_joint (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a τ₀ p.1 p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_joint a τ₀ τ ha ht₀ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

theorem contDiffAt_paddedPhysicalTransport_reverse_joint (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a p.1 τ₀ p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_reverse_joint a τ₀ τ ha ht hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FamilyHessianContinuity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The literal rational defining function is jointly smooth at every
closed physical-fiber point in the parameter annulus. -/
theorem contDiffAt_paddedPhysicalDefining_joint (d : ℕ) (a : ℝ)
    (ha : 0 < a) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4)
    (hp : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime p.1‖)
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0) :
    ContDiffAt ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2) p := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha hp
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hm : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime q.1) (paddedPhysicalSplit d q.2).2) := by
    have hi : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
        (OAI.Analysis.PDE.Green.energyComplexTime q.1,(paddedPhysicalSplit d q.2).2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk
        (contDiff_snd.comp ((paddedPhysicalSplit d).contDiff.comp contDiff_snd))
    exact (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).comp hi
  exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1/10) a _ hreg.1).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp p hm.contDiffAt

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ActualEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

theorem isOpen_physicalEnergyAnnulus (a : ℝ) : IsOpen (physicalEnergyAnnulus a) := by
  have hc := (OAI.Analysis.PDE.Green.contDiff_energyComplexTime 0).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Implicit
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The parameter trick does not require continuity of the action on a
full Hölder space. Global uniqueness identifies an arbitrary candidate with
the smooth local implicit branch. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

section ParameterTrick

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Smoothness of a uniquely determined candidate follows from parametric
IFT without assuming that the candidate is continuous in the Banach norm. -/
theorem contDiffAt_of_implicit_global_uniqueness
    (Q : P × X → Y) {a : P} {x : X} {q : ℕ∞ω}
    (hQ : ContDiffAt ℝ q Q (a, x)) (hq : q ≠ 0)
    (hderiv : ((fderiv ℝ Q (a, x)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible)
    (c : P → X) {S : Set X} (hS : S ∈ 𝓝 x)
    (hunique : ∀ᶠ t in 𝓝 a, ∀ y ∈ S, Q (t, y) = Q (a, x) → y = c t) :
    ContDiffAt ℝ q c a := by
  let g : P → X := hQ.implicitFunction hq hderiv
  have hg : ContDiffAt ℝ q g a := hQ.contDiffAt_implicitFunction hq hderiv
  have hga : g a = x := hQ.implicitFunction_apply_self hq hderiv
  have hgS : ∀ᶠ t in 𝓝 a, g t ∈ S := by
    have ht : Tendsto g (𝓝 a) (𝓝 x) := by simpa only [hga] using hg.continuousAt.tendsto
    exact ht hS
  have he : c =ᶠ[𝓝 a] g := by
    filter_upwards [hunique, hgS, hQ.eventually_apply_implicitFunction hq hderiv]
      with t ht hgt hQt
    exact (ht (g t) hgt hQt).symm
  exact hg.congr_of_eventuallyEq he

end ParameterTrick

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ParametricInverse
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smooth dependence of actual global inverses follows from parametric
IFT and injectivity. No continuity assumption is made on `invFun`. -/
theorem contDiffAt_parametric_invFun
    (F : P × E → E) {a : P} {y : E} {q : ℕ∞ω} (hq : q ≠ 0)
    (hbij : ∀ᶠ t in 𝓝 a, Function.Bijective (fun x ↦ F (t, x)))
    (hF : ContDiffAt ℝ q F (a, Function.invFun (fun x ↦ F (a, x)) y))
    (hD : (fderiv ℝ (fun x ↦ F (a, x))
      (Function.invFun (fun x ↦ F (a, x)) y)).IsInvertible) :
    ContDiffAt ℝ q (fun ty : P × E ↦ Function.invFun (fun x ↦ F (ty.1, x)) ty.2) (a, y) := by
  let x := Function.invFun (fun x ↦ F (a, x)) y
  have hx : F (a, x) = y := Function.invFun_eq ((hbij.self_of_nhds).surjective y)
  let Q : (P × E) × E → E := fun p ↦ F (p.1.1, p.2) - p.1.2
  have hQ : ContDiffAt ℝ q Q ((a, y), x) :=
    (hF.comp ((a, y), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hdQ : DifferentiableAt ℝ Q ((a, y), x) := hQ.differentiableAt hq
  have hslice : DifferentiableAt ℝ (fun z ↦ F (a, z)) x :=
    (hF.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hq
  have hpart : ((fderiv ℝ Q ((a, y), x)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E)) = fderiv ℝ (fun z ↦ F (a, z)) x := by
    have hi : HasFDerivAt (fun z : E ↦ ((a, y), z))
        (ContinuousLinearMap.inr ℝ (P × E) E) x := by
      change HasFDerivAt (fun z : E ↦ ((a, y), z))
        ((0 : E →L[ℝ] P × E).prod (ContinuousLinearMap.id ℝ E)) x
      simpa only [id_eq] using
        (hasFDerivAt_const (a, y) x).prodMk (hasFDerivAt_id x)
    exact ((hdQ.hasFDerivAt.comp x hi).fderiv).symm.trans (hslice.hasFDerivAt.sub_const y).fderiv
  apply contDiffAt_of_implicit_global_uniqueness Q hQ hq (hpart ▸ hD) _
    (S := univ) univ_mem
  have ht : ∀ᶠ p : P × E in 𝓝 (a, y), Function.Bijective (fun z ↦ F (p.1, z)) :=
    (continuous_fst.tendsto (a, y)).eventually hbij
  filter_upwards [ht] with p hp z hz heq
  have he : F (p.1, z) = p.2 := by
    change F (p.1, z) - p.2 = F (a, x) - y at heq
    rw [hx, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact hp.injective (he.trans (Function.invFun_eq (hp.surjective p.2)).symm)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Shift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A small globally Lipschitz displacement gives an actual global
homeomorphism, not merely a formal first-order deformation. -/
theorem exists_homeomorph_of_lipschitz_displacement [CompleteSpace E] [Nontrivial E]
    (g : E → E) {K : NNReal} (hg : LipschitzWith K g) (hK : K < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + g x := by
  have happ : ApproximatesLinearOn (fun x : E ↦ x + g x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ K := by
    intro x hx y hy
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, id_eq,
      show x + g x - (y + g y) - (x-y) = g x - g y by abel] using hg.norm_sub_le x y
  have hsmall : Subsingleton E ∨ K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simpa using hK
  exact ⟨happ.toHomeomorph (fun x : E ↦ x + g x) hsmall, fun _ ↦ rfl⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ShiftGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mapsTo_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) : MapsTo F S S := by
  intro x hx
  by_contra hn
  have he : F (F x) = F x := hoff (F x) hn
  have hxF : F x = x := hi he
  exact hn (hxF.symm ▸ hx)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_ChartCutoffs
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem disjoint_period_translates_of_radius (L : T →+ E)
    {d R : ℝ} (hgap : ∀ z : T, z ≠ 0 → d ≤ ‖L z‖) (hR : 2 * R < d) (a : E) :
    ∀ x z w, x + L z ∈ closedBall a R → x + L w ∈ closedBall a R → z = w := by
  intro x z w hz hw
  by_contra hne
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hne
  have hl := hgap (z - w) hzw
  have ht := dist_triangle (x + L z) a (x + L w)
  have he : dist (x + L z) (x + L w) = ‖L (z-w)‖ := by
    simp only [dist_eq_norm, map_sub]
    congr 1
    abel
  rw [he, dist_comm a] at ht
  have hz' : dist (x + L z) a ≤ R := hz
  have hw' : dist (x + L w) a ≤ R := hw
  linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
theorem periodicPerturbation_add (L : T →+ E) (h : E → E) (z : T) (x : E) :
    periodicPerturbation L h (x + L z) = periodicPerturbation L h x + L z := by
  simp only [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization_add]
  abel

omit [NormedSpace ℝ E] in
theorem periodicPerturbation_at (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (x : E) (z : T) (hz : x + L z ∈ K) :
    periodicPerturbation L h x = x + h (x + L z) := by
  classical
  unfold periodicPerturbation OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization
  congr 1
  apply tsum_eq_single z
  intro w hw
  apply hs
  intro hh
  exact hw (hdis x w z hh hz)

omit [NormedSpace ℝ E] in
theorem periodicPerturbation_eq_self (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (x : E) (hx : ∀ z, x + L z ∉ K) :
    periodicPerturbation L h x = x := by
  have he : (fun z ↦ h (x + L z)) = 0 := funext (fun z ↦ hs _ (hx z))
  rw [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization, he]
  change x + (∑' _ : T, (0 : E)) = x
  rw [tsum_zero, add_zero]

omit [NormedSpace ℝ E] in
/-- Disjoint translated patches preserve actual inverse identities. -/
theorem periodicPerturbation_leftInverse (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hinv : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x)) :
    Function.LeftInverse (periodicPerturbation L g) (periodicPerturbation L h) := by
  classical
  intro x
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    have hm : MapsTo (fun x ↦ x + h x) K K :=
      mapsTo_of_injective_eq_self_off hinv.injective (fun x hx ↦ by simp [hs x hx])
    have he : periodicPerturbation L h x + L z = (x + L z) + h (x + L z) := by
      rw [periodicPerturbation_at L h hs hdis x z hz]
      abel
    rw [periodicPerturbation_at L g gs hdis _ z (he.symm ▸ hm hz), he,
      periodicPerturbation_at L h hs hdis x z hz]
    have hh := hinv (x + L z)
    dsimp at hh
    have : h (x + L z) + g (x + L z + h (x + L z)) = 0 := by
      apply add_left_cancel (a := x + L z)
      simpa only [add_assoc, add_zero] using hh
    simpa only [add_assoc, add_zero] using congrArg (fun y ↦ x + y) this
  · have ho : ∀ z, x + L z ∉ K := by simpa only [not_exists] using hx
    rw [periodicPerturbation_eq_self L h hs x ho, periodicPerturbation_eq_self L g gs x ho]

omit [NormedSpace ℝ E] in
theorem periodicPerturbation_bijective (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hl : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x))
    (hr : Function.LeftInverse (fun x ↦ x + h x) (fun x ↦ x + g x)) :
    Function.Bijective (periodicPerturbation L h) :=
  ⟨(periodicPerturbation_leftInverse L h g hs gs hdis hl).injective,
    (periodicPerturbation_leftInverse L g h gs hs hdis hr).surjective⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_CompactDeformation
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace Z] [CompleteSpace E] in
theorem fderiv_slice_right {h : Z × E → E} (hh : Differentiable ℝ h) (t : Z) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv

omit [CompleteSpace Z] [CompleteSpace E] in
/-- Compact spatial support makes the smallness of the derivative uniform in
space. The parameter dependence is genuinely joint, not pointwise. -/
theorem eventually_uniform_fderiv_small
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Z), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : Z × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : Z) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    ParameterDeformation.fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : Z), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε

/-- Compactly supported smooth deformations of the identity are actual global
smooth diffeomorphisms for a common open interval of parameters. -/
theorem exists_smooth_compact_deformation_inverse [Nontrivial E]
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | ‖p.1‖ < d} := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hi.eventually_nhds
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (ParameterDeformation.eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : Z) (ht : ‖t‖ < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, dist_zero_right] using ht
  have hbij (t : Z) (ht : ‖t‖ < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : Z × E ↦ p.2 + h p) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · have hopen : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hsmall p.1 hp _).trans_le (min_le_right _ _)

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_PeriodizationSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
theorem locallyFinite_compact_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith

theorem contDiffAt_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : Z × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := ParameterDeformation.locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : Z × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq

theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set Z} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)

theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_PeriodicInverse
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]

/-- Periodizing disjoint compact deformations produces an actual jointly smooth
family of global inverses. This is the geometric, rather than formal, change
of variables used for boundary regularity. -/
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : Z × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | ‖p.1‖ < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := ParameterDeformation.exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : Z × E → E := fun p ↦
    if ‖p.1‖ < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, ite_eq_left ht, add_sub_cancel] using he
  have hgf (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : ‖t‖ < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change ‖p.1‖ < d at hp
    simp [g, hp]
  have hperbij (t : Z) (ht : ‖t‖ < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : Z × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | ‖p.1‖ < d} := by
    exact contDiffOn_snd.add (ParameterDeformation.contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_InteriorDeformation
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem mem_iff_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact mapsTo_of_injective_eq_self_off hi hoff hx

/-- Genuine periodic translations near an interior point, obtained by
periodizing a compact smooth cutoff. The family fixes the complement of
the domain, so bijectivity proves exact domain preservation. -/
theorem exists_periodic_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R] <;> linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : Z × E → E := fun p ↦ b p.2 • A p.1
  have hh : ContDiff ℝ ∞ h := (b.contDiff.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hs (t : Z) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : Z) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply periodicPerturbation_eq_self L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    exact ParameterDeformation.mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : Z),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := periodicPerturbation_at L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change periodicPerturbation L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]

/-- Specialization to a periodic sublevel. Both the open domain and its
closed counterpart are preserved, while the entire nonnegative side is
fixed pointwise. The defining function itself need not be invariant. -/
theorem exists_periodic_sublevel_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha A
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_GeometricFamilies
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace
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

omit [Fintype ι] in
theorem latticeShiftHom_injective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he

omit [Fintype ι] in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]

section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem exists_interior_periodicDomainDeformation
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (ParameterDeformation.latticePeriodic_add_shift e b hrp) ha A
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩


end Geometry
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

section Data
variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "T" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4
local notation "P" => (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)

theorem PaddedPhysicalDataAt.defining_eq
    {a : ℝ} {z : T} {b : Basis ι ℝ P} {B F : T × E → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) {x : E}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0) :
    D.defining x = paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x :=
  (hD.defining_germ x hx).eq_of_nhds

theorem PaddedPhysicalDataAt.interior
    {a : ℝ} {z : T} {b : Basis ι ℝ P} {B F : T × E → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) (x : E) :
    D.defining x < 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 := by
  constructor
  · intro hx
    rwa [hD.defining_eq ((hD.closed x).mp hx.le)] at hx
  · intro hx
    rwa [hD.defining_eq hx.le]

end Data

namespace PaddedSolutionFamily

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "T" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4

variable {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
  (S : PaddedSolutionFamily d a b B F)

theorem referenceValue_inverse (ha : 0 < a) {z₀ z : T}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {y : E} (hy : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    S.referenceValue z₀
      (z,paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y) =
      S.physicalValue (z,y) := by
  unfold PaddedSolutionFamily.referenceValue PaddedSolutionFamily.physicalValue
  rw [paddedPhysicalTransport_inverse d a _ _ ha hz hz₀ hy]

end PaddedSolutionFamily

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_ParameterExtraction
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z T H : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {E F : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
/-- A full spatial translation family gives joint interior smoothness
directly, rather than merely separate parameter and spatial smoothness. -/
theorem contDiffAt_joint_of_translation_family
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {z₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (z₀,0))
    {f : Z × E → F}
    (he : (fun p : Z × E ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) ⟨x₀,hx₀⟩) =ᶠ[𝓝 (z₀,0)]
      fun p ↦ f (p.1,x₀+p.2)) :
    ContDiffAt ℝ ∞ f (z₀,x₀) := by
  have hs : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2)) (z₀,0) :=
    ((jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) ⟨x₀,hx₀⟩).contDiff.contDiffAt.comp
      (z₀,0) hU).congr_of_eventuallyEq he.symm
  have hm : ContDiffAt ℝ ∞ (fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hs' : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2))
      ((fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀)) := by
    simpa only [sub_self] using hs
  simpa only [Function.comp_def,← add_sub_assoc,add_sub_cancel_left,Prod.mk.eta]
    using hs'.comp (z₀,x₀) hm

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_Interior
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder

variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
/-- The literal joint implicit-family identity and a local translation
flow imply actual joint smoothness in external parameters and space. -/
theorem joint_contDiffAt_of_interior_flow
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} {p₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (p₀,0))
    {Φ : E × E → E} {f : Z × E → ℝ}
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:E)), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun q : E × E ↦ Φ q) =ᶠ[𝓝 (0,x₀)] fun q ↦ q.2+q.1) :
    ContDiffAt ℝ ∞ f (p₀,x₀) := by
  apply ParameterDeformation.contDiffAt_joint_of_translation_family hx₀ hU
  have ht : Tendsto (fun p : Z × E ↦ (p.2,x₀)) (𝓝 (p₀,0)) (𝓝 (0,x₀)) :=
    (continuous_snd.prodMk continuous_const).tendsto (p₀,0)
  filter_upwards [hvalue,ht.eventually hflow] with p hp hflowp
  rw [hp ⟨x₀,hx₀⟩]
  change f (p.1,Φ (p.2,x₀)) = f (p.1,x₀+p.2)
  rw [hflowp]

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Joint_GeometricFamilies
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] [Nontrivial E]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ} {f : Z × E → ℝ}
  {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ} {p₀ : Z}

omit [FiniteDimensional ℝ Z] in
theorem HasJointGeometricSolutionFamiliesAt.joint_contDiffAt_interior
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩD α p₀)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) : ContDiffAt ℝ ∞ f (p₀,a) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.joint_contDiffAt_of_interior_flow (hΩD ha)
    ((hU (p₀,0) hp).contDiffAt (hW.mem_nhds hp)) hvalue hD

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_Interior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped Topology ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}
local notation "PT" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "PE" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4
variable (S : PaddedSolutionFamily (n+1) a
  (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
  (hh : 0 < h)
  (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
    (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
include hh hfreq

/-- At its reference parameter, the genuine family is jointly smooth
at every strictly interior spatial point. -/
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_self
    {z : PT} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : PE}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z) (z,x) := by
  have hΩK : {y | (S.data z).defining y < 0} ⊆ {y | (S.data z).defining y ≤ 0} := by
    intro y hy
    exact show (S.data z).defining y ≤ 0 from (show (S.data z).defining y < 0 from hy).le
  have hc := S.hasJointGeometricSolutionFamiliesAt (T := PE) hh hfreq hz
    (α := 1/2) (by norm_num) (by norm_num) hΩK
  exact hc.joint_contDiffAt_interior (S.data z).defining_smooth.continuous
    (S.data z).defining_periodic (((S.physical z hz).interior x).mpr hx)

/-- Moving back by the actual inverse fiber map gives joint smoothness
of the chosen physical solution on the moving strict interior. -/
theorem PaddedSolutionFamily.physicalValue_joint_contDiffAt_interior
    {z : PT} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : PE}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ S.physicalValue (z,x) := by
  let H : PT × PE → PT × PE := fun p =>
    (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) (OAI.Analysis.PDE.Green.energyComplexTime z) p.2)
  have hc : ContDiff ℝ ∞ (fun p : PT × PE => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_reverse_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ H (z,x) := contDiffAt_fst.prodMk hcomp
  have hHself : H (z,x) = (z,x) := by
    dsimp only [H]
    rw [paddedPhysicalTransport_self (n+1) a _ ha hz.1.le hx.le]
  have hs : ContDiffAt ℝ ∞ (S.referenceValue z) (H (z,x)) := by
    rw [hHself]
    exact S.referenceValue_joint_contDiffAt_self hh hfreq hz hx
  apply (hs.comp (z,x) hH).congr_of_eventuallyEq
  have hnear : ∀ᶠ p : PT × PE in 𝓝 (z,x),
      paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 < 0 :=
    (contDiffAt_paddedPhysicalDefining_joint (n+1) a ha (z,x) hz.1.le hx.le).continuousAt
      |>.eventually_lt continuousAt_const hx
  have hznear : ∀ᶠ p : PT × PE in 𝓝 (z,x), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    continuous_fst.continuousAt.preimage_mem_nhds (OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a |>.mem_nhds hz)
  filter_upwards [hnear,hznear] with p hp hpz
  exact (S.referenceValue_inverse ha hz.1.le hpz.1.le hp.le).symm

/-- Joint interior smoothness holds in any fixed reference fiber, not
only when its reference parameter is the current parameter. -/
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior_oai
    {z₀ z : PT} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {x : PE} (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z₀) (z,x) := by
  let y := paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  have hy : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    dsimp only [y]
    rwa [paddedPhysicalTransport_defining (n+1) a _ _ ha hz.1.le hx.le]
  have hc : ContDiff ℝ ∞ (fun p : PT × PE => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ (fun p : PT × PE =>
      (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2))
      (z,x) := contDiffAt_fst.prodMk hcomp
  exact (S.physicalValue_joint_contDiffAt_interior hh hfreq hz hy).comp (z,x) hH

end OAI.Analysis.Fourier.WavePackets
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior_oai.{u_1} := @OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior_oai.{u_1}
