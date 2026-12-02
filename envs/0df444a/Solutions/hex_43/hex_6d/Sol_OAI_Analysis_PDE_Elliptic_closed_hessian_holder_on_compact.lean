-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:18:36.621545+00:00
-- url     : https://prove2.me/submissions/1790f9cf-9ab8-47e7-94ed-e3e313c3f50d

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
import Definitions.hex_aa.hex_e1.Def_OAIQ538LSB011

section
-- module Solutions.OAIQ538LS.Moore_Elliptic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the Moore linearization through the faithful representation. -/

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped MatrixOrder ComplexOrder

theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e _ (realHessian_isSymm hf)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Nonnegativity at singular positive semidefinite matrices, obtained by
positive regularization and continuity of the actual determinant polynomial. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))

theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Concavity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Inverse variation and concavity of the logarithmic Moore determinant. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology

theorem hasDerivAt_complexMatrix_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) : HasDerivAt M N t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℂ))))
  convert! hd using 1
  · funext s
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  · ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]

theorem hasDerivAt_complexMatrix_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * N * (M t)⁻¹)) t := by
  have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hu
  have hui : (↑(u⁻¹) : Matrix I I ℂ) = (M t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd
  have hh := hd.comp_hasDerivAt t hM
  change HasDerivAt (fun s ↦ Ring.inverse (M s))
    (-((↑(u⁻¹) : Matrix I I ℂ) * N * (↑(u⁻¹) : Matrix I I ℂ))) t at hh
  rw [hui] at hh
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh

theorem hasDerivAt_complexInverseTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M D : ℝ → Matrix I I ℂ) (N E : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) (hD : HasDerivAt D E t) :
    HasDerivAt (fun s ↦ ((M s)⁻¹ * D s).trace.re / 2)
      (((M t)⁻¹ * E).trace.re / 2 -
        ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2) t := by
  have hd := (hasDerivAt_complexMatrix_inverse M N t hdet hM).mul hD
  have ht := (complexMatrixTraceRealCLM I).hasFDerivAt.comp_hasDerivAt t hd
  have hh := ht.div_const 2
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  change ((M t)⁻¹ * E).trace.re / 2 -
    ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2 =
    (-((M t)⁻¹ * N * (M t)⁻¹) * D t + (M t)⁻¹ * E).trace.re / 2
  simp only [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  ring

theorem complex_inverse_trace_square_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A D : Matrix I I ℂ) (hA : A.PosDef) (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * D * A⁻¹ * D).trace.re := by
  have hp : (D * A⁻¹ * D).PosSemidef := by
    have hDe : Dᴴ = D := hD
    simpa only [hDe] using hA.inv.posSemidef.mul_mul_conjTranspose_same D
  simpa only [Matrix.mul_assoc] using complex_trace_mul_nonneg hA.inv.posSemidef hp

theorem hasDerivAt_complexify_of_entries {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ complexify (A s)) (complexify D) t := by
  apply hasDerivAt_complexMatrix_of_entries
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact (quaternionMatrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)

theorem hasDerivAt_log_mooreDet_complexTrace {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hA : (complexify (A t)).PosDef) (hD : D.IsHermitian)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ Real.log (mooreDet n (A s)))
      (((complexify (A t))⁻¹ * complexify D).trace.re / 2) t := by
  have hm := mooreDet_pos_of_complexify_posDef (A t) hA
  convert! (hasDerivAt_mooreDet_path n A D t h).log hm.ne' using 1
  all_goals try with_reducible_and_instances rfl
  rw [mooreDifferential_eq_complex_inverse (A t) D hA hD]
  field_simp

theorem hasDerivAt_mooreLogSlope {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t) :
    HasDerivAt (fun s ↦ ((complexify (A s))⁻¹ * complexify (D s)).trace.re / 2)
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  exact hasDerivAt_complexInverseTrace (fun s ↦ complexify (A s))
    (fun s ↦ complexify (D s)) (complexify (D t)) (complexify E) t hpos.det_pos.ne'
    (hasDerivAt_complexify_of_entries A (D t) t hA)
    (hasDerivAt_complexify_of_entries D E t hD)

/-- The genuine second derivative along a smooth positive Hermitian path.
The last term is the nonnegative quadratic correction responsible for concavity. -/
theorem hasDerivAt_deriv_log_mooreDet_path {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A s))))
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  apply (hasDerivAt_mooreLogSlope A D E t hpos hA hD).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  exact (hasDerivAt_log_mooreDet_complexTrace A (D s) s hs.1 hs.2.1 hs.2.2).deriv

theorem deriv_deriv_log_mooreDet_le {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      ((complexify (A t))⁻¹ * complexify E).trace.re / 2 := by
  rw [(hasDerivAt_deriv_log_mooreDet_path A D E t hpos hA hD hlocal).deriv]
  exact sub_le_self _ (div_nonneg
    (complex_inverse_trace_square_nonneg _ _ hpos (complexify_isHermitian hHerm))
    (by norm_num))

/-- The unnormalized form used when differentiating the nonlinear equation. -/
theorem mooreDifferential_second_derivative_bound {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian) (hE : E.IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    mooreDet n (A t) * deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      mooreDifferential n (A t) E := by
  rw [mooreDifferential_eq_complex_inverse (A t) E hpos hE]
  exact mul_le_mul_of_nonneg_left
    (deriv_deriv_log_mooreDet_le A D E t hpos hHerm hA hD hlocal)
    (mooreDet_pos_of_complexify_posDef (A t) hpos).le

theorem hasDerivAt_deriv_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) (hD : D.IsHermitian)
    (hpos : (complexify (A + t • D)).PosDef)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
      (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
  have hentry (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    convert! (hasDerivAt_const s (A i j)).add ((hasDerivAt_id s).smul_const (D i j)) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hevent : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef ∧ D.IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    filter_upwards [hlocal] with s hs
    exact ⟨hs, hD, hentry s⟩
  simpa only [complexify_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_div, zero_sub, neg_div] using
    hasDerivAt_deriv_log_mooreDet_path (fun s ↦ A + s • D) (fun _ ↦ D) 0 t
      hpos (hentry t) (fun i j ↦ hasDerivAt_const t (D i j)) hevent

/-- Concavity on every scalar interval contained in the positive cone. -/
theorem concaveOn_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ)
    (hD : D.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc a b, (complexify (A + t • D)).PosDef) :
    ConcaveOn ℝ (Set.Icc a b) (fun t ↦ Real.log (mooreDet n (A + t • D))) := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s ↦ Real.log (mooreDet n (A + s • D)))
        (((complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_log_mooreDet_complexTrace (fun s ↦ A + s • D) D t (hpos t ht) hD
    intro i j
    convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hsecond (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
        (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_deriv_log_mooreDet_affine A D t hD (hpos t (interior_subset ht))
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hpos s (interior_subset hs)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun t ht ↦ (hfirst t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfirst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hsecond t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (fun s ↦ Real.log (mooreDet n (A + s • D)))) t ≤ 0
  rw [(hsecond t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (complex_inverse_trace_square_nonneg _ _
      (hpos t (interior_subset ht)) (complexify_isHermitian hD))) (by norm_num)

theorem convex_complexify_posDef (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef} := by
  intro A hA B hB a b ha hb hab
  change (complexify A).PosDef at hA
  change (complexify B).PosDef at hB
  change (complexify (a • A + b • B)).PosDef
  rw [complexify_add, complexify_real_smul, complexify_real_smul]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Continuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const

theorem continuous_mooreHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian e f x)) :=
  (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian e hf)

end OAI.Analysis.PDE.Dirichlet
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

theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl

end Directional

theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm

theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath

theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  convert HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  simp only [Finset.sum_apply]

theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hf x v t)

/-- Differentiating an actual local Monge–Ampère equation gives its actual
linearized equation, including commutation of the third derivatives. -/
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AffineField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)

theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- The exact second-derivative commutator for a local affine vector field.
This is the calculus input to the rigid-motion mixed boundary estimate. -/
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]

/-- Constant-direction differentiation is the zero-linear-part case. -/
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h

end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LogSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- The supporting-hyperplane inequality for the actual Moore log determinant.
Both matrices belong to the genuine positive cone; no global extension of the
nonlinear operator is assumed. -/
theorem log_mooreDet_support {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hB : (OAI.LinearAlgebra.Moore.complexify B).PosDef) :
    Real.log (OAI.LinearAlgebra.Moore.mooreDet n B) - Real.log (OAI.LinearAlgebra.Moore.mooreDet n A) ≤
      OAI.LinearAlgebra.Moore.mooreDifferential n A (B - A) / OAI.LinearAlgebra.Moore.mooreDet n A := by
  have hD : (B - A).IsHermitian :=
    (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hB.isHermitian).sub
      (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (OAI.LinearAlgebra.Moore.complexify (A + t • (B - A))).PosDef := by
    have hh := OAI.LinearAlgebra.Moore.convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := OAI.LinearAlgebra.Moore.concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (A + t • (B - A)) i j) ((B - A) i j) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (A i j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ((B - A) i j)) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hder : HasDerivAt (fun t : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (A + t • (B - A)))
      (OAI.LinearAlgebra.Moore.mooreDifferential n A (B - A)) 0 := by
    simpa only [zero_smul, add_zero] using
      OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • (B - A)) (B - A) 0 hentry
  have hlog := hder.log (by
    simpa only [zero_smul, add_zero] using (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne')
  have hs := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hlog
  have hab : A + (B - A) = B := by abel
  simpa [slope, hab] using hs

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SecondDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- Twice differentiating the actual quaternionic Monge–Ampère equation.
The right-hand side is the actual linearization, not an assumed elliptic
operator. Concavity supplies the sign of the quadratic first-variation term. -/
theorem mooreLinearization_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hv2 : ContDiff ℝ 2 (directionalDerivative ψ v) := hv3.of_le (by norm_num)
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := ht.eventually (hΩ.mem_nhds hx)
  have hpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + (0 : ℝ) • v))).PosDef := by
    simpa only [zero_smul, add_zero] using hA x hx
  have hD (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v)
        (x + t • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x i j) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hv3 x v 0 i j
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))).PosDef ∧
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v)).IsHermitian ∧
      ∀ i j, HasDerivAt (fun s : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + s • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v) i j) t := by
    filter_upwards [hnear] with t ht
    exact ⟨hA _ ht, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt,
      hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v t⟩
  have hb := OAI.LinearAlgebra.Moore.mooreDifferential_second_derivative_bound
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x) 0
    hpos (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt)
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hvv2.contDiffAt)
    (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v 0) hD hlocal
  have hlog : (fun t : ℝ ↦ Real.log (OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (F (x + t • v))) := by
    filter_upwards [hnear] with t ht
    rw [heq _ ht]
  rw [hlog.deriv.deriv_eq] at hb
  simpa only [zero_smul, add_zero, heq x hx, mooreLinearization] using hb

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NormalRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem realTangentProjection_tangent {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ⟪ν, realTangentProjection ν v⟫_ℝ = 0 := by
  simp [realTangentProjection, inner_sub_right, real_inner_smul_right,
    hν]

theorem realTangentProjection_norm {ν v : E} (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖realTangentProjection ν v‖ ≤ 2 := by
  have hi : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  calc
    _ ≤ ‖v‖ + ‖⟪ν, v⟫_ℝ • ν‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪ν, v⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ ≤ 2 := by linarith

/-- Once tangential and mixed entries are controlled, subtracting the
single unknown normal-normal entry leaves a bounded bilinear form. -/
theorem normal_remainder_abs_bound (H : E →L[ℝ] E →L[ℝ] ℝ) {ν v w : E}
    (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hH : ∀ x y, H x y = H y x) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ x y, ⟪ν, x⟫_ℝ = 0 → ⟪ν, y⟫_ℝ = 0 → |H x y| ≤ T * ‖x‖ * ‖y‖)
    (hm : ∀ x, ⟪ν, x⟫_ℝ = 0 → |H ν x| ≤ M * ‖x‖) :
    |H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ| ≤ 4 * T + 4 * M := by
  let x := realTangentProjection ν v
  let y := realTangentProjection ν w
  have hx : ‖x‖ ≤ 2 := realTangentProjection_norm hν hv
  have hy : ‖y‖ ≤ 2 := realTangentProjection_norm hν hw
  have hx0 : ⟪ν, x⟫_ℝ = 0 := realTangentProjection_tangent hν v
  have hy0 : ⟪ν, y⟫_ℝ = 0 := realTangentProjection_tangent hν w
  have hav : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  have haw : |⟪ν, w⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν w).trans (by simpa [hν] using hw)
  have hxy : |H x y| ≤ 4 * T := by
    have hprod : ‖x‖ * ‖y‖ ≤ 4 := by
      calc
        _ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc
      _ ≤ T * ‖x‖ * ‖y‖ := ht x y hx0 hy0
      _ = T * (‖x‖ * ‖y‖) := mul_assoc _ _ _
      _ ≤ T * 4 := mul_le_mul_of_nonneg_left hprod hT
      _ = 4 * T := mul_comm _ _
  have hmx : |H ν x| ≤ 2 * M := (hm x hx0).trans (by nlinarith)
  have hmy : |H ν y| ≤ 2 * M := (hm y hy0).trans (by nlinarith)
  have hxterm : |⟪ν, w⟫_ℝ * H ν x| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right haw (abs_nonneg _)).trans (by simpa using hmx)
  have hyterm : |⟪ν, v⟫_ℝ * H ν y| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hav (abs_nonneg _)).trans (by simpa using hmy)
  have heq : H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ =
      H x y + ⟪ν, v⟫_ℝ * H ν y + ⟪ν, w⟫_ℝ * H ν x := by
    simp only [x, y, realTangentProjection, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hH v ν]
    ring
  rw [heq]
  calc
    _ ≤ |H x y + ⟪ν, v⟫_ℝ * H ν y| + |⟪ν, w⟫_ℝ * H ν x| := abs_add_le _ _
    _ ≤ (|H x y| + |⟪ν, v⟫_ℝ * H ν y|) + |⟪ν, w⟫_ℝ * H ν x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * T + 4 * M := by linarith

end Inner
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Contact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small linear tilts of a negative interior well touch the graph from
below at an interior point. This is the geometric step in the ABP estimate. -/
theorem exists_support_point_of_small_tilt {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (_hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (_hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ * R < -f x₀) :
    ∃ y ∈ interior K, ∀ z ∈ K, f y + l (z - y) ≤ f z := by
  let g : E → ℝ := fun x ↦ f x - l (x - x₀)
  have hg : ContinuousOn g K := hf.sub (l.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hg
  have hyi : y ∈ interior K := by
    by_contra hyn
    have hb := hboundary y hy hyn
    have hmy : f y - l (y - x₀) ≤ f x₀ := by
      have h : g y ≤ g x₀ := hmin hx₀
      simpa only [g, sub_self, map_zero, sub_zero] using h
    have hly : l (y - x₀) ≤ ‖l‖ * R :=
      (le_abs_self _).trans ((l.le_opNorm (y - x₀)).trans
        (mul_le_mul_of_nonneg_left (hradius y hy) (norm_nonneg l)))
    linarith
  refine ⟨y, hyi, ?_⟩
  intro z hz
  have h : f y - l (y - x₀) ≤ f z - l (z - x₀) := hmin hz
  simp only [map_sub] at h ⊢
  linarith

/-- At a differentiable supporting point, the supporting slope is the
actual Fréchet derivative. -/
theorem fderiv_eq_of_support {K : Set E} {f : E → ℝ} {y : E}
    (hy : y ∈ interior K) (hf : DifferentiableAt ℝ f y) (l : E →L[ℝ] ℝ)
    (hsupport : ∀ z ∈ K, f y + l (z - y) ≤ f z) : fderiv ℝ f y = l := by
  have hmin : IsLocalMin (fun z ↦ f z - l z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    have h := hsupport z hz
    rw [map_sub] at h
    linarith
  have hd := hf.hasFDerivAt.sub l.hasFDerivAt
  have hz : fderiv ℝ f y - l = 0 := hd.fderiv.symm.trans hmin.fderiv_eq_zero
  exact sub_eq_zero.mp hz

/-- A lower supporting plane forces positivity of the actual Hessian. -/
theorem hessian_nonneg_of_mem_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {y : E} (hy : y ∈ lowerContactSet K f) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  let l := fderiv ℝ f y
  have hmax : IsLocalMax (fun z ↦ l z - f z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with z hz
    have h := hy.2 z hz
    change f y + l (z - y) ≤ f z at h
    rw [map_sub] at h
    linarith
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z ↦ l z - f z) = fun z ↦ l - fderiv ℝ f z := by
    funext z
    exact (l.hasFDerivAt.sub (hf₁ z).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fun z ↦ l - fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := by
    have hd : HasFDerivAt (fun z ↦ l - fderiv ℝ f z)
        (0 - fderiv ℝ (fderiv ℝ f) y) y :=
      (hasFDerivAt_const l y).sub (hf₂ y).hasFDerivAt
    simpa only [zero_sub] using hd.fderiv
  have h := OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax (l.contDiff.sub hf) hmax v
  rw [hD, hD₂] at h
  simpa using h

/-- The global lower supporting-plane condition is closed. -/
theorem isClosed_supporting_tangent_set {K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hDf : Continuous (fderiv ℝ f)) :
    IsClosed {y | ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (hf.add (hDf.clm_apply (continuous_const.sub continuous_id))) continuous_const

/-- The derivative image of the lower contact set covers a whole dual ball.
This is a genuine measure-ready slope-image inclusion, not an assumed
maximum-principle or regularity estimate. -/
theorem ball_subset_fderiv_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E →L[ℝ] ℝ) (-f x₀ / R) ⊆ fderiv ℝ f '' lowerContactSet K f := by
  intro l hl
  have hl' : ‖l‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hl)
  obtain ⟨y, hy, hsupport⟩ := exists_support_point_of_small_tilt hK hf.continuous.continuousOn
    hx₀ hnegative hboundary hR hradius l hl'
  have heq := fderiv_eq_of_support hy (hf y) l hsupport
  exact ⟨y, ⟨hy, by simpa only [heq] using hsupport⟩, heq⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_ContactMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (lowerContactSet K f) := by
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  exact isOpen_interior.measurableSet.inter
    (isClosed_supporting_tangent_set hf.continuous hDf).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
/-- Riesz identification turns the slope coverage into coverage by the
actual gradient in the original Euclidean space. -/
theorem ball_subset_gradient_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' lowerContactSet K f := by
  intro v hv
  have hl : InnerProductSpace.toDual ℝ E v ∈ Metric.ball 0 (-f x₀ / R) := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  obtain ⟨y, hy, heq⟩ := ball_subset_fderiv_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hl
  refine ⟨y, hy, ?_⟩
  simp only [gradient, heq, LinearIsometryEquiv.symm_apply_apply]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Matrix
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- The dimension-dependent version of the determinant/trace inequality
suffices for the ABP estimate. No strict positivity is needed. -/
theorem abs_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    |A.det| ≤ A.trace ^ Fintype.card ι := by
  rw [abs_of_nonneg hA.det_nonneg, hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤
        ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j := by
      apply Finset.prod_le_prod
      · intro i _
        exact hA.eigenvalues_nonneg i
      · intro i _
        exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The same determinant/trace bound, invariantly for positive operators. -/
theorem abs_det_le_trace_pow_operator (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsPositive) :
    |A.det| ≤ (LinearMap.trace ℝ E A.toLinearMap) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hM := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have h := abs_det_le_trace_pow hM
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace,
    Fintype.card_fin] using h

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

theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

/-- Hessian positivity at a contact point, in the operator form needed by
the determinant estimate. -/
theorem fderiv_gradient_isPositive_of_contact {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
  refine ⟨fderiv_gradient_isSymmetric hf x, ?_⟩
  intro v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v
  rw [inner_fderiv_gradient hf]
  exact hessian_nonneg_of_mem_lowerContactSet hf hx v

theorem trace_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x).toLinearMap = Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) = _
  rw [inner_fderiv_gradient hf]
  simp [iteratedFDeriv_two_apply]

/-- The actual Hessian Jacobian on the contact set is controlled by the
positive Laplacian to the ambient dimension. -/
theorem abs_det_fderiv_gradient_le_laplacian_pow {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    |(fderiv ℝ (gradient f) x).det| ≤ Laplacian.laplacian f x ^ Module.finrank ℝ E := by
  have h := abs_det_le_trace_pow_operator _ (fderiv_gradient_isPositive_of_contact hf hx)
  rwa [trace_fderiv_gradient hf] at h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceCoercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Uniform ellipticity tested on vectors controls the trace pairing with
every positive semidefinite Hessian. No regularity of the coefficients is
required for this algebraic step. -/
theorem trace_comp_lower_of_positive (A H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * LinearMap.trace ℝ E H.toLinearMap ≤
      LinearMap.trace ℝ E (A.comp H).toLinearMap := by
  let b := hH.isSymmetric.eigenvectorBasis rfl
  let e := hH.isSymmetric.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : 0 ≤ e i := by
    exact eigenvalue_nonneg_of_nonneg (hH.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      hH.re_inner_nonneg_right
  have hHb (i : Fin (Module.finrank ℝ E)) : H (b i) = e i • b i :=
    hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hH.isSymmetric.trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b]
  change lam * (∑ i, e i) ≤ ∑ i, inner ℝ (b i) (A (H (b i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change lam * e i ≤ inner ℝ (b i) (A (H (b i)))
  rw [hHb, map_smul, real_inner_smul_right]
  have ha : lam ≤ inner ℝ (b i) (A (b i)) := by
    simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha (he i)

theorem laplacian_le_ellipticTrace_div_of_contact {K : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (A : E → E →L[ℝ] E)
    {x : E} (hx : x ∈ lowerContactSet K f) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    Laplacian.laplacian f x ≤ ellipticTrace A f x / lam := by
  have h := trace_comp_lower_of_positive (A x) (fderiv ℝ (gradient f) x)
    (fderiv_gradient_isPositive_of_contact hf hx) hA
  rw [trace_fderiv_gradient hf] at h
  exact (le_div_iff₀ hlam).mpr (by simpa only [ellipticTrace, mul_comm] using h)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_RankOneFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rankOne_signed_pair (u v : E) (a b : ℝ) :
    ((a + b) / 2) • rankOne ℝ (u + v) (u + v) +
      ((a - b) / 2) • rankOne ℝ (u - v) (u - v) =
    a • rankOne ℝ u u + a • rankOne ℝ v v +
      b • rankOne ℝ u v + b • rankOne ℝ v u := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module

omit [FiniteDimensional ℝ E] in
theorem rankOne_signed_pair_sum (u v : E) :
    rankOne ℝ (u + v) (u + v) + rankOne ℝ (u - v) (u - v) =
      (2 : ℝ) • rankOne ℝ u u + (2 : ℝ) • rankOne ℝ v v := by
  simpa only [add_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, zero_smul, add_zero] using rankOne_signed_pair u v 2 0

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The sum of the rank-one operators in a full signed basis frame is
a scalar identity, independent of the chosen orthonormal basis. -/
theorem signed_basis_frame_sum {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    (∑ i, rankOne ℝ (b i) (b i)) +
      ∑ i, ∑ j, (rankOne ℝ (b i + b j) (b i + b j) +
        rankOne ℝ (b i - b j) (b i - b j)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp_rw [rankOne_signed_pair_sum, Finset.sum_add_distrib]
  have hleft : (∑ i : I, ∑ _j : I, (2 : ℝ) • rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ i, rankOne ℝ (b i) (b i)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  have hright : (∑ _i : I, ∑ j : I, (2 : ℝ) • rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ j, rankOne ℝ (b j) (b j)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hleft, hright, b.sum_rankOne_eq_id]
  module

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceDual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]

omit [FiniteDimensional ℝ E] in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring

theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring

/-- In particular the representative has exactly the given rank-one symbol. -/
theorem symmetricTraceDual_symbol {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (symmetricTraceDual b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := symmetricTraceDual_represents b L (rankOne ℝ v v) hr
  have hc : traceRight (rankOne ℝ v v) (symmetricTraceDual b L) =
      traceRight (symmetricTraceDual b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((symmetricTraceDual b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (symmetricTraceDual b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, traceRight_rankOne] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)

theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]

theorem logOperatorFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) :
    logOperatorFunctional A H =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) /
        OAI.LinearAlgebra.Moore.mooreDet n A := by
  change (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ *
    OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) = _
  ring

theorem logRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (logRealOperator A).toLinearMap.IsSymmetric :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

theorem logRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (logRealOperator A v) = logPrincipalSymbol A v := by
  rw [logRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol, logOperatorFunctional_apply,
    operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
  rfl

theorem logRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (A y)) f x =
      mooreLinearization A f x / OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (logOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x),
    logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hf]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FrameSums
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rankOne_quarter_pair (u v : E) (eps a : ℝ) :
    ((eps + a) / 4) • rankOne ℝ (u + v) (u + v) +
      ((eps - a) / 4) • rankOne ℝ (u - v) (u - v) =
    (eps / 2) • rankOne ℝ u u + (eps / 2) • rankOne ℝ v v +
      (1 / 2 : ℝ) • (a • rankOne ℝ u v) + (1 / 2 : ℝ) • (a • rankOne ℝ v u) := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module

omit [FiniteDimensional ℝ E] in
theorem symmetric_rankOne_sum_transpose {I : Type*} [Fintype I]
    (b : I → E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) :
    (∑ j, ∑ i, a i j • rankOne ℝ (b j) (b i)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ha j i]

omit [FiniteDimensional ℝ E] in
/-- The signed-pair decomposition of a symmetric array differs from
its rank-one expansion by an explicit scalar identity. -/
theorem signed_pair_sum_eq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i)
    (eps : ℝ) :
    (∑ j, ∑ i, (((eps + a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
      ((eps - a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      (eps * Fintype.card I) • ContinuousLinearMap.id ℝ E +
        ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hdiag1 : (∑ _j : I, ∑ i : I, rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      b.sum_rankOne_eq_id]
  have hdiag2 : (∑ j : I, ∑ _i : I, rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, b.sum_rankOne_eq_id]
  simp_rw [rankOne_quarter_pair, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hdiag1, hdiag2, symmetric_rankOne_sum_transpose b a ha]
  module

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FrameDecomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem offDiagonal_symmetric {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) :
    ∀ i j, offDiagonal a i j = offDiagonal a j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [offDiagonal, h, Ne.symm h, ite_false, if_false, ha i j]

omit [FiniteDimensional ℝ E] in
theorem diagonal_offDiagonal_sum (b : I → E) (a : I → I → ℝ) :
    (∑ j, a j j • rankOne ℝ (b j) (b j)) +
      ∑ j, ∑ i, offDiagonal a i j • rankOne ℝ (b i) (b j) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hsplit (i j : I) : a i j • rankOne ℝ (b i) (b j) =
      (if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
        offDiagonal a i j • rankOne ℝ (b i) (b j) := by
    by_cases h : i = j
    · subst j; simp [offDiagonal]
    · simp [offDiagonal, h]
  symm
  calc
    (∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j)) =
        ∑ j, ∑ i, ((if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
          offDiagonal a i j • rankOne ℝ (b i) (b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
/-- Exact decomposition into basis directions and signed basis pairs.
The coefficients are positive whenever the diagonal is bounded below
and the off-diagonal entries are small enough. -/
theorem signed_frame_decomposition (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ j, (a j j - eps * Fintype.card I) • rankOne ℝ (b j) (b j)) +
      (∑ j, ∑ i,
        (((eps + offDiagonal a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
        ((eps - offDiagonal a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [signed_pair_sum_eq b (offDiagonal a) (offDiagonal_symmetric ha) eps]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_rankOne_eq_id,
    ← diagonal_offDiagonal_sum b a]
  module

theorem frame_coefficients_lower {a : I → I → ℝ} {lam eps : ℝ}
    (hdiag : ∀ i, lam ≤ a i i) (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    (∀ i, lam / 2 ≤ a i i - eps * Fintype.card I) ∧
      (∀ i j, eps / 8 ≤ (eps + offDiagonal a i j) / 4 ∧
        eps / 8 ≤ (eps - offDiagonal a i j) / 4) := by
  constructor
  · intro i; linarith [hdiag i]
  · intro i j
    have h := abs_le.mp (hsmall i j)
    constructor <;> linarith [h.1, h.2]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FiniteBasisCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem isOpen_frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : IsOpen (frameNeighborhood b eps) := by
  have heq : frameNeighborhood b eps =
      ⋂ i, ⋂ j, {A : E →L[ℝ] E | i ≠ j → |inner ℝ (b i) (A (b j))| < eps} := by
    ext A
    simp [frameNeighborhood]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous (fun A : E →L[ℝ] E ↦ inner ℝ (b i) (A (b j))) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simpa only [ne_eq, hij, not_false_eq_true, true_implies] using
      isOpen_lt hc.abs (continuous_const : Continuous (fun _ : E →L[ℝ] E ↦ eps))

theorem exists_frameNeighborhood (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, A ∈ frameNeighborhood b eps := by
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  intro i j hij
  change |inner ℝ (b i) (A.toLinearMap (b j))| < eps
  have he : A.toLinearMap (b j) = (hA.eigenvalues rfl j : ℝ) • b j :=
    hA.apply_eigenvectorBasis rfl j
  rw [he, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, abs_zero]
  exact heps

/-- Compact families of symmetric operators admit finitely many fixed
orthonormal bases in which all off-diagonal entries are uniformly small. -/
theorem finite_basis_cover {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hself : ∀ A ∈ K, A.toLinearMap.IsSymmetric) {eps : ℝ} (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A ∈ K, ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  classical
  obtain ⟨bs, hbs⟩ := hK.elim_finite_subcover (fun b ↦ frameNeighborhood b eps)
    (fun b ↦ isOpen_frameNeighborhood b eps) (by
      intro A hAK
      obtain ⟨b, hb⟩ := exists_frameNeighborhood A (hself A hAK) heps
      exact mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨bs, ?_⟩
  intro A hAK
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hbs hAK)
  obtain ⟨hb, hAb⟩ := mem_iUnion.mp hb
  exact ⟨b, hb, hAb⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CompactOperators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem norm_le_of_nonneg_quadratic (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ x, 0 ≤ inner ℝ x (A x))
    (hhi : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) : ‖A‖ ≤ L := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hL
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change |inner ℝ (A x) x / ‖x‖ ^ 2| ≤ L
  rw [← real_inner_comm (A x) x, abs_of_nonneg (div_nonneg (hlo x) (sq_nonneg _))]
  exact (div_le_iff₀ hx0).mpr (hhi x)

omit [FiniteDimensional ℝ E] in
theorem isClosed_symmetric_operators :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  change IsClosed {A : E →L[ℝ] E | ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner continuous_const)
    (continuous_const.inner (continuous_id.clm_apply continuous_const))

theorem isCompact_symmetric_norm_ball (L : ℝ) :
    IsCompact (closedBall (0 : E →L[ℝ] E) L ∩
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric}) :=
  (isCompact_closedBall _ _).inter_right isClosed_symmetric_operators

/-- A bounded positive symmetric family has a finite collection of fixed
almost-diagonalizing bases. The bases depend only on the bound and tolerance. -/
theorem finite_basis_uniform_quadratic {L eps : ℝ} (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, 0 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  obtain ⟨bs, hbs⟩ := finite_basis_cover (isCompact_symmetric_norm_ball (E := E) L)
    (fun _ h ↦ h.2) heps
  refine ⟨bs, ?_⟩
  intro A hA hlo hhi
  apply hbs A
  exact ⟨by simpa using norm_le_of_nonneg_quadratic A hA hL hlo hhi, hA⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FrameCompletion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- If each frame has the same sum, a uniformly positive representation in
one frame extends to a uniformly positive representation in all frames.
The new lower bound is chosen before the active frame and its coefficients. -/
theorem finite_frame_positive_completion
    {B J V : Type*} [Fintype B] [Nonempty B] [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (v : B → J → V) (P : V) (hframe : ∀ b, ∑ j, v b j = P)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ > 0, ∀ b₀ : B, ∀ a : J → ℝ,
      (∀ j, m ≤ a j ∧ a j ≤ M) →
      ∃ c : B → J → ℝ,
        (∀ b j, δ ≤ c b j ∧ c b j ≤ M) ∧
        (∑ b, ∑ j, c b j • v b j) = ∑ j, a j • v b₀ j := by
  classical
  let N : ℝ := Fintype.card B
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card B := Fintype.card_pos
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let δ := m / (2 * N)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hδeq : δ * (2 * N) = m := div_mul_cancel₀ _ (by positivity)
  have hδN : δ ≤ δ * N := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro b₀ a ha
  let c : B → J → ℝ := fun b j ↦ δ + if b = b₀ then a j - δ * N else 0
  refine ⟨c, ?_, ?_⟩
  · intro b j
    by_cases hb : b = b₀
    · simp only [c, hb, ite_true, if_true]
      constructor <;> nlinarith [(ha j).1, (ha j).2]
    · simp only [c, hb, ite_false, if_false, add_zero]
      exact ⟨le_rfl, by nlinarith⟩
  · have hs (b : B) : (∑ j, c b j • v b j) =
        δ • P + if b = b₀ then (∑ j, a j • v b₀ j) - (δ * N) • P else 0 := by
      by_cases hb : b = b₀
      · subst b
        simp only [c, ite_true, if_true, add_smul, sub_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]
      · simp only [c, hb, ite_false, if_false, add_zero, ← Finset.smul_sum, hframe]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, ← Nat.cast_smul_eq_nsmul ℝ]
    change N • (δ • P) + ((∑ j, a j • v b₀ j) - (δ * N) • P) = _
    module

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_SignedFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]

omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem signedFrame_sum (b : OrthonormalBasis I ℝ E) :
    (∑ q, rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  rw [← signed_basis_frame_sum b]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_comm

omit [FiniteDimensional ℝ E] in
theorem signedFrame_representation (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ q, signedCoefficient a eps q • rankOne ℝ (signedFrame b q) (signedFrame b q)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame,
    signedCoefficient, Finset.sum_add_distrib] using signed_frame_decomposition b a ha eps

theorem signedCoefficient_bounds {a : I → I → ℝ} {lam L eps : ℝ}
    (hL : 0 ≤ L) (heps : 0 ≤ eps)
    (hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L)
    (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    ∀ q, min (lam / 2) (eps / 8) ≤ signedCoefficient a eps q ∧
      signedCoefficient a eps q ≤ L + eps := by
  obtain ⟨hbase, hpair⟩ := frame_coefficients_lower (fun i ↦ (hdiag i).1) hsmall hsize
  rintro (i | (⟨j, i⟩ | ⟨j, i⟩))
  · change min (lam / 2) (eps / 8) ≤ a i i - eps * Fintype.card I ∧ _
    exact ⟨(min_le_left _ _).trans (hbase i), by
      dsimp only [signedCoefficient]
      have hcard : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
      nlinarith [(hdiag i).2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps + offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).1, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.2]⟩
  · change min (lam / 2) (eps / 8) ≤ (eps - offDiagonal a i j) / 4 ∧ _
    exact ⟨(min_le_right _ _).trans (hpair i j).2, by
      dsimp only [signedCoefficient]
      have hab := abs_le.mp (hsmall i j)
      linarith [hab.1]⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_UniformFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- Every operator with the prescribed ellipticity bounds has a decomposition
in a single finite collection of fixed directions. All coefficients have
uniform positive lower and upper bounds, chosen before the operator. -/
theorem uniform_signed_frame_decomposition {lam L : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      bs.Nonempty ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ c : {b // b ∈ bs} → SignedFrameIndex (Fin (Module.finrank ℝ E)) → ℝ,
          (∀ b q, δ ≤ c b q ∧ c b q ≤ C) ∧
          A = ∑ b, ∑ q, c b q •
            rankOne ℝ (signedFrame b.val q) (signedFrame b.val q) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    simp only [n, I, Fintype.card_fin]
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  let eps := lam / (2 * n)
  have heps : 0 < eps := div_pos hlam (by positivity)
  have hsize : eps * Fintype.card I = lam / 2 := by
    change (lam / (2 * n)) * n = lam / 2
    field_simp [ne_of_gt hn]
  have hL0 : 0 ≤ L := le_trans hlam.le hL
  obtain ⟨bs, hbs⟩ := finite_basis_uniform_quadratic (E := E) hL0 (half_pos heps)
  obtain ⟨bzero, hbzero, _⟩ := hbs 0 (by intro x y; simp)
    (by intro x; simp) (by intro x; simpa using mul_nonneg hL0 (sq_nonneg ‖x‖))
  let B := {b // b ∈ bs}
  let : Nonempty B := ⟨⟨bzero, hbzero⟩⟩
  let v : B → SignedFrameIndex I → (E →L[ℝ] E) :=
    fun b q ↦ rankOne ℝ (signedFrame b.val q) (signedFrame b.val q)
  let P := (1 + 4 * n) • ContinuousLinearMap.id ℝ E
  have hframe : ∀ b, ∑ q, v b q = P := fun b ↦ signedFrame_sum b.val
  let m := min (lam / 2) (eps / 8)
  have hm : 0 < m := lt_min (half_pos hlam) (by positivity)
  have hcap : m ≤ L + eps := by
    have h := min_le_right (lam / 2) (eps / 8)
    dsimp [m]
    linarith
  obtain ⟨δ, hδ, hcomplete⟩ := finite_frame_positive_completion v P hframe hm hcap
  refine ⟨bs, ⟨bzero, hbzero⟩, δ, L + eps, hδ, by positivity, ?_⟩
  intro A hA hlo hhi
  obtain ⟨b, hb, hnear⟩ := hbs A hA
    (fun x ↦ le_trans (mul_nonneg hlam.le (sq_nonneg _)) (hlo x)) hhi
  let a : I → I → ℝ := fun i j ↦ inner ℝ (b i) (A (b j))
  have ha : ∀ i j, a i j = a j i := by
    intro i j
    dsimp [a]
    calc
      _ = inner ℝ (A (b i)) (b j) := (hA (b i) (b j)).symm
      _ = _ := real_inner_comm _ _
  have hdiag : ∀ i, lam ≤ a i i ∧ a i i ≤ L := by
    intro i
    constructor
    · simpa [a, b.norm_eq_one] using hlo (b i)
    · simpa [a, b.norm_eq_one] using hhi (b i)
  have hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2 := by
    intro i j
    by_cases hij : i = j
    · simpa [offDiagonal, hij] using (half_pos heps).le
    · simpa [offDiagonal, hij, a] using (hnear i j hij).le
  have hcoeff := signedCoefficient_bounds hL0 heps.le hdiag hsmall hsize.le
  obtain ⟨c, hc, hsum⟩ := hcomplete ⟨b, hb⟩ (signedCoefficient a eps) hcoeff
  refine ⟨c, hc, ?_⟩
  have hrep : (∑ q, signedCoefficient a eps q • rankOne ℝ
      (signedFrame b q) (signedFrame b q)) = A :=
    (signedFrame_representation b a ha eps).trans (operator_rankOne_double_basis b A).symm
  exact (hsum.trans hrep).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_EllipticEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

theorem traceRight_directional_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Fintype J]
    (v : J → E) (a : J → ℝ) (T : E →L[ℝ] E)
    (hT : T = ∑ j, a j • rankOne ℝ (v j) (v j))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x) T =
      ∑ j, a j * directionalDerivative (directionalDerivative f (v j)) (v j) x := by
  rw [hT, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, OAI.Analysis.PDE.Elliptic.traceRight_rankOne, smul_eq_mul, directionalDerivative_twice hf]
  congr 1
  calc
    inner ℝ (v j) (fderiv ℝ (gradient f) x (v j)) =
        inner ℝ (fderiv ℝ (gradient f) x (v j)) (v j) := real_inner_comm _ _
    _ = _ := OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (v j) (v j)

/-- Concavity couples the actual second directional derivatives using the
coefficients of the real linearized operator at the second point. -/
theorem log_equation_weighted_difference {n : ℕ} {J : Type*} [Fintype J]
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : CoordinateSpace n 4)
    (hx : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hy : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)).PosDef)
    (heqx : OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (heqy : OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) = F y)
    (v : J → CoordinateSpace n 4) (a : J → ℝ)
    (hrep : logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
      ∑ j, a j • rankOne ℝ (v j) (v j)) :
    Real.log (F x) - Real.log (F y) ≤
      ∑ j, a j *
        (directionalDerivative (directionalDerivative ψ (v j)) (v j) x -
         directionalDerivative (directionalDerivative ψ (v j)) (v j) y) := by
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y
  let B := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x
  have hs := log_mooreDet_support A B hy hx
  have hsub : OAI.LinearAlgebra.Moore.mooreDifferential n A (B - A) =
      OAI.LinearAlgebra.Moore.mooreDifferential n A B - OAI.LinearAlgebra.Moore.mooreDifferential n A A :=
    (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).map_sub B A
  have hval (z : CoordinateSpace n 4) :
      OAI.LinearAlgebra.Moore.mooreDifferential n A (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z) / OAI.LinearAlgebra.Moore.mooreDet n A =
        ∑ j, a j * directionalDerivative (directionalDerivative ψ (v j)) (v j) z := by
    calc
      _ = logOperatorFunctional A (fderiv ℝ (gradient ψ) z) := by
        rw [logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hψ]
        rfl
      _ = OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient ψ) z) (logRealOperator A) :=
        (OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ z)).symm
      _ = _ := traceRight_directional_sum v a (logRealOperator A) hrep hψ z
  rw [hsub, sub_div] at hs
  change Real.log (OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) -
    Real.log (OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) ≤ _ at hs
  rw [hval x, hval y, heqx, heqy, ← Finset.sum_sub_distrib] at hs
  simpa only [mul_sub] using hs

/-- Twice differentiating the equation gives a subsolution for the very same
real operator whose positive direction decomposition is used above. -/
theorem log_equation_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hpos : ∀ x ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y))
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvv : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hF : 0 < F x := by
    rw [← heq x hx]
    exact OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx)
  rw [logRealOperator_linearization _ hvv, heq x hx]
  apply (le_div_iff₀ hF).mpr
  have h := mooreLinearization_second_directional_ge hψ hΩ hpos heq v hx
  simpa only [mul_comm] using h

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_DeficitComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- The finite-direction comparison used in the Evans--Krylov argument.
A lower bound on a positive weighted difference controls each deficit at
the first point by the sum of the deficits at the second point. -/
theorem weighted_deficit_comparison {I : Type*} [Fintype I]
    (a M x y : I → ℝ) {δ C e : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, δ ≤ a i ∧ a i ≤ C)
    (hx : ∀ i, x i ≤ M i) (hy : ∀ i, y i ≤ M i)
    (hrel : -e ≤ ∑ i, a i * (x i - y i)) (k : I) :
    δ * (M k - x k) ≤ C * (∑ i, (M i - y i)) + e := by
  classical
  have ha0 (i) : 0 ≤ a i := hδ.trans (ha i).1
  have hfirst : δ * (M k - x k) ≤ ∑ i, a i * (M i - x i) := by
    calc
      _ ≤ a k * (M k - x k) :=
        mul_le_mul_of_nonneg_right (ha k).1 (sub_nonneg.mpr (hx k))
      _ ≤ ∑ i, a i * (M i - x i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha0 i) (sub_nonneg.mpr (hx i)))
          (Finset.mem_univ k)
  have hsecond : (∑ i, a i * (M i - y i)) ≤ C * (∑ i, (M i - y i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr (hy i))
  have hid : (∑ i, a i * (M i - x i)) + (∑ i, a i * (x i - y i)) =
      ∑ i, a i * (M i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Gaussian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radialGaussian_contDiff (a : ℝ) : ContDiff ℝ ⊤ (radialGaussian (E := E) a) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_pos (a : ℝ) (x : E) : 0 < radialGaussian a x := Real.exp_pos _

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_radialGaussian (a : ℝ) (x : E) :
    HasFDerivAt (radialGaussian a) ((-2 * a * radialGaussian a x) • innerSL ℝ x) x := by
  have h : HasFDerivAt (radialGaussian a)
      (radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x))) x :=
    (Real.hasDerivAt_exp (-a * ‖x‖ ^ 2)).comp_hasFDerivAt x
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-a))
  have heq : radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x)) =
      (-2 * a * radialGaussian a x) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    ring
  rwa [heq] at h

theorem gradient_radialGaussian (a : ℝ) (x : E) :
    gradient (radialGaussian a) x = (-2 * a * radialGaussian a x) • x := by
  rw [gradient, (hasFDerivAt_radialGaussian a x).fderiv]
  change (toDual ℝ E).symm ((-2 * a * radialGaussian a x) • (toDual ℝ E) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- The complete Gaussian Hessian as an actual continuous linear operator. -/
theorem fderiv_gradient_radialGaussian (a : ℝ) (x : E) :
    fderiv ℝ (gradient (radialGaussian a)) x =
      (-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        (4 * a ^ 2 * radialGaussian a x) • rankOne ℝ x x := by
  have hgrad : gradient (radialGaussian (E := E) a) =
      fun y ↦ (-2 * a * radialGaussian a y) • y := funext (gradient_radialGaussian a)
  rw [hgrad]
  have h : HasFDerivAt (fun y : E ↦ (-2 * a * radialGaussian a y) • y)
      ((-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        ((-2 * a) • ((-2 * a * radialGaussian a x) • innerSL ℝ x)).smulRight x) x :=
    ((hasFDerivAt_radialGaussian a x).const_mul (-2 * a)).smul (hasFDerivAt_id x)
  rw [h.fderiv]
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, rankOne_apply, smul_smul, smul_eq_mul]
  module

theorem trace_comp_scalar_id_rankOne (A : E →L[ℝ] E) (x : E) (c d : ℝ) :
    LinearMap.trace ℝ E (A.comp
      (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x)).toLinearMap =
      c * LinearMap.trace ℝ E A.toLinearMap + d * inner ℝ x (A x) := by
  have hop : A.comp (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x) =
      c • A + d • rankOne ℝ (A x) x := by
    ext v
    simp [ContinuousLinearMap.comp_apply, rankOne_apply]
  rw [hop]
  change LinearMap.trace ℝ E
    (c • A.toLinearMap + d • (rankOne ℝ (A x) x).toLinearMap) = _
  rw [map_add, map_smul, map_smul, trace_rankOne]
  rfl

theorem ellipticTrace_radialGaussian (A : E → E →L[ℝ] E) (a : ℝ) (x : E) :
    ellipticTrace A (radialGaussian a) x =
      2 * a * radialGaussian a x *
        (2 * a * inner ℝ x (A x x) - LinearMap.trace ℝ E (A x).toLinearMap) := by
  rw [ellipticTrace, fderiv_gradient_radialGaussian, trace_comp_scalar_id_rankOne]
  ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_LinearCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem differentiable_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  (toDual ℝ E).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))

theorem gradient_const_sub {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : E) :
    gradient (fun y ↦ c - f y) x = -gradient f x := by
  simp only [gradient, ((hf x).hasFDerivAt.const_sub c).fderiv, map_neg]

theorem ellipticTrace_const_sub (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c - f y) x = -ellipticTrace A f x := by
  have hg : gradient (fun y ↦ c - f y) = fun y ↦ -gradient f y :=
    funext (gradient_const_sub (hf.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ c - f y)) x = -fderiv ℝ (gradient f) x := by
    rw [hg]
    exact ((differentiable_gradient hf x).hasFDerivAt.neg).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

theorem gradient_add_smul {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c • g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) x =
      fderiv ℝ f x + c • fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hD, map_add, map_smul]

theorem ellipticTrace_add_smul (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ f y + c • g y) x =
      ellipticTrace A f x + c * ellipticTrace A g x := by
  have hgrad : gradient (fun y ↦ f y + c • g y) =
      fun y ↦ gradient f y + c • gradient g y :=
    funext (gradient_add_smul (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ f y + c • g y)) x =
      fderiv ℝ (gradient f) x + c • fderiv ℝ (gradient g) x := by
    rw [hgrad]
    exact ((differentiable_gradient hf x).hasFDerivAt.add
      ((differentiable_gradient hg x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rfl

theorem trace_le_of_quadratic_upper (A : E →L[ℝ] E) {L : ℝ}
    (hA : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E A.toLinearMap ≤ L * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    ∑ i, inner ℝ (b i) (A (b i)) ≤ ∑ _i : Fin (Module.finrank ℝ E), L := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
    _ = _ := by simp [mul_comm]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_GaussianBarrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem gaussianBarrier_contDiff (a R : ℝ) :
    ContDiff ℝ ⊤ (gaussianBarrier (E := E) a R) :=
  contDiff_const.sub (radialGaussian_contDiff a)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_zero (a R : ℝ) {x : E} (hx : ‖x‖ = R) :
    gaussianBarrier a R x = 0 := by simp [gaussianBarrier, radialGaussian, hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_le_one {a : ℝ} (ha : 0 ≤ a) (x : E) :
    radialGaussian a x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_lower {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (x : E) :
    -1 ≤ gaussianBarrier a R x := by
  have h := radialGaussian_le_one ha x
  have hpos := Real.exp_pos (-a * R ^ 2)
  dsimp [gaussianBarrier]
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A fixed strictly negative gap on every strictly smaller ball. -/
theorem gaussianBarrier_inner_gap {a r R : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : E, ‖x‖ ≤ r → gaussianBarrier a R x ≤ -eta := by
  refine ⟨Real.exp (-a * r ^ 2) - Real.exp (-a * R ^ 2), ?_, ?_⟩
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have hs : r ^ 2 < R ^ 2 := by nlinarith
    nlinarith
  · intro x hx
    have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have he : Real.exp (-a * r ^ 2) ≤ radialGaussian a x := by
      apply Real.exp_le_exp.mpr
      nlinarith
    dsimp [gaussianBarrier]
    linarith

theorem ellipticTrace_gaussianBarrier (A : E → E →L[ℝ] E) (a R : ℝ) (x : E) :
    ellipticTrace A (gaussianBarrier a R) x =
      2 * a * radialGaussian a x *
        (LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x)) := by
  change ellipticTrace A (fun y ↦ Real.exp (-a * R ^ 2) - radialGaussian a y) x = _
  rw [ellipticTrace_const_sub A ((radialGaussian_contDiff a).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ellipticTrace_radialGaussian]
  ring

/-- With `a` chosen from the ellipticity constants, the barrier is an
elliptic supersolution outside the chosen inner ball. -/
theorem ellipticTrace_gaussianBarrier_nonpos
    (A : E → E →L[ℝ] E) {a lam L r : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 0 := by
  rw [ellipticTrace_gaussianBarrier]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (by positivity) (radialGaussian_pos a x).le
  · have htr := trace_le_of_quadratic_upper (A x) hhi
    have hq := mul_le_mul_of_nonneg_left (hlo x) (show 0 ≤ 2 * a by positivity)
    have hr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * a * lam by positivity)
    nlinarith

/-- The positive part of the barrier forcing is uniformly bounded, using
only the two ellipticity constants and the ambient dimension. -/
theorem ellipticTrace_gaussianBarrier_upper
    (A : E → E →L[ℝ] E) {a lam L : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (x : E)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 2 * a * (L * Module.finrank ℝ E) := by
  rw [ellipticTrace_gaussianBarrier]
  have htr := trace_le_of_quadratic_upper (A x) hhi
  have hq : 0 ≤ inner ℝ x (A x x) :=
    (mul_nonneg hlam (sq_nonneg _)).trans (hlo x)
  have hterm : LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x) ≤
      L * Module.finrank ℝ E := by nlinarith
  calc
    _ ≤ (2 * a * radialGaussian a x) * (L * Module.finrank ℝ E) :=
      mul_le_mul_of_nonneg_left hterm
        (mul_nonneg (by positivity) (radialGaussian_pos a x).le)
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (radialGaussian_le_one ha x)
        (show 0 ≤ (2 * a) * (L * (Module.finrank ℝ E : ℝ)) by positivity)
      nlinarith only [hg]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_NegativeABP
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_negativeContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (negativeContactSet K f) :=
  (measurableSet_lowerContactSet hf).inter (isOpen_lt hf.continuous continuous_const).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every small slope is already attained in the negative contact set. -/
theorem ball_subset_gradient_image_negativeContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' negativeContactSet K f := by
  intro v hv
  obtain ⟨y, hy, heq⟩ := ball_subset_gradient_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hv
  refine ⟨y, ⟨hy, ?_⟩, heq⟩
  have hs := hy.2 x₀ hx₀
  have hnorm : ‖fderiv ℝ f y‖ = ‖v‖ := by
    rw [← toDual_gradient, heq, LinearIsometryEquiv.norm_map]
  have hsmall : ‖v‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hv)
  have hl : fderiv ℝ f y (y - x₀) ≤ ‖v‖ * R := by
    calc
      _ ≤ ‖fderiv ℝ f y‖ * ‖y - x₀‖ := (le_abs_self _).trans ((fderiv ℝ f y).le_opNorm _)
      _ ≤ ‖v‖ * R := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left
          (hradius y (interior_subset hy.1)) (norm_nonneg v)
  rw [map_sub] at hs hl
  change f y < 0
  linarith

theorem negative_contact_measure_le_hessian_determinant
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  exact (measure_mono (ball_subset_gradient_image_negativeContactSet hK
    (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)).trans
      (addHaar_image_le_lintegral_abs_det_fderiv μ (measurableSet_negativeContactSet hf)
        (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt))

/-- The ABP estimate with forcing integrated only over negative contacts.
This stronger localization converts the estimate into sublevel-set growth. -/
theorem abp_negative_contact_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  refine (negative_contact_measure_le_hessian_determinant μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  apply setLIntegral_mono' (measurableSet_negativeContactSet hf)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  refine (abs_det_fderiv_gradient_le_laplacian_pow hf hx.1).trans ?_
  have hnonneg : 0 ≤ Laplacian.laplacian f x := by
    have h := (fderiv_gradient_isPositive_of_contact hf hx.1).trace_nonneg
    rwa [trace_fderiv_gradient hf] at h
  have hupper : Laplacian.laplacian f x ≤ max (g x) 0 / lam :=
    (laplacian_le_ellipticTrace_div_of_contact hf A hx.1 hlam (hA x hx)).trans
      (div_le_div_of_nonneg_right ((hg x hx).trans (le_max_left _ _)) hlam.le)
  exact pow_le_pow_left₀ hnonneg hupper _

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_LocalizedABP
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- When the positive forcing is bounded and supported in `S`, ABP gives
a quantitative lower bound on the measure of negative contacts in `S`. -/
theorem abp_localized_forcing
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    {S : Set E} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hinside : ∀ x ∈ negativeContactSet K f, x ∈ S → ellipticTrace A f x ≤ B)
    (houtside : ∀ x ∈ negativeContactSet K f, x ∉ S → ellipticTrace A f x ≤ 0) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E * μ (negativeContactSet K f ∩ S) := by
  classical
  let g : E → ℝ := fun x ↦ if x ∈ S then B else 0
  have hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x := by
    intro x hx
    by_cases hs : x ∈ S
    · simpa only [g, ite_eq_left hs] using hinside x hx hs
    · simpa only [g, ite_eq_right hs] using houtside x hx hs
  have h := abp_negative_contact_bound μ hK hf hx₀ hnegative hboundary hR hradius A hlam hA g hg
  have hn : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have heq : (fun x ↦ ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E)) =
      S.indicator (fun _ ↦ ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E) := by
    funext x
    by_cases hs : x ∈ S
    · simp only [g, ite_eq_left hs, max_eq_left hB, indicator_of_mem hs,
        ENNReal.ofReal_pow (div_nonneg hB hlam.le)]
    · simp only [g, ite_eq_right hs, max_self, zero_div, zero_pow hn,
        ENNReal.ofReal_zero, indicator_of_notMem hs]
  rw [heq, lintegral_indicator hS, lintegral_const] at h
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply hS, inter_comm S] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- A low value anywhere in a fixed larger ball forces a positive
amount of a bounded sublevel set in the unit ball. -/
theorem uniform_sublevel_growth_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M C : ℝ, 1 < M ∧ 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        μ (Metric.ball (0 : E) (1 / (4 * R))) ≤
          ENNReal.ofReal C * μ {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  have hRpos : 0 < R := by linarith
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let a : ℝ := L * d / (2 * lam) + 1
  have ha : 0 < a := by dsimp [a] <;> positivity
  have hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * (1 : ℝ) ^ 2 := by
    have ht : L * d ≤ a * (2 * lam) := (div_le_iff₀ (by positivity)).mp (by dsimp [a] <;> linarith)
    dsimp [d] at ht
    nlinarith
  obtain ⟨eta, heta, hgap⟩ := gaussianBarrier_inner_gap (E := E) ha (r := R) (R := 2 * R)
    hRpos.le (by linarith)
  let c : ℝ := 2 / eta
  have hc : 0 < c := by dsimp [c] <;> positivity
  have hceta : c * eta = 2 := by dsimp [c]; field_simp
  let D : ℝ := c * (2 * a * (L * d))
  have hD : 0 < D := by dsimp [D] <;> positivity
  refine ⟨c + 1, (D / lam) ^ Module.finrank ℝ E, by linarith, by positivity, ?_⟩
  intro A u hu hunonneg hlow hupp hLu x₀ hx₀ hux₀
  let K : Set E := Metric.closedBall 0 (2 * R)
  let w : E → ℝ := gaussianBarrier a (2 * R)
  let f : E → ℝ := fun x ↦ u x + c • w x
  have hw : ContDiff ℝ 2 w := (gaussianBarrier_contDiff a (2 * R)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hf : ContDiff ℝ 2 f := hu.add (hw.const_smul c)
  have hxnorm : ‖x₀‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
  have hxK : x₀ ∈ K := by
    change dist x₀ 0 ≤ 2 * R
    simpa only [dist_zero_right] using hxnorm.trans (by linarith)
  have hfsmall : f x₀ ≤ -1 := by
    have hg := mul_le_mul_of_nonneg_left (hgap x₀ hxnorm) hc.le
    change u x₀ + c * gaussianBarrier a (2 * R) x₀ ≤ -1
    nlinarith
  have hbd : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x := by
    intro x hx hxi
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hxe : ‖x‖ = 2 * R := by
      apply le_antisymm hxn
      by_contra hn
      have hxb : x ∈ Metric.ball (0 : E) (2 * R) := by
        simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn
      exact hxi ((interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball) hxb)
    have hwz : w x = 0 := gaussianBarrier_zero a (2 * R) hxe
    simpa only [f, hwz, smul_zero, add_zero] using hunonneg x hx
  have hrad : ∀ x ∈ K, ‖x - x₀‖ ≤ 4 * R := by
    intro x hx
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_sub_le x x₀).trans (by linarith)
  have hLf (x : E) : ellipticTrace A f x = ellipticTrace A u x + c * ellipticTrace A w x :=
    ellipticTrace_add_smul A hu hw c x
  have hinside : ∀ x ∈ negativeContactSet K f, x ∈ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ D := by
    intro x hx _
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hwupper := ellipticTrace_gaussianBarrier_upper A (2 * R) ha.le hlam.le hL.le x
      (hlow x hxK') (hupp x hxK')
    have h := mul_le_mul_of_nonneg_left hwupper hc.le
    rw [hLf]
    have hLu' := hLu x hx.1.1
    change ellipticTrace A u x + c * ellipticTrace A (gaussianBarrier a (2 * R)) x ≤ D
    dsimp [D, d]
    linarith
  have houtside : ∀ x ∈ negativeContactSet K f, x ∉ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ 0 := by
    intro x hx hxs
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hxn : 1 ≤ ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxs
    have hwneg := ellipticTrace_gaussianBarrier_nonpos A (2 * R) ha.le hlam.le hscale x
      (by nlinarith : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2) (hlow x hxK') (hupp x hxK')
    rw [hLf]
    exact add_nonpos (hLu x hx.1.1) (mul_nonpos_of_nonneg_of_nonpos hc.le hwneg)
  have habp := abp_localized_forcing μ (isCompact_closedBall (0 : E) (2 * R)) hf hxK
    (by linarith : f x₀ < 0) hbd (by positivity : (0 : ℝ) < 4 * R) hrad A hlam
    (fun x hx ↦ hlow x (interior_subset hx.1.1)) Metric.isOpen_ball.measurableSet hD.le hinside houtside
  have hsub : negativeContactSet K f ∩ Metric.ball (0 : E) 1 ⊆
      {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} := by
    intro x hx
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hx.2, ?_⟩
    have hfneg : u x + c * w x < 0 := hx.1.2
    have hwlower := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha.le (2 * R) x) hc.le
    change c * (-1) ≤ c * w x at hwlower
    nlinarith
  calc
    μ (Metric.ball (0 : E) (1 / (4 * R))) ≤ μ (Metric.ball (0 : E) (-f x₀ / (4 * R))) :=
      measure_mono (Metric.ball_subset_ball (by gcongr; linarith))
    _ ≤ _ := habp
    _ ≤ ENNReal.ofReal (D / lam) ^ Module.finrank ℝ E * μ {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ = _ := by rw [ENNReal.ofReal_pow (div_pos hD hlam).le]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_GrowthFraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Relative-measure formulation of the growth lemma. The positive
fraction and the level are uniform in the coefficients and solution. -/
theorem uniform_sublevel_growth_fraction_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        delta * μ.real (Metric.ball (0 : E) 1) ≤ μ.real {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  obtain ⟨M, C, hM, hC, hest⟩ := uniform_sublevel_growth_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  let q : ℝ := (1 / (4 * R) : ℝ) ^ Module.finrank ℝ E
  have hq : 0 < q := by dsimp [q] <;> positivity
  let delta : ℝ := min (1 / 2) (q / C)
  have hd : 0 < delta := lt_min (by norm_num) (div_pos hq hC)
  refine ⟨M, delta, hM, hd, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  have h := hest A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let S : Set E := {x | ‖x‖ < 1 ∧ u x ≤ M}
  have hSsub : S ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  have hSfinite : μ S ≠ ⊤ := ne_of_lt ((measure_mono hSsub).trans_lt measure_ball_lt_top)
  have hfinite : ENNReal.ofReal C * μ S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfinite
  have hr : μ.real (Metric.ball (0 : E) (1 / (4 * R))) ≤ C * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono hfinite h
  have hscale : μ.real (Metric.ball (0 : E) (1 / (4 * R))) = q * μ.real (Metric.ball (0 : E) 1) := by
    have he := congrArg ENNReal.toReal (addHaar_ball_of_pos μ (0 : E)
      (by positivity : (0 : ℝ) < 1 / (4 * R)))
    simpa only [measureReal_def, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using he
  rw [hscale] at hr
  calc
    delta * μ.real (Metric.ball (0 : E) 1) ≤ (q / C) * μ.real (Metric.ball (0 : E) 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (measureReal_nonneg)
    _ ≤ μ.real S := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hC).mpr (by nlinarith only [hr])

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Scaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rescalePoint_contDiff (z : E) (r : ℝ) :
    ContDiff ℝ ⊤ (rescalePoint z r) := contDiff_const.add (contDiff_id.const_smul r)

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_rescalePoint (z : E) (r : ℝ) (x : E) :
    HasFDerivAt (rescalePoint z r) (r • ContinuousLinearMap.id ℝ E) x := by
  change HasFDerivAt (fun y : E ↦ z + r • y) _ x
  have h : HasFDerivAt (fun y : E ↦ z + r • y)
      (0 + r • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_const z x).add ((hasFDerivAt_id x).const_smul r)
  simpa only [zero_add] using h

theorem gradient_rescalePoint {f : E → ℝ} (hf : Differentiable ℝ f)
    (z : E) (r : ℝ) (x : E) :
    gradient (fun y ↦ f (rescalePoint z r y)) x = r • gradient f (rescalePoint z r x) := by
  have hd : fderiv ℝ (fun y ↦ f (rescalePoint z r y)) x =
      (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) :=
    ((hf (rescalePoint z r x)).hasFDerivAt.comp x (hasFDerivAt_rescalePoint z r x)).fderiv
  have heq : (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) =
      r • fderiv ℝ f (rescalePoint z r x) := by
    ext v
    simp
  rw [gradient, hd, heq, map_smul]
  rfl

theorem fderiv_gradient_rescalePoint {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) (r : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ f (rescalePoint z r y))) x =
      r ^ 2 • fderiv ℝ (gradient f) (rescalePoint z r x) := by
  have hg : gradient (fun y ↦ f (rescalePoint z r y)) =
      fun y ↦ r • gradient f (rescalePoint z r y) :=
    funext (gradient_rescalePoint (hf.differentiable (by norm_num)) z r)
  have hd : HasFDerivAt (fun y ↦ r • gradient f (rescalePoint z r y))
      (r • (fderiv ℝ (gradient f) (rescalePoint z r x)).comp
        (r • ContinuousLinearMap.id ℝ E)) x :=
    (((differentiable_gradient hf (rescalePoint z r x)).hasFDerivAt.comp x
      (hasFDerivAt_rescalePoint z r x)).const_smul r)
  rw [hg, hd.fderiv]
  ext v
  simp [smul_smul, pow_two]

/-- Spatial dilation gives the expected square factor in the actual
variable-coefficient elliptic operator. -/
theorem ellipticTrace_rescalePoint (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : E) (r : ℝ) (x : E) :
    ellipticTrace (fun y ↦ A (rescalePoint z r y)) (fun y ↦ f (rescalePoint z r y)) x =
      r ^ 2 * ellipticTrace A f (rescalePoint z r x) := by
  unfold ellipticTrace
  rw [fderiv_gradient_rescalePoint hf, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl

theorem ellipticTrace_zero (A : E → E →L[ℝ] E) (x : E) :
    ellipticTrace A (fun _ ↦ 0) x = 0 := by
  simp [ellipticTrace]

theorem ellipticTrace_smul (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c • f y) x = c * ellipticTrace A f x := by
  simpa only [zero_add, ellipticTrace_zero] using
    (ellipticTrace_add_smul A (f := fun _ ↦ 0) contDiff_const hf c x)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_RescaleMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rescalePoint_inverse (z x : E) {r : ℝ} (hr : r ≠ 0) :
    rescalePoint z r (r⁻¹ • (x - z)) = x := by
  simp [rescalePoint, smul_smul, hr]

omit [FiniteDimensional ℝ E] in
theorem rescalePoint_surjective (z : E) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (rescalePoint z r) :=
  fun x ↦ ⟨r⁻¹ • (x - z), rescalePoint_inverse z x hr⟩

omit [FiniteDimensional ℝ E] in
theorem dist_rescalePoint (z x : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (rescalePoint z r x) z = r * ‖x‖ := by
  simp [dist_eq_norm, rescalePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

omit [FiniteDimensional ℝ E] in
theorem rescalePoint_image_ball (z : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    rescalePoint z r '' Metric.ball (0 : E) R = Metric.ball z (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le]
    exact mul_lt_mul_of_pos_left (by simpa using hx) hr
  · intro hy
    obtain ⟨x, rfl⟩ := rescalePoint_surjective z hr.ne' y
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le] at hy
    have hx : ‖x‖ < R := by nlinarith
    simpa using hx

variable [MeasurableSpace E] [BorelSpace E]

/-- Translation and positive spatial rescaling of an arbitrary set. -/
theorem measure_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ (rescalePoint z r '' S) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ S := by
  have heq : rescalePoint z r '' S = (fun y : E ↦ -z + y) ⁻¹' (r • S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change -z + (z + r • x) ∈ r • S
      simpa using smul_mem_smul_set hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨x, hx, ?_⟩
      change z + r • x = y
      change r • x = -z + y at hxy
      rw [hxy]
      abel
  rw [heq, measure_preimage_add, addHaar_smul_of_nonneg μ hr]

theorem measureReal_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ.real (rescalePoint z r '' S) = r ^ Module.finrank ℝ E * μ.real S := by
  simp only [measureReal_def, measure_rescalePoint_image μ z hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_GrowthBalls
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The growth estimate on arbitrary balls, with constants independent
of the center, radius, amplitude, coefficients, and supersolution. -/
theorem uniform_sublevel_growth_balls_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall z (R * r), u x₀ ≤ t →
        delta * μ.real (Metric.ball z r) ≤
          μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_fraction_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let v : E → ℝ := fun y ↦ t⁻¹ • u (rescalePoint z r y)
  let B : E → E →L[ℝ] E := fun y ↦ A (rescalePoint z r y)
  have hcomp : ContDiff ℝ 2 (fun y ↦ u (rescalePoint z r y)) :=
    hu.comp ((rescalePoint_contDiff z r).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  have hv : ContDiff ℝ 2 v := hcomp.const_smul t⁻¹
  have hmap (y : E) (hy : y ∈ Metric.closedBall (0 : E) (2 * R)) :
      rescalePoint z r y ∈ Metric.closedBall z (2 * R * r) := by
    rw [Metric.mem_closedBall, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ ≤ 2 * R := by simpa using hy
    nlinarith
  have hmap' (y : E) (hy : y ∈ interior (Metric.closedBall (0 : E) (2 * R))) :
      rescalePoint z r y ∈ Metric.ball z (2 * R * r) := by
    rw [interior_closedBall _ (by positivity : 2 * R ≠ 0)] at hy
    rw [Metric.mem_ball, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ < 2 * R := by simpa using hy
    nlinarith
  obtain ⟨y₀, hy₀⟩ := rescalePoint_surjective z hr.ne' x₀
  have hy₀ball : y₀ ∈ Metric.closedBall (0 : E) R := by
    have hdist := dist_rescalePoint z y₀ hr.le
    rw [hy₀] at hdist
    have hnorm : ‖y₀‖ ≤ R := by
      have hh : dist x₀ z ≤ R * r := hx₀
      nlinarith
    simpa using hnorm
  have hv₀ : v y₀ ≤ 1 := by
    dsimp [v]
    rw [hy₀]
    calc
      t⁻¹ * u x₀ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hux₀ (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hest := hg B v hv
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg _ (hmap y hy)))
    (fun y hy w ↦ hlo _ (hmap y hy) w)
    (fun y hy w ↦ hhi _ (hmap y hy) w)
    (fun y hy ↦ by
      change ellipticTrace B (fun y ↦ t⁻¹ • u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_smul B hcomp]
      change t⁻¹ * ellipticTrace (fun y ↦ A (rescalePoint z r y))
        (fun y ↦ u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_rescalePoint A hu]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hLu _ (hmap' y hy))))
    y₀ hy₀ball hv₀
  let S : Set E := {y | ‖y‖ < 1 ∧ v y ≤ M}
  have himage : rescalePoint z r '' S = {x : E | dist x z < r ∧ u x ≤ t * M} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_rescalePoint z y hr.le]
        nlinarith [hy.1]
      · have hh : u (rescalePoint z r y) / t ≤ M := by
          simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy.2
        have hh' := (div_le_iff₀ ht).mp hh
        simpa only [mul_comm] using hh'
    · intro hx
      obtain ⟨y, rfl⟩ := rescalePoint_surjective z hr.ne' x
      change dist (rescalePoint z r y) z < r ∧ u (rescalePoint z r y) ≤ t * M at hx
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [dist_rescalePoint z y hr.le] at hx
        nlinarith [hx.1]
      · have hh : u (rescalePoint z r y) / t ≤ M :=
          (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hx.2)
        simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  calc
    delta * μ.real (Metric.ball z r) =
        r ^ Module.finrank ℝ E * (delta * μ.real (Metric.ball (0 : E) 1)) := by
      have hh := measureReal_rescalePoint_image μ z hr.le (Metric.ball (0 : E) 1)
      rw [rescalePoint_image_ball z hr, mul_one] at hh
      rw [hh]
      ring
    _ ≤ r ^ Module.finrank ℝ E * μ.real S :=
      mul_le_mul_of_nonneg_left hest (pow_nonneg hr.le _)
    _ = μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
      rw [← measureReal_rescalePoint_image μ z hr.le S, himage]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_LaminarCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X I : Type*}

/-- A rank which strictly decreases under proper enlargement makes
every eligible member lie in an eligible maximal member. -/
theorem exists_maximal_member (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {i : I} (hi : i ∈ S) :
    ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j := by
  suffices h : ∀ n i, rank i = n → i ∈ S → ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j by
    exact h (rank i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hir hi
    by_cases hm : ∀ j ∈ S, Q i ⊆ Q j → j = i
    · exact ⟨i, ⟨hi, hm⟩, Subset.rfl⟩
    · push Not at hm
      obtain ⟨j, hj, hij, hji⟩ := hm
      have hlt : rank j < n := hir ▸ hrank i j hij hji
      obtain ⟨k, hk, hjk⟩ := ih (rank j) hlt j rfl hj
      exact ⟨k, hk, hij.trans hjk⟩

theorem maximalMembers_pairwiseDisjoint (Q : I → Set X) (S : Set I)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) :
    (maximalMembers Q S).PairwiseDisjoint Q := by
  intro i hi j hj hne
  rcases hlaminar i j with hdisj | hij | hji
  · exact hdisj
  · exact (hne (hi.2 j hj.1 hij).symm).elim
  · exact (hne (hj.2 i hi.1 hji)).elim

theorem maximalMembers_cover (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {A : Set X} (hcover : A ⊆ ⋃ i ∈ S, Q i) :
    A ⊆ ⋃ i : maximalMembers Q S, Q i := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨j, hj, hij⟩ := exists_maximal_member Q rank S hrank hi
  exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩

/-- Countable ranked laminar covering estimate. The maximal-member
selection, disjointness, and summation are conclusions, not inputs. -/
theorem measure_le_mul_of_ranked_laminar_cover [MeasurableSpace X] [Countable I]
    (μ : Measure X) (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i)
    (hmeas : ∀ i, MeasurableSet (Q i)) {A B : Set X} {theta : ℝ≥0∞}
    (hcover : A ⊆ ⋃ i ∈ S, Q i)
    (hsub : ∀ i ∈ S, Q i ⊆ B)
    (hdensity : ∀ i ∈ S, μ (A ∩ Q i) ≤ theta * μ (Q i)) :
    μ A ≤ theta * μ B := by
  let M := maximalMembers Q S
  have hc : A ⊆ ⋃ i : M, A ∩ Q i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (maximalMembers_cover Q rank S hrank hcover hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hp : Pairwise (fun i j : M ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact maximalMembers_pairwiseDisjoint Q S hlaminar i.property j.property
      (fun h ↦ hij (Subtype.ext h))
  have hU : (⋃ i : M, Q i) ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsub i i.property.1 hi
  calc
    μ A ≤ μ (⋃ i : M, A ∩ Q i) := measure_mono hc
    _ ≤ ∑' i : M, μ (A ∩ Q i) := measure_iUnion_le _
    _ ≤ ∑' i : M, theta * μ (Q i) := ENNReal.tsum_le_tsum fun i ↦ hdensity i i.property.1
    _ = theta * (∑' i : M, μ (Q i)) := ENNReal.tsum_mul_left
    _ = theta * μ (⋃ i : M, Q i) := by rw [measure_iUnion hp (fun i ↦ hmeas i)]
    _ ≤ theta * μ B := mul_le_mul_of_nonneg_left (measure_mono hU) zero_le

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DyadicBoxes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*}

theorem dyadicBox_le (B : Box ι) (w : List (Set ι)) : dyadicBox B w ≤ B := by
  induction w generalizing B with
  | nil => exact le_rfl
  | cons s w ih => exact (ih _).trans (B.splitCenterBox_le s)

theorem dyadicBox_width (B : Box ι) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      (B.upper i - B.lower i) / 2 ^ w.length := by
  induction w generalizing B with
  | nil => simp [dyadicBox]
  | cons s w ih =>
    simp only [dyadicBox, ih, Box.upper_sub_lower_splitCenterBox, List.length_cons,
      pow_succ, div_div]
    rw [mul_comm (2 : ℝ)]

theorem not_le_splitCenterBox [Nonempty ι] (B : Box ι) (s : Set ι) :
    ¬B ≤ B.splitCenterBox s := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hl := (Box.le_iff_bounds.mp h).1 i
  have hu := (Box.le_iff_bounds.mp h).2 i
  have hw := B.upper_sub_lower_splitCenterBox s i
  have hp := B.lower_lt_upper i
  linarith

theorem dyadicBox_disjoint_of_first_ne (B : Box ι) {s t : Set ι}
    (hst : s ≠ t) (v w : List (Set ι)) :
    Disjoint (dyadicBox B (s :: v) : Set (ι → ℝ)) (dyadicBox B (t :: w)) :=
  (B.disjoint_splitCenterBox hst).mono (dyadicBox_le _ v) (dyadicBox_le _ w)

theorem dyadicBox_laminar (B : Box ι) (v w : List (Set ι)) :
    Disjoint (dyadicBox B v : Set (ι → ℝ)) (dyadicBox B w) ∨
      dyadicBox B v ≤ dyadicBox B w ∨ dyadicBox B w ≤ dyadicBox B v := by
  induction v generalizing B w with
  | nil => exact Or.inr (Or.inr (dyadicBox_le B w))
  | cons s v ih =>
    cases w with
    | nil => exact Or.inr (Or.inl (dyadicBox_le B (s :: v)))
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact ih (B.splitCenterBox s) w
      · exact Or.inl (dyadicBox_disjoint_of_first_ne B hst v w)

/-- Strict enlargement strictly lowers the dyadic generation. -/
theorem dyadicBox_subset_length_lt [Nonempty ι] (B : Box ι)
    (v w : List (Set ι)) (hsub : dyadicBox B v ≤ dyadicBox B w) (hne : w ≠ v) :
    w.length < v.length := by
  induction v generalizing B w with
  | nil =>
    cases w with
    | nil => exact (hne rfl).elim
    | cons t w =>
      exact (not_le_splitCenterBox B t (hsub.trans (dyadicBox_le _ w))).elim
  | cons s v ih =>
    cases w with
    | nil => simp
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact Nat.succ_lt_succ (ih (B.splitCenterBox s) w hsub
          (fun h ↦ hne (congrArg (List.cons s) h)))
      · have hd := dyadicBox_disjoint_of_first_ne B hst v w
        obtain ⟨x, hx⟩ := (dyadicBox B (s :: v)).nonempty_coe
        exact (Set.disjoint_left.mp hd hx (hsub hx)).elim

/-- On a finite dyadic branch starting at a good box and ending at a
bad one, there is a good parent with a bad child containing the leaf. -/
theorem exists_dyadic_good_parent (P : Box ι → Prop) (B : Box ι)
    (w : List (Set ι)) (hroot : P B) (hleaf : ¬P (dyadicBox B w)) :
    ∃ (v : List (Set ι)) (s : Set ι), P (dyadicBox B v) ∧
      ¬P ((dyadicBox B v).splitCenterBox s) ∧
      dyadicBox B w ≤ (dyadicBox B v).splitCenterBox s := by
  induction w generalizing B with
  | nil => exact (hleaf hroot).elim
  | cons s w ih =>
    by_cases hs : P (B.splitCenterBox s)
    · obtain ⟨v, t, hv, ht, hsub⟩ := ih (B.splitCenterBox s) hs hleaf
      exact ⟨s :: v, t, hv, ht, hsub⟩
    · exact ⟨[], s, hroot, hs, dyadicBox_le _ w⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DyadicNeighborhoods
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*}

theorem exists_dyadicBox_mem_length (B : Box ι) {x : ι → ℝ} (hx : x ∈ B) (n : ℕ) :
    ∃ w : List (Set ι), w.length = n ∧ x ∈ dyadicBox B w := by
  induction n generalizing B with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := Box.exists_mem_splitCenterBox.mpr hx
    obtain ⟨w, hw, hxw⟩ := ih (B.splitCenterBox s) hs
    exact ⟨s :: w, by simp [hw], hxw⟩

theorem dyadicBox_distortion [Fintype ι] (B : Box ι) (w : List (Set ι)) :
    (dyadicBox B w).distortion = B.distortion :=
  Box.distortion_eq_of_sub_eq_div (dyadicBox_width B w)

theorem dyadicBox_dist_le [Fintype ι] (B : Box ι) (w : List (Set ι)) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ dyadicBox B w) (hy : y ∈ dyadicBox B w) :
    dist x y ≤ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ w.length) := by
  calc
    dist x y ≤ dist (dyadicBox B w).lower (dyadicBox B w).upper :=
      Real.dist_le_of_mem_pi_Icc (Box.coe_subset_Icc hx) (Box.coe_subset_Icc hy)
    _ ≤ (dyadicBox B w).distortion *
        ((dyadicBox B w).upper i - (dyadicBox B w).lower i) :=
      (dyadicBox B w).dist_le_distortion_mul i
    _ = _ := by rw [dyadicBox_distortion, dyadicBox_width]

/-- Dyadic descendants containing a point eventually fit in every
open neighborhood of that point. No differentiation theorem is needed
when the sets to be covered are open superlevel sets. -/
theorem exists_dyadicBox_subset_open [Fintype ι] [Nonempty ι]
    (B : Box ι) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : x ∈ B) (hxU : x ∈ U) :
    ∃ w : List (Set ι), x ∈ dyadicBox B w ∧ (dyadicBox B w : Set (ι → ℝ)) ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht : Tendsto (fun n : ℕ ↦ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ n))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  obtain ⟨w, hw, hxw⟩ := exists_dyadicBox_mem_length B hx n
  refine ⟨w, hxw, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hd := dyadicBox_dist_le B w i hy hxw
  rw [hw] at hd
  exact hd.trans_lt hn

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DyadicCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*}

theorem ennreal_mul_lt_self_of_lt_one {a b : ℝ≥0∞}
    (ha : a < 1) (hb : b ≠ 0) (hbt : b ≠ ⊤) : a * b < b := by
  have hat : a ≠ ⊤ := ne_of_lt (ha.trans (by simp))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hat hbt) hbt).mp
  rw [ENNReal.toReal_mul]
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb hbt
  have ha' : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hat (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha
  nlinarith

/-- Dyadic covering estimate for open sets. A high-density child
forces its whole parent into `D`; the conclusion is the strict
measure contraction needed for the growth-lemma iteration. -/
theorem dyadic_open_cover_measure [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hpos : ∀ w : List (Set ι), μ (dyadicBox B w : Set (ι → ℝ)) ≠ 0)
    (hroot : μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ B)
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * μ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        μ (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ D := by
  let P : Box ι → Prop := fun Q ↦ μ (A ∩ (Q : Set (ι → ℝ))) ≤ theta * μ Q
  let S : Set (List (Set ι)) :=
    {w | P (dyadicBox B w) ∧ ∃ s : Set ι, ¬P ((dyadicBox B w).splitCenterBox s)}
  have hcover : A ∩ (B : Set (ι → ℝ)) ⊆ ⋃ w ∈ S, (dyadicBox B w : Set (ι → ℝ)) := by
    intro x hx
    obtain ⟨w, hxw, hwA⟩ := exists_dyadicBox_subset_open B hA hx.2 hx.1
    have hbad : ¬P (dyadicBox B w) := by
      dsimp [P]
      rw [inter_eq_right.mpr hwA]
      exact not_le_of_gt (ennreal_mul_lt_self_of_lt_one htheta (hpos w)
        ((dyadicBox B w).measure_coe_lt_top μ).ne)
    obtain ⟨v, s, hv, hs, hsub⟩ := exists_dyadic_good_parent P B w hroot hbad
    exact mem_iUnion₂.mpr ⟨v, ⟨hv, s, hs⟩,
      (dyadicBox B v).splitCenterBox_le s (hsub hxw)⟩
  apply measure_le_mul_of_ranked_laminar_cover μ
    (fun w : List (Set ι) ↦ (dyadicBox B w : Set (ι → ℝ))) List.length S
    (fun v w hsub hne ↦ dyadicBox_subset_length_lt B v w hsub hne)
    (dyadicBox_laminar B) (fun w ↦ (dyadicBox B w).measurableSet_coe) hcover
  · intro w hw
    obtain ⟨s, hs⟩ := hw.2
    exact hparent w s (lt_of_not_ge hs)
  · intro w hw
    have heq : (A ∩ (B : Set (ι → ℝ))) ∩ (dyadicBox B w : Set (ι → ℝ)) =
        A ∩ (dyadicBox B w : Set (ι → ℝ)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
        fun hx ↦ ⟨⟨hx.1, dyadicBox_le B w hx.2⟩, hx.2⟩⟩
    rw [heq]
    exact hw.1

theorem box_volume_ne_zero [Fintype ι] (B : Box ι) :
    volume (B : Set (ι → ℝ)) ≠ 0 := by
  have hp : 0 < (volume (B : Set (ι → ℝ))).toReal := by
    rw [Box.volume_apply']
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)
  intro hz
  simp [hz] at hp

theorem dyadic_open_cover_volume [Fintype ι] [Nonempty ι] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume (B : Set (ι → ℝ)))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        volume (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume D :=
  dyadic_open_cover_measure volume B hA htheta
    (fun w ↦ box_volume_ne_zero (dyadicBox B w)) hroot hparent

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem norm_euclidean_le_card_mul (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ (Fintype.card ι : ℝ) * r := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hs : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = _ := by simp
  have hdd : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hdd (sq_nonneg r)
  have hp : 0 ≤ (Fintype.card ι : ℝ) * r := by positivity
  nlinarith [norm_nonneg x]

omit [Nonempty ι] in
theorem ball_subset_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    Metric.ball (cubeCenter B) r ⊆ euclideanBox B := by
  intro x hx
  have hn : ‖x - cubeCenter B‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  change ∀ i, B.lower i < x i ∧ x i ≤ B.upper i
  intro i
  have ha := PiLp.norm_apply_le (x - cubeCenter B) i
  change |x i - (B.lower i + B.upper i) / 2| ≤ ‖x - cubeCenter B‖ at ha
  have hab := abs_lt.mp (ha.trans_lt hn)
  constructor <;> linarith [hwidth i, hab.1, hab.2]

theorem euclideanBox_subset_closedBall (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter B) ((Fintype.card ι : ℝ) * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply norm_euclidean_le_card_mul _ hr
  intro i
  change |x i - (B.lower i + B.upper i) / 2| ≤ r
  have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
  rw [abs_le]
  constructor <;> linarith [hwidth i, hxi.1, hxi.2]

omit [Nonempty ι] in
theorem volume_euclideanBox (B : Box ι) :
    volume (euclideanBox B) = volume (B : Set (ι → ℝ)) :=
  (PiLp.volume_preserving_ofLp ι).measure_preimage B.measurableSet_coe.nullMeasurableSet

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeParents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
theorem euclideanBox_mono {B C : Box ι} (h : B ≤ C) : euclideanBox B ⊆ euclideanBox C :=
  fun _ hx ↦ h hx

omit [Fintype ι] [Nonempty ι] in
theorem cubeCenter_mem_euclideanBox (B : Box ι) : cubeCenter B ∈ euclideanBox B := by
  change ∀ i, B.lower i < (B.lower i + B.upper i) / 2 ∧
    (B.lower i + B.upper i) / 2 ≤ B.upper i
  intro i
  constructor <;> linarith [B.lower_lt_upper i]

omit [Fintype ι] in
theorem cube_halfwidth_le_of_le {B C : Box ι} {r R : ℝ} (h : B ≤ C)
    (hB : ∀ i, B.upper i - B.lower i = 2 * r)
    (hC : ∀ i, C.upper i - C.lower i = 2 * R) : r ≤ R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hlo := (Box.le_iff_bounds.mp h).1 i
  have hhi := (Box.le_iff_bounds.mp h).2 i
  linarith [hB i, hC i]

omit [Fintype ι] [Nonempty ι] in
theorem splitCenterBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) (i : ι) :
    (B.splitCenterBox s).upper i - (B.splitCenterBox s).lower i = 2 * r := by
  rw [Box.upper_sub_lower_splitCenterBox, hB]
  ring

/-- Every point of a parent cube lies in a fixed dimensional dilate
of the inscribed ball of any child cube. -/
theorem parent_subset_child_ball (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter (B.splitCenterBox s))
      (3 * (Fintype.card ι : ℝ) * r) := by
  intro x hx
  have hn : ‖x - cubeCenter (B.splitCenterBox s)‖ ≤
      (Fintype.card ι : ℝ) * (3 * r) := by
    apply norm_euclidean_le_card_mul _ (by positivity)
    intro i
    change |x i - ((B.splitCenterBox s).lower i + (B.splitCenterBox s).upper i) / 2| ≤ 3 * r
    have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
    by_cases hi : i ∈ s
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_true, if_true]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_false, if_false]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeDomains
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A single enlarged root ball contains all balls needed to apply
the growth lemma in dyadic subcubes. -/
theorem cube_growth_domain_subset {B C : Box ι} {r R : ℝ} (hCB : C ≤ B)
    (_ : 0 < r) (hR : 0 < R)
    (hC : ∀ i, C.upper i - C.lower i = 2 * r)
    (hB : ∀ i, B.upper i - B.lower i = 2 * R) :
    Metric.closedBall (cubeCenter C) (2 * (3 * (Fintype.card ι : ℝ)) * r) ⊆
      Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcenter := euclideanBox_subset_closedBall B hR.le hB
    (euclideanBox_mono hCB (cubeCenter_mem_euclideanBox C))
  have hrr := cube_halfwidth_le_of_le hCB hC hB
  have hscale := mul_le_mul_of_nonneg_left hrr
    (show 0 ≤ 6 * (Fintype.card ι : ℝ) by positivity)
  intro x hx
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hx hcenter
  have htri := dist_triangle x (cubeCenter C) (cubeCenter B)
  have hdR := mul_pos hd hR
  nlinarith

omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      2 * (r / (2 : ℝ) ^ w.length) := by
  rw [dyadicBox_width, hB]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_parent_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      4 * (r / (2 : ℝ) ^ (w.length + 1)) := by
  rw [dyadicBox_halfwidth B hB, pow_succ]
  ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_EuclideanCover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem measurableSet_euclideanBox (B : Box ι) : MeasurableSet (euclideanBox B) :=
  B.measurableSet_coe.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous.measurable

omit [Nonempty ι] in
theorem volume_coordinate_intersection (B : Box ι) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) = volume (A ∩ euclideanBox B) := by
  have heq : WithLp.toLp 2 ⁻¹' (A ∩ euclideanBox B) =
      (WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ)) := by
    ext x
    simp [euclideanBox]
  rw [← heq]
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (hA.inter (measurableSet_euclideanBox B)).nullMeasurableSet

/-- The dyadic open-set covering estimate in the actual Euclidean
norm and volume used by the elliptic differential operator. -/
theorem euclidean_dyadic_open_cover (B : Box ι)
    {A D : Set (EuclideanSpace ℝ ι)} (hA : IsOpen A) (hD : MeasurableSet D)
    {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ euclideanBox B) ≤ theta * volume (euclideanBox B))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume (euclideanBox ((dyadicBox B w).splitCenterBox s)) <
        volume (A ∩ euclideanBox ((dyadicBox B w).splitCenterBox s)) →
      euclideanBox (dyadicBox B w) ⊆ D) :
    volume (A ∩ euclideanBox B) ≤ theta * volume D := by
  have ht : Continuous (@WithLp.toLp 2 (ι → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  have hroot' : volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) ≤
      theta * volume (B : Set (ι → ℝ)) := by
    rw [volume_coordinate_intersection B hA.measurableSet, ← volume_euclideanBox B]
    exact hroot
  have h := dyadic_open_cover_volume B (hA.preimage ht) htheta hroot'
    (D := WithLp.toLp 2 ⁻¹' D) (fun w s hd ↦ by
      rw [volume_coordinate_intersection _ hA.measurableSet, ← volume_euclideanBox] at hd
      intro x hx
      exact hparent w s hd hx)
  rw [volume_coordinate_intersection B hA.measurableSet,
    (PiLp.volume_preserving_toLp ι).measure_preimage hD.nullMeasurableSet] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem real_volume_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    volume.real (euclideanBox B) = (2 * r) ^ Fintype.card ι := by
  simp only [measureReal_def, volume_euclideanBox, Box.volume_apply', hwidth,
    Finset.prod_const, Finset.card_univ]

omit [Nonempty ι] in
theorem exists_cube_measure_fraction {delta : ℝ} (hd : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∀ (B : Box ι) (r : ℝ), 0 < r →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      eta * volume.real (euclideanBox B) ≤
        delta * volume.real (Metric.ball (cubeCenter B) r) := by
  let omega : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hw : 0 < omega := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume _ (by norm_num))) measure_ball_lt_top.ne
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : 0 < c := by dsimp [c] <;> positivity
  let eta : ℝ := min (1 / 2) (delta * omega / c)
  have he : 0 < eta := lt_min (by norm_num) (div_pos (mul_pos hd hw) hc)
  refine ⟨eta, he, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro B r hr hwidth
  have hcoef : eta * c ≤ delta * omega :=
    (le_div_iff₀ hc).mp (min_le_right _ _)
  have hball : volume.real (Metric.ball (cubeCenter B) r) =
      r ^ Fintype.card ι * omega := by
    have h := congrArg ENNReal.toReal (addHaar_ball_of_pos volume (cubeCenter B) hr)
    simpa only [measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace, omega] using h
  rw [real_volume_euclideanBox B hwidth, hball]
  calc
    eta * (2 * r) ^ Fintype.card ι = (eta * c) * r ^ Fintype.card ι := by
      dsimp [c]
      rw [mul_pow]
      ring
    _ ≤ (delta * omega) * r ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le _)
    _ = delta * (r ^ Fintype.card ι * omega) := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Superlevel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The growth lemma in the form used by the covering argument:
a sufficiently small low-value set forces a lower bound throughout
the larger neighboring ball. -/
theorem small_sublevel_forces_lower_bound (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      μ.real {x : E | dist x z < r ∧ u x ≤ t * M} < delta * μ.real (Metric.ball z r) →
      ∀ x ∈ Metric.closedBall z (R * r), t < u x := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_balls_large μ hlam hL hR
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu hsmall x hx
  apply lt_of_not_ge
  intro hux
  exact (not_le_of_gt hsmall) (hg z r t hr ht A u hu hnonneg hlo hhi hLu x hx hux)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_LevelMeasure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X : Type*} [MeasurableSpace X]

theorem sublevel_add_superlevel (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hfinite : μ S ≠ ⊤) {u : X → ℝ} (hu : Measurable u) (t : ℝ) :
    μ.real (S ∩ {x | u x ≤ t}) + μ.real (S ∩ {x | t < u x}) = μ.real S := by
  have hd : Disjoint (S ∩ {x | u x ≤ t}) (S ∩ {x | t < u x}) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (show u x ≤ t from hx.2) (show t < u x from hy.2)
  have hU : (S ∩ {x | u x ≤ t}) ∪ (S ∩ {x | t < u x}) = S := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      by_cases ht : t < u x
      · exact Or.inr ⟨hx, ht⟩
      · exact Or.inl ⟨hx, le_of_not_gt ht⟩
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hhigh : μ (S ∩ {x | t < u x}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have h := measureReal_union hd (hS.inter (measurableSet_lt measurable_const hu)) hlow hhigh
  rw [hU] at h
  exact h.symm

theorem sublevel_lt_of_superlevel_gt (μ : Measure X) {S T : Set X}
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hTS : T ⊆ S)
    {u : X → ℝ} (hu : Measurable u) {t eta : ℝ}
    (hhigh : (1 - eta) * μ.real S < μ.real (S ∩ {x | t < u x})) :
    μ.real (T ∩ {x | u x ≤ t}) < eta * μ.real S := by
  have hadd := sublevel_add_superlevel μ hS hfinite hu t
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hmono := measureReal_mono (inter_subset_inter_left _ hTS) hlow
  linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_CubeGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A high-density superlevel set in a cube forces a lower bound on
a surrounding ball, large enough to contain the dyadic parent. -/
theorem cube_superlevel_ball {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M eta : ℝ, 1 < M ∧ 0 < eta ∧ eta < 1 ∧
      ∀ (B : Box ι) (r t : ℝ), 0 < r → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ellipticTrace A u x ≤ 0) →
      (1 - eta) * volume.real (euclideanBox B) <
        volume.real (euclideanBox B ∩ {x | t * M < u x}) →
      ∀ x ∈ Metric.closedBall (cubeCenter B) (3 * (Fintype.card ι : ℝ) * r), t < u x := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hR : 1 ≤ 3 * (Fintype.card ι : ℝ) := by linarith
  obtain ⟨M, delta, hM, hdelta, _, hg⟩ := small_sublevel_forces_lower_bound
    (volume : Measure (EuclideanSpace ℝ ι)) hlam hL hR
  obtain ⟨eta, heta, heta1, he⟩ := exists_cube_measure_fraction (ι := ι) hdelta
  refine ⟨M, eta, hM, heta, heta1, ?_⟩
  intro B r t hr ht hwidth A u hu hnonneg hlo hhi hLu hhigh
  let C := B
  have hCwidth : ∀ i, C.upper i - C.lower i = 2 * r := hwidth
  have hCfinite : volume (euclideanBox C) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (C.measure_coe_lt_top volume).ne
  have hsmall := sublevel_lt_of_superlevel_gt volume (measurableSet_euclideanBox C) hCfinite
    (ball_subset_euclideanBox C hCwidth) hu.continuous.measurable hhigh
  have hsmall' : volume.real {x : EuclideanSpace ℝ ι |
      dist x (cubeCenter C) < r ∧ u x ≤ t * M} <
      delta * volume.real (Metric.ball (cubeCenter C) r) :=
    hsmall.trans_le (he C r hr hCwidth)
  exact hg (cubeCenter C) r t hr ht A u hu hnonneg hlo hhi hLu hsmall'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_MeasureDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem cube_density_toReal (B : Box ι) {theta : ℝ} (htheta : 0 ≤ theta)
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ euclideanBox B)
    (h : ENNReal.ofReal theta * volume (euclideanBox B) < volume S) :
    theta * volume.real (euclideanBox B) < volume.real S := by
  have hB : volume (euclideanBox B) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (B.measure_coe_lt_top volume).ne
  have hSf : volume S ≠ ⊤ := ne_of_lt ((measure_mono hS).trans_lt hB.lt_top)
  have hprod : ENNReal.ofReal theta * volume (euclideanBox B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hreal := (ENNReal.toReal_lt_toReal hprod hSf).mpr h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal htheta] using hreal

/-- Uniform one-step decay of superlevel measure for a nonnegative
elliptic supersolution. All covering and growth ingredients are proved. -/
theorem uniform_superlevel_measure_decay {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ t : ℝ, 1 ≤ t →
      volume ({x | t * M < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta * volume ({x | t < u x} ∩ euclideanBox B) := by
  obtain ⟨M, eta, hM, heta, heta1, hg⟩ := cube_superlevel_ball (ι := ι) hlam hL
  have htpos : 0 < 1 - eta := sub_pos.mpr heta1
  have htlt : 1 - eta < 1 := by linarith
  refine ⟨M, 1 - eta, hM, htpos, htlt, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hx0 t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdomain := cube_growth_domain_subset (B := B) (C := B) le_rfl hR hR hB hB
  have hroot : volume ({x | t * M < u x} ∩ euclideanBox B) ≤
      ENNReal.ofReal (1 - eta) * volume (euclideanBox B) := by
    by_contra hn
    have hdensity := cube_density_toReal B htpos.le inter_subset_right (lt_of_not_ge hn)
    rw [inter_comm] at hdensity
    have hpoint := hg B R t hR ht' hB A u hu
      (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hLu x (hdomain (Metric.ball_subset_closedBall hx))) hdensity
    obtain ⟨x0, hx0, hu0⟩ := hx0
    have hrad : (Fintype.card ι : ℝ) * R ≤ 3 * (Fintype.card ι : ℝ) * R := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
    have hmem := Metric.closedBall_subset_closedBall hrad
      (euclideanBox_subset_closedBall B hR.le hB hx0)
    exact (not_lt_of_ge (hu0.trans ht)) (hpoint x0 hmem)
  apply euclidean_dyadic_open_cover B (isOpen_lt continuous_const hu.continuous)
    ((isOpen_lt continuous_const hu.continuous).measurableSet.inter (measurableSet_euclideanBox B))
    (ENNReal.ofReal_lt_one.mpr htlt) hroot
  intro w s hdensity x hx
  let P := dyadicBox B w
  let C := P.splitCenterBox s
  let r : ℝ := R / 2 ^ (w.length + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hP : ∀ i, P.upper i - P.lower i = 4 * r := dyadicBox_parent_halfwidth B hB w
  have hC : ∀ i, C.upper i - C.lower i = 2 * r := splitCenterBox_halfwidth P hP s
  have hCB : C ≤ B := (P.splitCenterBox_le s).trans (dyadicBox_le B w)
  have hdom := cube_growth_domain_subset hCB hr hR hC hB
  have hreal := cube_density_toReal C htpos.le inter_subset_right hdensity
  rw [inter_comm] at hreal
  have hpoint := hg C r t hr ht' hC A u hu
    (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hLu x (hdom (Metric.ball_subset_closedBall hx))) hreal
  exact ⟨hpoint x (parent_subset_child_ball P hr.le hP s hx),
    euclideanBox_mono (dyadicBox_le B w) hx⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_GeometricTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Geometric superlevel decay with constants depending only on the
dimension and ellipticity bounds. -/
theorem uniform_superlevel_geometric_tail {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ k : ℕ, volume ({x | M ^ k < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta ^ k * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, hdecay⟩ :=
    uniform_superlevel_measure_decay (ι := ι) hlam hL
  refine ⟨M, theta, hM, htheta, htheta1, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint k
  induction k with
  | zero => simpa only [pow_zero, one_mul] using (measure_mono inter_subset_right :
      volume ({x | (1 : ℝ) < u x} ∩ euclideanBox B) ≤ volume (euclideanBox B))
  | succ k ih =>
      have hstep := hdecay B R hR hB A u hu hnonneg hlo hhi hLu hpoint
        (M ^ k) (one_le_pow₀ hM.le)
      calc
        volume ({x | M ^ (k + 1) < u x} ∩ euclideanBox B) ≤
            ENNReal.ofReal theta * volume ({x | M ^ k < u x} ∩ euclideanBox B) := by
          simpa only [pow_succ] using hstep
        _ ≤ ENNReal.ofReal theta * (ENNReal.ofReal theta ^ k * volume (euclideanBox B)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = ENNReal.ofReal theta ^ (k + 1) * volume (euclideanBox B) := by
          rw [pow_succ]
          ac_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TailPointwise
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

theorem exists_power_strict_lower {M t : ℝ} (hM : 1 < M) (ht : 1 < t) :
    ∃ k : ℕ, M ^ k < t ∧ t ≤ M ^ (k + 1) := by
  have hex : ∃ n : ℕ, t ≤ M ^ n := by
    obtain ⟨n, _, hn⟩ := exists_nat_pow_near ht.le hM
    exact ⟨n + 1, hn.le⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    exact not_le_of_gt ht hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hk] using Nat.find_spec hex

/-- A small positive moment exponent can be chosen so that the
growth in the level grid is dominated by geometric measure decay. -/
theorem exists_moment_exponent {M theta : ℝ} (hM : 1 < M) (htheta : theta < 1) :
    ∃ p : ℝ, 0 < p ∧ theta * M ^ p < 1 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hc : ContinuousAt (fun p : ℝ ↦ theta * M ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hM0.ne')
  have he : ∀ᶠ p : ℝ in 𝓝 0, theta * M ^ p < 1 :=
    hc.eventually (gt_mem_nhds (by simpa only [Real.rpow_zero, mul_one] using htheta))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith

theorem rpow_le_geometric_indicators {M p : ℝ} (hM : 1 < M) (hp : 0 ≤ p) (t : ℝ) :
    ENNReal.ofReal t ^ p ≤ 1 + ∑' k : ℕ,
      if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0 := by
  by_cases ht : t ≤ 1
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr ht) hp
    have h' : ENNReal.ofReal t ^ p ≤ 1 := by simpa only [ENNReal.one_rpow] using h
    exact h'.trans le_self_add
  · obtain ⟨k, hk, hk'⟩ := exists_power_strict_lower hM (lt_of_not_ge ht)
    have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk') hp
    have hb : ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := by
      simpa only [ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast_mul,
        mul_comm (↑(k + 1) : ℝ) p, ENNReal.rpow_mul_natCast] using h
    calc
      ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := hb
      _ = (if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0) := by rw [ite_eq_left hk]
      _ ≤ ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 :=
        ENNReal.le_tsum (f := fun j : ℕ ↦
          if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0) k
      _ ≤ 1 + ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 := le_add_self

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TailIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X : Type*} [MeasurableSpace X]

theorem lintegral_rpow_le_geometric_tail (mu : Measure X) {u : X → ℝ}
    (hu : Measurable u) {M theta p : ℝ} (hM : 1 < M) (hp : 0 ≤ p)
    (htail : ∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) :
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤
      (1 + (ENNReal.ofReal M ^ p) *
        ∑' k : ℕ, ((ENNReal.ofReal M ^ p) * ENNReal.ofReal theta) ^ k) * mu univ := by
  let a := ENNReal.ofReal M ^ p
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ if M ^ k < u x then a ^ (k + 1) else 0
  have hf (k : ℕ) : Measurable (f k) := by
    change Measurable ({x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)))
    exact measurable_const.indicator (measurableSet_lt measurable_const hu)
  have hi (k : ℕ) : ∫⁻ x, f k x ∂mu = a ^ (k + 1) * mu {x | M ^ k < u x} := by
    change (∫⁻ x, {x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)) x ∂mu) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hu), lintegral_const]
    simp only [Measure.restrict_apply_univ]
  calc
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ∫⁻ x, 1 + ∑' k : ℕ, f k x ∂mu :=
      lintegral_mono (fun x ↦ rpow_le_geometric_indicators hM hp (u x))
    _ = mu univ + ∑' k : ℕ, a ^ (k + 1) * mu {x | M ^ k < u x} := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum (fun k ↦ (hf k).aemeasurable)]
      congr 1
      exact tsum_congr hi
    _ ≤ mu univ + ∑' k : ℕ, a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) := by
      exact add_le_add le_rfl
        (ENNReal.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (htail k) zero_le))
    _ = (1 + a * ∑' k : ℕ, (a * ENNReal.ofReal theta) ^ k) * mu univ := by
      have he (k : ℕ) : a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) =
          (a * (a * ENNReal.ofReal theta) ^ k) * mu univ := by
        rw [pow_succ, mul_pow]
        ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, add_mul, one_mul]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TailMoment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {X : Type*} [MeasurableSpace X]

/-- A geometric superlevel tail controls a positive moment, with
constants chosen before the measure and the function. -/
theorem geometric_tail_moment {M theta : ℝ} (hM : 1 < M)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (mu : Measure X) (u : X → ℝ), Measurable u →
      (∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) →
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ENNReal.ofReal C * mu univ := by
  obtain ⟨p, hp, hqreal⟩ := exists_moment_exponent hM htheta1
  have hM0 : 0 < M := zero_lt_one.trans hM
  let a : ℝ≥0∞ := ENNReal.ofReal M ^ p
  let q : ℝ≥0∞ := a * ENNReal.ofReal theta
  have hqeq : q = ENNReal.ofReal (theta * M ^ p) := by
    dsimp [q, a]
    rw [ENNReal.ofReal_mul htheta.le, ENNReal.ofReal_rpow_of_pos hM0]
    exact mul_comm _ _
  have hq : q < 1 := by
    rw [hqeq]
    exact ENNReal.ofReal_lt_one.mpr hqreal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hs : (∑' k : ℕ, q ^ k) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  let K : ℝ≥0∞ := 1 + a * ∑' k : ℕ, q ^ k
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top ha hs⟩
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one le_self_add
  refine ⟨p, K.toReal, hp, ENNReal.toReal_pos hKpos.ne' hK, ?_⟩
  intro mu u hu htail
  rw [ENNReal.ofReal_toReal hK]
  exact lintegral_rpow_le_geometric_tail mu hu hM hp.le htail

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_WeakHarnack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The normalized weak Harnack estimate for a nonnegative uniformly
elliptic supersolution, proved through ABP growth and dyadic covering. -/
theorem uniform_normalized_weak_harnack {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal C * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, htail⟩ :=
    uniform_superlevel_geometric_tail (ι := ι) hlam hL
  obtain ⟨p, C, hp, hC, hm⟩ := geometric_tail_moment
    (X := EuclideanSpace ℝ ι) hM htheta htheta1
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint
  have h := hm (volume.restrict (euclideanBox B)) u hu.continuous.measurable (fun k ↦ by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hu.continuous.measurable),
      Measure.restrict_apply_univ]
    exact htail B R hR hB A u hu hnonneg hlo hhi hLu hpoint k)
  simpa only [Measure.restrict_apply_univ] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HarnackScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

theorem lintegral_rpow_amplitude {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (u : X → ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu) =
      ENNReal.ofReal t ^ p * ∫⁻ x, ENNReal.ofReal (t⁻¹ * u x) ^ p ∂mu := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  have he : ENNReal.ofReal (u x) = ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * u x) := by
    rw [← ENNReal.ofReal_mul ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hp]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The weak Harnack estimate at an arbitrary positive normalization. -/
theorem uniform_weak_harnack_at_level {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t : ℝ), 0 < R → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hmain⟩ := uniform_normalized_weak_harnack (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t hR ht hB A u hu hnonneg hlo hhi hLu hpoint
  have hnonneg' : ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      0 ≤ t⁻¹ • u x := fun x hx ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg x hx)
  have hLu' : ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      ellipticTrace A (fun y ↦ t⁻¹ • u y) x ≤ 0 := by
    intro x hx
    rw [ellipticTrace_smul A hu]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hLu x hx)
  have hpoint' : ∃ x ∈ euclideanBox B, t⁻¹ • u x ≤ 1 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using (div_le_one ht).mpr hux
  have hn := hmain B R hR hB A (fun y ↦ t⁻¹ • u y) (hu.const_smul t⁻¹)
    hnonneg' hlo hhi hLu' hpoint'
  calc
    (∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p) = ENNReal.ofReal t ^ p *
        ∫⁻ x in euclideanBox B, ENNReal.ofReal (t⁻¹ * u x) ^ p :=
      lintegral_rpow_amplitude _ u ht hp.le
    _ ≤ ENNReal.ofReal t ^ p * (ENNReal.ofReal C * volume (euclideanBox B)) :=
      mul_le_mul_of_nonneg_left hn zero_le
    _ = ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos ht]
      ac_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Quadratic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem gradient_norm_sq (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  rw [gradient, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  change (toDual ℝ E).symm ((2 : ℕ) • (toDual ℝ E) x) = _
  rw [map_nsmul, LinearIsometryEquiv.symm_apply_apply]
  simp only [two_smul]

omit [FiniteDimensional ℝ E] in
theorem norm_sq_sub_contDiff (z : E) : ContDiff ℝ ⊤ (fun y : E ↦ ‖y - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

theorem gradient_norm_sq_sub (z x : E) :
    gradient (fun y : E ↦ ‖y - z‖ ^ 2) x = (2 : ℝ) • (x - z) := by
  have hd : Differentiable ℝ (fun y : E ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h := gradient_rescalePoint hd (-z) 1 x
  simpa only [rescalePoint, one_smul, gradient_norm_sq, sub_eq_add_neg, add_comm] using h

theorem fderiv_gradient_norm_sq_sub (z x : E) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y - z‖ ^ 2)) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  have hg : gradient (fun y : E ↦ ‖y - z‖ ^ 2) = fun y ↦ (2 : ℝ) • (y - z) :=
    funext (gradient_norm_sq_sub z)
  rw [hg]
  exact (((hasFDerivAt_id x).sub_const z).const_smul (2 : ℝ)).fderiv

theorem ellipticTrace_norm_sq_sub (A : E → E →L[ℝ] E) (z x : E) :
    ellipticTrace A (fun y : E ↦ ‖y - z‖ ^ 2) x =
      2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  rw [ellipticTrace, fderiv_gradient_norm_sq_sub]
  have he : (A x).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ E) = (2 : ℝ) • A x := by
    ext v
    simp
  rw [he, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem quadraticBarrier_contDiff (z : E) (R : ℝ) :
    ContDiff ℝ ⊤ (quadraticBarrier z R) := contDiff_const.sub (norm_sq_sub_contDiff z)

theorem ellipticTrace_quadraticBarrier (A : E → E →L[ℝ] E) (z x : E) (R : ℝ) :
    ellipticTrace A (quadraticBarrier z R) x =
      -2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  change ellipticTrace A (fun y ↦ R ^ 2 - ‖y - z‖ ^ 2) x = _
  rw [ellipticTrace_const_sub A ((norm_sq_sub_contDiff z).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ellipticTrace_norm_sq_sub]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_nonneg {z x : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ Metric.closedBall z R) : 0 ≤ quadraticBarrier z R x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  dsimp [quadraticBarrier]
  nlinarith [norm_nonneg (x - z)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_le (z x : E) (R : ℝ) : quadraticBarrier z R x ≤ R ^ 2 := by
  dsimp [quadraticBarrier]
  nlinarith [sq_nonneg ‖x - z‖]

theorem trace_ge_of_quadratic_lower (A : E →L[ℝ] E) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * Module.finrank ℝ E ≤ LinearMap.trace ℝ E A.toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    lam * Module.finrank ℝ E = ∑ _i : Fin (Module.finrank ℝ E), lam := by simp [mul_comm]
    _ ≤ ∑ i, inner ℝ (b i) (A (b i)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)

theorem ellipticTrace_quadratic_correction (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z x : E) (R : ℝ) {lam K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hLu : ellipticTrace A u x ≤ 2 * K * lam * Module.finrank ℝ E) :
    ellipticTrace A (fun y ↦ u y + K • quadraticBarrier z R y) x ≤ 0 := by
  rw [ellipticTrace_add_smul A hu ((quadraticBarrier_contDiff z R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ellipticTrace_quadraticBarrier]
  have htr := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hA) hK
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HarnackSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Weak Harnack with bounded forcing, expressed using the coefficient
of the quadratic correction. Every nonnegative constant forcing bound
has this form since the dimension and lower ellipticity bound are positive. -/
theorem uniform_weak_harnack_bounded_source {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t K : ℝ), 0 < R → 0 < t → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 2 * K * lam * Fintype.card ι) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * (t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) ^ p) *
          volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hh⟩ := uniform_weak_harnack_at_level (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t K hR ht hK hB A u hu hnonneg hlo hhi hLu hpoint
  let D : ℝ := 8 * (Fintype.card ι : ℝ) * R
  let w := fun x ↦ u x + K • quadraticBarrier (cubeCenter B) D x
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hT : 0 < t + K * D ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg D)]
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hw : ContDiff ℝ 2 w :=
    hu.add (((quadraticBarrier_contDiff (cubeCenter B) D).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).const_smul K)
  have hwn : ∀ x ∈ Metric.closedBall (cubeCenter B) D, 0 ≤ w x := by
    intro x hx
    exact add_nonneg (hnonneg x hx) (mul_nonneg hK (quadraticBarrier_nonneg hD hx))
  have hwL : ∀ x ∈ Metric.ball (cubeCenter B) D, ellipticTrace A w x ≤ 0 := by
    intro x hx
    apply ellipticTrace_quadratic_correction A hu (cubeCenter B) x D hK
      (hlo x (Metric.ball_subset_closedBall hx))
    simpa only [finrank_euclideanSpace] using hLu x hx
  have hwp : ∃ x ∈ euclideanBox B, w x ≤ t + K * D ^ 2 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    have hqb := mul_le_mul_of_nonneg_left (quadraticBarrier_le (cubeCenter B) x D) hK
    change u x + K * quadraticBarrier (cubeCenter B) D x ≤ _
    linarith
  have hbound := hh B R (t + K * D ^ 2) hR hT hB A w hw hwn hlo hhi hwL hwp
  apply le_trans (lintegral_mono_ae ?_) hbound
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBox B)] with x hx
  apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  have hq := mul_nonneg hK (quadraticBarrier_nonneg hD (hQ hx))
  change u x ≤ u x + K * quadraticBarrier (cubeCenter B) D x
  linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_CommonPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

theorem exists_lt_of_setLIntegral_lt_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ≥0∞)
    {a : ℝ≥0∞} (h : (∫⁻ x in S, f x ∂μ) < a * μ S) :
    ∃ x ∈ S, f x < a := by
  by_contra! hn
  have hlo : a * μ S ≤ ∫⁻ x in S, f x ∂μ := by
    calc
      _ = ∫⁻ _x in S, a ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem hS] with x hx
        exact hn x hx)
  exact (not_lt_of_ge hlo) h

/-- Finitely many moment bounds have a common good point. This supplies
the simultaneous direction selection in the oscillation argument. -/
theorem finite_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (hμ0 : μ S ≠ 0) (hμfin : μ S ≠ ∞)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    {A : ℝ} (hA : 0 < A)
    (hbound : ∀ i, (∫⁻ x in S, f i x ∂μ) ≤ ENNReal.ofReal A * μ S) :
    ∃ x ∈ S, ∀ i, f i x < ENNReal.ofReal (2 * (Fintype.card I : ℝ) * A) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hsum : (∫⁻ x in S, ∑ i, f i x ∂μ) ≤ ENNReal.ofReal (N * A) * μ S := by
    calc
      _ = ∑ i, ∫⁻ x in S, f i x ∂μ := by
        exact lintegral_finsetSum _ (fun i _ ↦ hf i)
      _ ≤ ∑ _i : I, ENNReal.ofReal A * μ S := Finset.sum_le_sum (fun i _ ↦ hbound i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.ofReal_mul hN.le]
        congr 2
        simp [N]
  have hstrict : ENNReal.ofReal (N * A) * μ S <
      ENNReal.ofReal (2 * N * A) * μ S := by
    apply (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ N * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * N * A)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (ENNReal.toReal_pos hμ0 hμfin)
  obtain ⟨x, hx, hxsum⟩ := exists_lt_of_setLIntegral_lt_const μ hS
    (fun x ↦ ∑ i, f i x) (hsum.trans_lt hstrict)
  refine ⟨x, hx, fun i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)).trans_lt hxsum

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_MomentPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- A common pointwise bound obtained from the small-exponent moments.
The multiplicative constant is independent of the scale and the measure. -/
theorem finite_rpow_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ K > 0, ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ D : ℝ, 0 < D → ∀ v : I → X → ℝ,
      (∀ i, Measurable (v i)) → (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (C * D ^ p) * μ S) →
      ∃ x ∈ S, ∀ i, v i x ≤ K * D := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let K := (2 * N * C) ^ p⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hKpow : K ^ p = 2 * N * C := Real.rpow_inv_rpow (by positivity) hp.ne'
  refine ⟨K, hK, ?_⟩
  intro μ S hS hμ0 hμfin D hD v hv hnonneg hbound
  have hf (i : I) : Measurable (fun x ↦ ENNReal.ofReal (v i x) ^ p) := by
    fun_prop
  obtain ⟨x, hx, hpoint⟩ := finite_moments_common_point μ hS hμ0 hμfin
    (fun i x ↦ ENNReal.ofReal (v i x) ^ p) hf (by positivity : 0 < C * D ^ p) hbound
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hi := hpoint i
  rw [ENNReal.ofReal_rpow_of_nonneg (hnonneg i x hx) hp.le] at hi
  have hreal : (v i x) ^ p < 2 * N * (C * D ^ p) := by
    by_contra! hn
    exact (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal hn)
  apply (Real.rpow_le_rpow_iff (hnonneg i x hx) (mul_nonneg hK.le hD.le) hp).mp
  rw [Real.mul_rpow hK.le hD.le, hKpow]
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_OscillationMoment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- Small-exponent Harnack moments and a finite-direction comparison imply
a strict contraction of oscillation. All constants precede the functions. -/
theorem oscillation_contraction_of_moments {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p H δ C E : ℝ}
    (hp : 0 < p) (hH : 0 < H) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 ≤ E) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ (v : I → X → ℝ) (d : I → ℝ) (r small large : ℝ),
      0 < r → (∀ i, 0 ≤ d i) → (∀ i, Measurable (v i)) →
      (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (H * (d i + r) ^ p) * μ S) →
      (∀ y ∈ S, δ * small ≤ C * (∑ i, v i y) + E * r) →
      (∑ i, d i) ≤ large - small → small ≤ θ * large + r := by
  classical
  obtain ⟨K, hK, hpoint⟩ := finite_rpow_moments_common_point (X := X) (I := I) hp hH
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let A := (C * N * K + E) / δ
  have hA : 0 < A := div_pos (by positivity) hδ
  let θ := A / (1 + A)
  have hθ : 0 < θ := div_pos hA (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro μ S hS hμ0 hμfin v d r small large hr hd hv hnonneg hmom hcomp hdiff
  let D := (∑ i, d i) + r
  have hsumd : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  have hD : 0 < D := by dsimp [D] <;> linarith
  have hrD : r ≤ D := by dsimp [D] <;> linarith
  have hdi (i : I) : d i + r ≤ D := by
    have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    dsimp [D]
    linarith
  have hmomD (i : I) : (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
      ENNReal.ofReal (H * D ^ p) * μ S := by
    apply (hmom i).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hd i]) (hdi i) hp.le) hH.le
  obtain ⟨y, hy, hyv⟩ := hpoint μ S hS hμ0 hμfin D hD v hv hnonneg hmomD
  have hvsum : (∑ i, v i y) ≤ N * (K * D) := by
    calc
      _ ≤ ∑ _i : I, K * D := Finset.sum_le_sum (fun i _ ↦ hyv i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hraw : δ * small ≤ (C * N * K + E) * D := by
    have hc := hcomp y hy
    have hcv := mul_le_mul_of_nonneg_left hvsum hC.le
    have he := mul_le_mul_of_nonneg_left hrD hE
    nlinarith
  have hcontrol : small ≤ A * D := by
    calc
      small ≤ ((C * N * K + E) * D) / δ :=
        (le_div_iff₀ hδ).mpr (by nlinarith [hraw])
      _ = A * D := by dsimp [A] <;> ring
  have hcontrol' : small ≤ A * (large - small + r) := by
    apply hcontrol.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    dsimp [D]
    linarith
  have hlast : small ≤ θ * (large + r) := by
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + A)).mpr
    nlinarith
  apply hlast.trans
  nlinarith [mul_le_mul_of_nonneg_right hθ1.le hr.le]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_CubeOscillation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

/-- Oscillation contraction for a finite family of elliptic subsolutions
coupled by the positive-direction comparison. This uses the proved weak
Harnack inequality, including its bounded forcing correction. -/
theorem cube_oscillation_contraction {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (B : Box ι) (R K : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ) (M m Msmall msmall : J → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        lam * ‖z‖ ^ 2 ≤ inner ℝ z (A x z)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        inner ℝ z (A x z) ≤ L * ‖z‖ ^ 2) →
      (∀ j x, x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        m j ≤ w j x ∧ w j x ≤ M j) →
      (∀ j x, x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ j, m j ≤ msmall j ∧ msmall j ≤ Msmall j ∧ Msmall j ≤ M j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = Msmall j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = msmall j) →
      (∀ x ∈ euclideanBox B, ∀ y ∈ euclideanBox B,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * R) ≤ ∑ j, a j * (w j x - w j y)) →
      (∑ j, (Msmall j - msmall j)) ≤ θ * (∑ j, (M j - m j)) +
        (R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  obtain ⟨θ, hθ, hθ1, hosc⟩ := oscillation_contraction_of_moments
    (X := EuclideanSpace ℝ ι) (I := J) hp hH hδ (mul_pos hN hC) (mul_nonneg hN.le hF)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro B R K hR hK hB A w M m Msmall msmall hw hlo hhi houter hsource hlevels hmax hmin hrel
  let r := R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2
  let d : J → ℝ := fun j ↦ M j - Msmall j
  let v : J → EuclideanSpace ℝ ι → ℝ := fun j x ↦ M j - w j x
  have hr : 0 < r := by dsimp [r] <;> positivity
  have hRr : R ≤ r := by dsimp [r] <;> nlinarith [mul_nonneg hK (sq_nonneg (8 * (Fintype.card ι : ℝ) * R))]
  have hd (j : J) : 0 ≤ d j := sub_nonneg.mpr (hlevels j).2.2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hv (j : J) : ContDiff ℝ 2 (v j) := contDiff_const.sub (hw j)
  have hvnonneg (j : J) (x) (hx : x ∈ euclideanBox B) : 0 ≤ v j x :=
    sub_nonneg.mpr (houter j x (hQ hx)).2
  have hmom (j : J) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (d j + r) ^ p) * volume (euclideanBox B) := by
    have ht : 0 < d j + R := add_pos_of_nonneg_of_pos (hd j) hR
    have hpoint : ∃ x ∈ euclideanBox B, v j x ≤ d j + R := by
      obtain ⟨x, hx, hxw⟩ := hmax j
      refine ⟨x, hx, ?_⟩
      dsimp [v, d]
      rw [hxw]
      linarith
    have hs := hh B R (d j + R) K hR ht hK hB A (v j) (hv j)
      (fun x hx ↦ sub_nonneg.mpr (houter j x hx).2) hlo hhi (by
        intro x hx
        change ellipticTrace A (fun y ↦ M j - w j y) x ≤ _
        rw [ellipticTrace_const_sub A (hw j)]
        linarith [hsource j x hx]) hpoint
    simpa only [r, add_assoc] using hs
  have hcomp (y) (hy : y ∈ euclideanBox B) :
      δ * (∑ j, (Msmall j - msmall j)) ≤ (N * C) * (∑ j, v j y) + (N * F) * r := by
    have hk (j : J) : δ * (Msmall j - msmall j) ≤ C * (∑ i, v i y) + F * R := by
      obtain ⟨x, hx, hxw⟩ := hmin j
      obtain ⟨a, ha, har⟩ := hrel x hx y hy
      have hc := weighted_deficit_comparison a M (fun i ↦ w i x) (fun i ↦ w i y)
        hδ.le ha (fun i ↦ (houter i x (hQ hx)).2) (fun i ↦ (houter i y (hQ hy)).2) har j
      rw [hxw] at hc
      apply le_trans _ hc
      exact mul_le_mul_of_nonneg_left (by linarith [(hlevels j).2.2]) hδ.le
    calc
      _ = ∑ j, δ * (Msmall j - msmall j) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : J, (C * (∑ i, v i y) + F * R) := Finset.sum_le_sum (fun j _ ↦ hk j)
      _ = (N * C) * (∑ i, v i y) + (N * F) * R := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRr (mul_nonneg hN.le hF))
  have hdiff : (∑ j, d j) ≤ (∑ j, (M j - m j)) - ∑ j, (Msmall j - msmall j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [d]
    linarith [(hlevels j).1]
  exact hosc volume (euclideanBox B) (measurableSet_euclideanBox B) hQ0 hQfin v d r
    (∑ j, (Msmall j - msmall j)) (∑ j, (M j - m j)) hr hd
    (fun j ↦ (hv j).continuous.measurable) hvnonneg hmom hcomp hdiff

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_BallExtrema
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [MetricSpace E] [ProperSpace E]

theorem ballLower_le_le_ballUpper {w : E → ℝ} (hw : Continuous w)
    {z x : E} {r : ℝ} (hx : x ∈ closedBall z r) :
    ballLower w z r ≤ w x ∧ w x ≤ ballUpper w z r := by
  exact ⟨csInf_le ((isCompact_closedBall z r).bddBelow_image hw.continuousOn)
      (mem_image_of_mem w hx),
    le_csSup ((isCompact_closedBall z r).bddAbove_image hw.continuousOn)
      (mem_image_of_mem w hx)⟩

theorem exists_ballUpper {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballUpper w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm (ballLower_le_le_ballUpper hw hx).2 ?_⟩
  apply csSup_le (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmax hy

theorem exists_ballLower {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballLower w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (ballLower_le_le_ballUpper hw hx).1⟩
  apply le_csInf (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmin hy

theorem ball_extrema_mono {w : E → ℝ} (hw : Continuous w) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    ballLower w z s ≤ ballLower w z r ∧ ballUpper w z r ≤ ballUpper w z s := by
  obtain ⟨x, hx, hxw⟩ := exists_ballLower hw z hr
  obtain ⟨y, hy, hyw⟩ := exists_ballUpper hw z hr
  constructor
  · rw [← hxw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hx)).1
  · rw [← hyw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hy)).2

theorem familyOscillation_mono {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    familyOscillation w z r ≤ familyOscillation w z s := by
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hlo, hhi⟩ := ball_extrema_mono (hw j) z hr hrs
  linarith

theorem abs_sub_le_ball_oscillation {w : E → ℝ} (hw : Continuous w)
    {z x y : E} {r : ℝ} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |w x - w y| ≤ ballUpper w z r - ballLower w z r := by
  obtain ⟨hxl, hxu⟩ := ballLower_le_le_ballUpper hw hx
  obtain ⟨hyl, hyu⟩ := ballLower_le_le_ballUpper hw hy
  rw [abs_le]
  constructor <;> linarith

theorem familyOscillation_le_of_abs_le {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r W : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ j x, x ∈ closedBall z r → |w j x| ≤ W) :
    familyOscillation w z r ≤ 2 * W * Fintype.card J := by
  calc
    _ ≤ ∑ _j : J, 2 * W := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨x, hx, hxw⟩ := exists_ballUpper (hw j) z hr
      obtain ⟨y, hy, hyw⟩ := exists_ballLower (hw j) z hr
      have hxu := (abs_le.mp (hbound j x hx)).2
      have hyl := (abs_le.mp (hbound j y hy)).1
      rw [← hxw, ← hyw]
      linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_CenteredCube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_width (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (i : ι) :
    (centeredCube z r hr).upper i - (centeredCube z r hr).lower i = 2 * r := by
  dsimp [centeredCube]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_center (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    cubeCenter (centeredCube z r hr) = z := by
  ext i
  change (z i - r + (z i + r)) / 2 = z i
  ring

omit [Nonempty ι] in
theorem closedBall_subset_centeredCube (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    closedBall z r ⊆ euclideanBox (centeredCube z (2 * r) (by positivity)) := by
  have h := ball_subset_euclideanBox (centeredCube z (2 * r) (by positivity))
    (centeredCube_width z (by positivity))
  rw [centeredCube_center] at h
  exact (closedBall_subset_ball (by linarith : r < 2 * r)).trans h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_BallOscillation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

/-- The cube weak-Harnack argument applied to the actual extrema on concentric
closed balls. The scale ratio depends only on the ambient dimension. -/
theorem ball_oscillation_contraction {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (z : EuclideanSpace ℝ ι) (r K : ℝ), 0 < r → 0 ≤ K →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z (16 * (Fintype.card ι : ℝ) * r) →
        -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∀ y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * r),
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * r) ≤ ∑ j, a j * (w j x - w j y)) →
      familyOscillation w z r ≤ θ * familyOscillation w z (16 * (Fintype.card ι : ℝ) * r) +
        (2 * r + K * (16 * (Fintype.card ι : ℝ) * r) ^ 2) := by
  classical
  obtain ⟨θ, hθ, hθ1, hc⟩ := cube_oscillation_contraction (ι := ι) (J := J)
    hlam hL hδ hC hF
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro z r K hr hK A w hw hlo hhi hsource hrel
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hrr : r ≤ 16 * d * r := by nlinarith
  let B := centeredCube z (2 * r) (by positivity)
  have hcenter : cubeCenter B = z := centeredCube_center z (by positivity)
  have hrad : 8 * (Fintype.card ι : ℝ) * (2 * r) = 16 * d * r := by dsimp [d] <;> ring
  have hQ : euclideanBox B ⊆ closedBall z (16 * d * r) := by
    have h := euclideanBox_subset_closedBall B (by positivity : 0 ≤ 2 * r)
      (centeredCube_width z (by positivity))
    rw [hcenter] at h
    apply h.trans (closedBall_subset_closedBall ?_)
    change d * (2 * r) ≤ 16 * d * r
    nlinarith
  have hsmall : closedBall z r ⊆ euclideanBox B := closedBall_subset_centeredCube z hr
  have hlevels (j : J) :
      ballLower (w j) z (16 * d * r) ≤ ballLower (w j) z r ∧
      ballLower (w j) z r ≤ ballUpper (w j) z r ∧
      ballUpper (w j) z r ≤ ballUpper (w j) z (16 * d * r) := by
    obtain ⟨hm, hM⟩ := ball_extrema_mono (hw j).continuous z hr.le hrr
    obtain ⟨hl, hu⟩ := ballLower_le_le_ballUpper (hw j).continuous
      (show z ∈ closedBall z r by simp [hr.le])
    exact ⟨hm, hl.trans hu, hM⟩
  have hout (j : J) (x) (hx : x ∈ closedBall (cubeCenter B)
      (8 * (Fintype.card ι : ℝ) * (2 * r))) :
      ballLower (w j) z (16 * d * r) ≤ w j x ∧
        w j x ≤ ballUpper (w j) z (16 * d * r) := by
    rw [hcenter, hrad] at hx
    exact ballLower_le_le_ballUpper (hw j).continuous hx
  have hmax (j : J) : ∃ x ∈ euclideanBox B, w j x = ballUpper (w j) z r := by
    obtain ⟨x, hx, heq⟩ := exists_ballUpper (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hmin (j : J) : ∃ x ∈ euclideanBox B, w j x = ballLower (w j) z r := by
    obtain ⟨x, hx, heq⟩ := exists_ballLower (hw j).continuous z hr.le
    exact ⟨x, hsmall hx, heq⟩
  have hcoupled (x) (hx : x ∈ euclideanBox B) (y) (hy : y ∈ euclideanBox B) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(F * (2 * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨a, ha, hxy⟩ := hrel x (hQ hx) y (hQ hy)
    refine ⟨a, ha, ?_⟩
    nlinarith [mul_nonneg hF hr.le]
  have h := hc B (2 * r) K (by positivity) hK (centeredCube_width z (by positivity))
    A w (fun j ↦ ballUpper (w j) z (16 * d * r))
      (fun j ↦ ballLower (w j) z (16 * d * r))
      (fun j ↦ ballUpper (w j) z r) (fun j ↦ ballLower (w j) z r) hw
      (by simpa only [hcenter, hrad] using hlo)
      (by simpa only [hcenter, hrad] using hhi) hout
      (by simpa only [hcenter, hrad] using hsource) hlevels hmax hmin hcoupled
  simpa only [familyOscillation, hrad, d] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_GeometricIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

theorem exists_oscillation_exponent {ρ θ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max ρ θ < ρ ^ α := by
  have hc : ContinuousAt (fun α : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_const_rpow hρ.ne'
  have he : ∀ᶠ α : ℝ in 𝓝 0, max ρ θ < ρ ^ α :=
    hc.eventually (lt_mem_nhds (by simpa only [Real.rpow_zero] using max_lt hρ1 hθ1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let α := min (r / 2) (1 / 2)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  refine ⟨α, hα, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem geometric_inhomogeneous_bound {ρ θ q B C : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hsize : θ * C + B ≤ C * q) (ω : ℕ → ℝ) (hstart : ω 0 ≤ C)
    (hstep : ∀ k, ω (k + 1) ≤ θ * ω k + B * ρ ^ k) :
    ∀ k, ω k ≤ C * q ^ k := by
  intro k
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      calc
        ω (k + 1) ≤ θ * ω k + B * ρ ^ k := hstep k
        _ ≤ θ * (C * q ^ k) + B * q ^ k := add_le_add
          (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρq k) hB)
        _ = (θ * C + B) * q ^ k := by ring
        _ ≤ (C * q) * q ^ k := mul_le_mul_of_nonneg_right hsize (pow_nonneg (hρ.trans hρq) k)
        _ = C * q ^ (k + 1) := by rw [pow_succ]; ring

theorem exists_geometric_radius {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, ρ ^ (k + 1) < r ∧ r ≤ ρ ^ k := by
  have ht : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hex : ∃ k : ℕ, ρ ^ k < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨k, ?_, ?_⟩
  · simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (by omega))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_HolderDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

/-- A monotone oscillation with a strict contraction and linear error has
a uniform positive Hölder exponent. -/
theorem holder_decay_of_oscillation_contraction {ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C > 0, ∀ ω : ℝ → ℝ, ω 1 ≤ A →
        (∀ r s, 0 < r → r ≤ s → s ≤ 1 → ω r ≤ ω s) →
        (∀ r, 0 < r → r ≤ 1 → ω (ρ * r) ≤ θ * ω r + B * r) →
        ∀ r, 0 < r → r ≤ 1 → ω r ≤ C * r ^ α := by
  obtain ⟨α, hα, hα1, hgap⟩ := exists_oscillation_exponent hρ hρ1 hθ1
  let q := ρ ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hρ _
  have hρq : ρ ≤ q := (le_max_left _ _).trans hgap.le
  have hθq : θ < q := (le_max_right _ _).trans_lt hgap
  refine ⟨α, hα, hα1, ?_⟩
  intro A B hA hB
  let D := A + B / (q - θ) + 1
  have hdiv : 0 ≤ B / (q - θ) := div_nonneg hB (sub_nonneg.mpr hθq.le)
  have hD : 0 < D := by dsimp [D] <;> linarith
  have hAD : A ≤ D := by dsimp [D] <;> linarith
  have hBD : B ≤ D * (q - θ) := (div_le_iff₀ (sub_pos.mpr hθq)).mp (by
    dsimp [D]
    linarith)
  have hsize : θ * D + B ≤ D * q := by nlinarith
  refine ⟨D / q, div_pos hD hq, ?_⟩
  intro ω hstart hmono hstep
  have hseq : ∀ k : ℕ, ω (ρ ^ k) ≤ D * q ^ k := by
    apply geometric_inhomogeneous_bound hρ.le hρq hθ hB hsize
      (fun k ↦ ω (ρ ^ k))
    · simpa using hstart.trans hAD
    · intro k
      have hs := hstep (ρ ^ k) (pow_pos hρ k) (pow_le_one₀ hρ.le hρ1.le)
      simpa only [pow_succ, mul_comm (ρ ^ k) ρ] using hs
  have hpowers (k : ℕ) : (ρ ^ k) ^ α = q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hρ.le k) hρ.le, ih, pow_succ]
  intro r hr hr1
  obtain ⟨k, hklo, hkhi⟩ := exists_geometric_radius hρ hρ1 hr hr1
  have hpow : q ^ k * q ≤ r ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hρ.le (k + 1)) hklo.le hα.le
    rwa [hpowers, pow_succ] at h
  calc
    ω r ≤ ω (ρ ^ k) := hmono r (ρ ^ k) hr hkhi (pow_le_one₀ hρ.le hρ1.le)
    _ ≤ D * q ^ k := hseq k
    _ ≤ D * (r ^ α / q) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hpow) hD.le
    _ = (D / q) * r ^ α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Evans_SystemHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

/-- Quantitative interior Hölder oscillation for a positively coupled finite
family of genuine elliptic subsolutions. All constants precede the solution. -/
theorem elliptic_system_holder_oscillation {lam L δ C F K V : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (z : EuclideanSpace ℝ ι)
        (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ closedBall z 1, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ closedBall z 1, ∀ v, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ j x, x ∈ ball z 1 → -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * dist x y) ≤ ∑ j, a j * (w j x - w j y)) →
      familyOscillation w z 1 ≤ V →
      ∀ r, 0 < r → r ≤ 1 → familyOscillation w z r ≤ B * r ^ α := by
  let d : ℝ := Fintype.card ι
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hd0 : 0 < d := by linarith
  let ρ := 1 / (16 * d)
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one (by positivity : 0 < 16 * d)).mpr
    linarith
  have hradius (r : ℝ) : 16 * (Fintype.card ι : ℝ) * (ρ * r) = r := by
    dsimp [ρ, d]
    field_simp
  obtain ⟨θ, hθ, hθ1, hstep⟩ := ball_oscillation_contraction (ι := ι) (J := J)
    hlam hL hδ hC (show 0 ≤ 32 * d * F by positivity)
  obtain ⟨α, hα, hα1, hhold⟩ := holder_decay_of_oscillation_contraction hρ hρ1 hθ.le hθ1
  obtain ⟨B, hB, hbound⟩ := hhold V (2 * ρ + K) hV (by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro z A w hw hlo hhi hsource hrel hstart
  apply hbound (familyOscillation w z) hstart
    (fun r s hr hrs _ ↦ familyOscillation_mono (fun j ↦ (hw j).continuous) z hr.le hrs)
  intro r hr hr1
  have hc : closedBall z r ⊆ closedBall z 1 := closedBall_subset_closedBall hr1
  have hb : ball z r ⊆ ball z 1 := ball_subset_ball hr1
  have hcoupled (x) (hx : x ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r)))
      (y) (hy : y ∈ closedBall z (16 * (Fintype.card ι : ℝ) * (ρ * r))) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -((32 * d * F) * (ρ * r)) ≤ ∑ j, a j * (w j x - w j y) := by
    rw [hradius] at hx hy
    obtain ⟨a, ha, hxy⟩ := hrel x (hc hx) y (hc hy)
    have hdist : dist x y ≤ 2 * r := by
      calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ ≤ r + r := add_le_add hx (by simpa only [mem_closedBall, dist_comm] using hy)
        _ = 2 * r := by ring
    have heq : (32 * d * F) * (ρ * r) = F * (2 * r) := by
      have he := hradius r
      change 16 * d * (ρ * r) = r at he
      nlinarith [congrArg (fun t : ℝ ↦ 2 * F * t) he]
    refine ⟨a, ha, ?_⟩
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hdist hF
    linarith
  have hs := hstep z (ρ * r) K (mul_pos hρ hr) hK A w hw
    (by simpa only [hradius] using fun x hx ↦ hlo x (hc hx))
    (by simpa only [hradius] using fun x hx ↦ hhi x (hc hx))
    (by simpa only [hradius] using fun j x hx ↦ hsource j x (hb hx)) hcoupled
  rw [hradius] at hs
  have herr : 2 * (ρ * r) + K * r ^ 2 ≤ (2 * ρ + K) * r := by
    have hpow : r ^ 2 ≤ r := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow hK
    nlinarith
  exact hs.trans (add_le_add le_rfl herr)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_FrameRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]

omit [FiniteDimensional ℝ E] in
theorem symmetric_quadratic_polarization (H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsSymmetric) (u v : E) :
    inner ℝ (u + v) (H (u + v)) - inner ℝ (u - v) (H (u - v)) =
      4 * inner ℝ u (H v) := by
  have hs : inner ℝ v (H u) = inner ℝ u (H v) :=
    (hH v u).symm.trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hs]
  ring

omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem norm_le_sum_abs_matrix (b : OrthonormalBasis I ℝ E) (H : E →L[ℝ] E) :
    ‖H‖ ≤ ∑ j, ∑ i, |inner ℝ (b i) (H (b j))| := by
  calc
    ‖H‖ = ‖∑ j, ∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := by
      conv_lhs => rw [operator_rankOne_double_basis b H]
    _ ≤ ∑ j, ‖∑ i, inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖inner ℝ (b i) (H (b j)) • rankOne ℝ (b i) (b j)‖ :=
      Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, norm_rankOne, b.norm_eq_one, mul_one]

omit [DecidableEq I] [FiniteDimensional ℝ E] in
/-- The same fixed directions used to decompose elliptic coefficients recover
the norm of every symmetric matrix. This is what upgrades directional Hölder
estimates to a full Hessian estimate. -/
theorem norm_le_signedFrame_quadratics (b : OrthonormalBasis I ℝ E)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ q, |inner ℝ (signedFrame b q) (H (signedFrame b q))| := by
  have hentry (i j : I) : |inner ℝ (b i) (H (b j))| ≤
      |inner ℝ (b i + b j) (H (b i + b j))| +
        |inner ℝ (b i - b j) (H (b i - b j))| := by
    have hp := symmetric_quadratic_polarization H hH (b i) (b j)
    have h₁ := neg_abs_le (inner ℝ (b i + b j) (H (b i + b j)))
    have h₂ := le_abs_self (inner ℝ (b i + b j) (H (b i + b j)))
    have h₃ := neg_abs_le (inner ℝ (b i - b j) (H (b i - b j)))
    have h₄ := le_abs_self (inner ℝ (b i - b j) (H (b i - b j)))
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (inner ℝ (b i + b j) (H (b i + b j))),
      abs_nonneg (inner ℝ (b i - b j) (H (b i - b j)))]
  have hsum := (norm_le_sum_abs_matrix b H).trans
    (Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun i _ ↦ hentry i j)))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, signedFrame]
  simp only [Finset.sum_add_distrib] at hsum
  have hbase : 0 ≤ ∑ i, |inner ℝ (b i) (H (b i))| :=
    Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  linarith

omit [DecidableEq I] [FiniteDimensional ℝ E] in
theorem norm_le_familyFrame_quadratics
    (bs : Finset (OrthonormalBasis I ℝ E)) (hbs : bs.Nonempty)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    ‖H‖ ≤ ∑ j : {b // b ∈ bs} × SignedFrameIndex I,
      |inner ℝ (signedFrame j.1.val j.2) (H (signedFrame j.1.val j.2))| := by
  classical
  obtain ⟨b, hb⟩ := hbs
  have hs := Finset.single_le_sum
    (s := (Finset.univ : Finset {b // b ∈ bs}))
    (f := fun b ↦ ∑ q, |inner ℝ (signedFrame b.val q) (H (signedFrame b.val q))|)
    (fun b _ ↦ Finset.sum_nonneg (fun q _ ↦ abs_nonneg _))
    (Finset.mem_univ (⟨b, hb⟩ : {b // b ∈ bs}))
  exact (norm_le_signedFrame_quadratics b H hH).trans (by
    simpa only [Fintype.sum_prod_type] using hs)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_InteriorHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

/-- Interior Evans–Krylov estimate for the actual quaternionic equation.
The hypotheses on the density are bounds for its first and second logarithmic
derivatives; the solution hypotheses are the previously proved C² and uniform
ellipticity bounds. No regularity theorem is supplied as an assumption. -/
theorem log_equation_interior_holder {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z 1, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z 1, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z 1, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z 1, ‖fderiv ℝ (gradient ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z 1, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ 1 → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y‖ ≤ B * r ^ α := by
  classical
  let E := CoordinateSpace (n + 1) 4
  let I := Fin (Module.finrank ℝ E)
  let : Nonempty I := ⟨⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩⟩
  obtain ⟨bs, hbs, δ, C, hδ, hC, hdecomp⟩ :=
    OAI.Analysis.PDE.Elliptic.uniform_signed_frame_decomposition (E := E) hlam hL
  obtain ⟨b₀, hb₀⟩ := hbs
  let : Nonempty {b // b ∈ bs} := ⟨⟨b₀, hb₀⟩⟩
  let J := {b // b ∈ bs} × OAI.Analysis.PDE.Elliptic.SignedFrameIndex I
  let v : J → E := fun j ↦ OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2
  let D : ℝ := 1 + ∑ j, ‖v j‖ ^ 2
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hvD (j : J) : ‖v j‖ ^ 2 ≤ D := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (f := fun i ↦ ‖v i‖ ^ 2) (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
    dsimp [D]
    linarith
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  have hd : 0 < d := by dsimp [d] <;> positivity
  let K := L₂ * D / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have hKscale : 2 * K * lam * d = L₂ * D := by
    dsimp [K]
    field_simp
  obtain ⟨α, B, hα, hα1, hB, hholder⟩ := OAI.Analysis.PDE.Elliptic.elliptic_system_holder_oscillation
    (ι := Fin (n + 1) × Fin 4) (J := J) hlam (hlam.trans_le hL) hδ hC hL₁ hK
    (show 0 ≤ 2 * (V * D) * (Fintype.card J : ℝ) by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let A : E → E →L[ℝ] E := fun x ↦ logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let w : J → E → ℝ := fun j ↦ directionalDerivative (directionalDerivative ψ (v j)) (v j)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw (j : J) : ContDiff ℝ 2 (w j) := by
    have hv3 : ContDiff ℝ 3 (directionalDerivative ψ (v j)) :=
      contDiff_directionalDerivative hψ (by norm_num) (v j)
    exact contDiff_directionalDerivative hv3 (by norm_num) (v j)
  have hwval (j : J) (x : E) : w j x = inner ℝ (v j) (fderiv ℝ (gradient ψ) x (v j)) := by
    rw [show w j x = directionalDerivative (directionalDerivative ψ (v j)) (v j) x from rfl,
      directionalDerivative_twice hψ₂]
    exact (OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hψ₂ x (v j) (v j)).symm.trans (real_inner_comm _ _)
  have hlow (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      lam * ‖u‖ ^ 2 ≤ inner ℝ u (A x u) := by
    rw [show A x = logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).1
  have hupp (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      inner ℝ u (A x u) ≤ L * ‖u‖ ^ 2 := by
    rw [show A x = logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).2
  have hsource (j : J) (x : E) (hx : x ∈ ball z 1) :
      -(2 * K * lam * Fintype.card (Fin (n + 1) × Fin 4)) ≤ OAI.Analysis.PDE.Elliptic.ellipticTrace A (w j) x := by
    have hpde := log_equation_second_directional_ge hψ isOpen_ball
      (fun x hx ↦ hpos x (ball_subset_closedBall hx))
      (fun x hx ↦ heq x (ball_subset_closedBall hx)) (v j) hx
    have hl := hlog₂ x hx (v j)
    have hm := mul_le_mul_of_nonneg_left (hvD j) hL₂
    change -(2 * K * lam * d) ≤ _
    rw [hKscale]
    exact (by linarith : -(L₂ * D) ≤
      deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v j)))) 0).trans hpde
  have hcoupled (x : E) (hx : x ∈ closedBall z 1) (y : E) (hy : y ∈ closedBall z 1) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(L₁ * dist x y) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨c, hc, hrep⟩ := hdecomp (A y)
      (logRealOperator_isSymmetric _) (hlow y hy) (hupp y hy)
    let a : J → ℝ := fun j ↦ c j.1 j.2
    have hr : logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
        ∑ j, a j • rankOne ℝ (v j) (v j) := by
      change logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
        ∑ j : {b // b ∈ bs} × OAI.Analysis.PDE.Elliptic.SignedFrameIndex I,
          c j.1 j.2 • rankOne ℝ (OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2) (OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2)
      simpa only [A, Fintype.sum_prod_type] using hrep
    have hxy := log_equation_weighted_difference hψ₂ x y (hpos x hx) (hpos y hy)
      (heq x hx) (heq y hy) v a hr
    exact ⟨a, fun j ↦ hc j.1 j.2, (abs_le.mp (hlog x hx y hy)).1.trans hxy⟩
  have hwbound (j : J) (x : E) (hx : x ∈ closedBall z 1) : |w j x| ≤ V * D := by
    rw [hwval]
    have hvnorm := (fderiv ℝ (gradient ψ) x).le_opNorm (v j)
    have hvx := hnorm x hx
    calc
      _ ≤ ‖v j‖ * ‖fderiv ℝ (gradient ψ) x (v j)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v j‖ * (V * ‖v j‖) := mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_right hvx (norm_nonneg _))) (norm_nonneg _)
      _ = V * ‖v j‖ ^ 2 := by ring
      _ ≤ V * D := mul_le_mul_of_nonneg_left (hvD j) hV
  have hstart := OAI.Analysis.PDE.Elliptic.familyOscillation_le_of_abs_le (fun j ↦ (hw j).continuous) z
    (by norm_num : (0 : ℝ) ≤ 1) hwbound
  have hosc := hholder z A w hw hlow hupp hsource hcoupled hstart
  intro r hr hr1 x hx y hy
  let H := fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y
  have hH : H.toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) u) v =
      inner ℝ u ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) v)
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    exact congrArg₂ (fun a b : ℝ ↦ a - b)
      (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ₂ x u v) (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ₂ y u v)
  have hrecovery := OAI.Analysis.PDE.Elliptic.norm_le_familyFrame_quadratics bs ⟨b₀, hb₀⟩ H hH
  have hsum : (∑ j : J, |inner ℝ (v j) (H (v j))|) ≤ OAI.Analysis.PDE.Elliptic.familyOscillation w z r := by
    apply Finset.sum_le_sum
    intro j _
    have he : inner ℝ (v j) (H (v j)) = w j x - w j y := by
      simp only [H, sub_apply, inner_sub_right, hwval]
    rw [he]
    exact OAI.Analysis.PDE.Elliptic.abs_sub_le_ball_oscillation (hw j).continuous hx hy
  exact hrecovery.trans (hsum.trans (hosc r hr hr1))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

/-- The derivative of a function vanishing on a regular level set kills every
tangent vector. The tangent parametrization is supplied by the implicit
function theorem, rather than assumed. -/
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval

theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv

/-- On the tangent space of a regular zero boundary, the real Hessians obey
the same proportionality as the gradients. No boundary chart is an input. -/
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)

end OAI.Analysis.PDE.Dirichlet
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RescalePotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiff_rescalePotential {f : E → ℝ} {k : WithTop ENat}
    (hf : ContDiff ℝ k f) (z : E) (R : ℝ) :
    ContDiff ℝ k (rescalePotential f z R) :=
  (hf.comp ((OAI.Analysis.PDE.Elliptic.rescalePoint_contDiff z R).of_le le_top)).const_smul _

theorem fderiv_gradient_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ c • f y)) x = c • fderiv ℝ (gradient f) x := by
  have hg : gradient (fun y ↦ c • f y) = fun y ↦ c • gradient f y := by
    funext y
    have hd : fderiv ℝ (fun y ↦ c • f y) y = c • fderiv ℝ f y :=
      (((hf.differentiable (by norm_num)) y).hasFDerivAt.const_smul c).fderiv
    change (toDual ℝ E).symm (fderiv ℝ (fun y ↦ c • f y) y) =
      c • (toDual ℝ E).symm (fderiv ℝ f y)
    rw [hd, map_smul]
  rw [hg]
  exact ((OAI.Analysis.PDE.Elliptic.differentiable_gradient hf x).hasFDerivAt.const_smul c).fderiv

theorem fderiv_gradient_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (gradient (rescalePotential f z R)) x =
      fderiv ℝ (gradient f) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  unfold rescalePotential
  have hcomp : ContDiff ℝ 2 (fun y ↦ f (OAI.Analysis.PDE.Elliptic.rescalePoint z R y)) :=
    hf.comp ((OAI.Analysis.PDE.Elliptic.rescalePoint_contDiff z R).of_le le_top)
  rw [fderiv_gradient_smul hcomp,
    OAI.Analysis.PDE.Elliptic.fderiv_gradient_rescalePoint hf, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hR), one_smul]

theorem second_fderiv_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (rescalePotential f z R)) x =
      fderiv ℝ (fderiv ℝ f) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  ext u v
  rw [← OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient (contDiff_rescalePotential hf z R),
    fderiv_gradient_rescalePotential hf z hR, OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf]

theorem quaternionHessian_rescalePotential {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : CoordinateSpace n s) {R : ℝ} (hR : R ≠ 0) (x : CoordinateSpace n s) :
    quaternionHessian e (rescalePotential f z R) x =
      quaternionHessian e f (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  unfold quaternionHessian realHessian
  rw [second_fderiv_rescalePotential hf z hR]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Uniform_Interior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

/-- The rescaled interior constants are uniform in the center and in every
solution and density satisfying the displayed quantitative data bounds. -/
theorem log_equation_uniform_interior_ball {n : ℕ} {lam L L₁ L₂ V R : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hV : 0 ≤ V) (hR : 0 < R) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B * r ^ α := by
  let E := CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := log_equation_interior_holder (n := n)
    hlam hL (mul_nonneg hR.le hL₁) (mul_nonneg (sq_nonneg R) hL₂) hV
  refine ⟨α, C / R ^ α, hα, hα1, div_pos hC (Real.rpow_pos_of_pos hR α), ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (OAI.Analysis.PDE.Elliptic.rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, OAI.Analysis.PDE.Elliptic.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, OAI.Analysis.PDE.Elliptic.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ₀ x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) :=
    quaternionHessian_rescalePotential OAI.Analysis.Calculus.Quaternion.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) :=
    second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) (OAI.Analysis.PDE.Elliptic.rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, OAI.Analysis.PDE.Elliptic.rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : OAI.Analysis.PDE.Elliptic.rescalePoint z R (x + t • v) =
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x + t • (R • v) := by
    simp only [OAI.Analysis.PDE.Elliptic.rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans_eq (by ring))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (OAI.Analysis.PDE.Elliptic.rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (OAI.Analysis.PDE.Elliptic.rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      convert h using 1 ; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] <;> ring)
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    OAI.Analysis.PDE.Elliptic.rescalePoint_inverse z x hR.ne', OAI.Analysis.PDE.Elliptic.rescalePoint_inverse z y hR.ne',
    Real.div_rpow hr.le hR.le] at h
  exact h.trans_eq (by ring)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Flattening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine boundary-flattening chart obtained from the inverse function
theorem.  Its differential at the base point is the identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

/-- Near every regular level point there is a C³ inverse chart taking the
linear half-space exactly to the original sublevel domain. -/
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C] <;> linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩

end OAI.Analysis.PDE.Elliptic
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

theorem abs_trace_le_finrank_norm (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (T (b i))| ≤ ∑ i, |inner ℝ (b i) (T (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_real_inner_le_norm (b i) (T (b i))
      rw [b.orthonormal.norm_eq_one i, one_mul] at hh
      exact hh.trans (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using T.le_opNorm (b i))
    _ = _ := by simp []

theorem ellipticTrace_linear_comp_bound (A : E → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    {g : E → E} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    |ellipticTrace A (fun y => L (g y)) x| ≤
      Module.finrank ℝ E * ‖A x‖ * ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  unfold ellipticTrace
  have htrace := abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient (fun y => L (g y))) x))
  have hnorm := ((A x).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hessian_linear_comp_norm L hg) (norm_nonneg _))
  have hh := htrace.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  simpa only [mul_assoc] using hh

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

theorem ellipticTrace_inverse_pullback_bound (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    |ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y| ≤
    |ellipticTrace A u (F y)| +
      Module.finrank ℝ E * ‖pullbackEllipticOperator (fderiv ℝ P (F y)) (A (F y))‖ *
        ‖fderiv ℝ u (F y)‖ * ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [ellipticTrace_inverse_pullback A hP hF hu hinv]
  exact (abs_add_le _ _).trans (add_le_add_right (ellipticTrace_linear_comp_bound _ _ hF) _)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Compact-domain comparison for the actual real elliptic trace operator,
used below for quantitative boundary barriers. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ellipticTrace_nonpos_of_localMax
    (A : E → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E}
    (hmax : IsLocalMax f x) (hA : ∀ v : E, 0 ≤ inner ℝ v (A x v)) :
    ellipticTrace A f x ≤ 0 := by
  have hH : (-fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
    constructor
    · intro v w
      change inner ℝ (-(fderiv ℝ (gradient f) x v)) w = inner ℝ v (-(fderiv ℝ (gradient f) x w))
      rw [inner_neg_left, inner_neg_right]
      exact congrArg (fun t : ℝ => -t) (fderiv_gradient_isSymmetric hf x v w)
    · intro v
      change 0 ≤ inner ℝ (-(fderiv ℝ (gradient f) x v)) v
      rw [inner_neg_left, inner_fderiv_gradient hf]
      exact neg_nonneg.mpr (OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax hf hmax v)
  have ht := trace_comp_lower_of_positive (A x) (-fderiv ℝ (gradient f) x) hH
    (lam := 0) (fun v => by simpa using hA v)
  simpa only [zero_mul, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg, neg_nonneg, ellipticTrace] using ht

theorem ellipticTrace_strict_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (hL : ∀ x ∈ interior K, 0 < ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · exact False.elim ((not_lt_of_ge (ellipticTrace_nonpos_of_localMax A hf
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)) (hA y hyi))) (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)

theorem ellipticTrace_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b := fun y : E => ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hbL (y : E) : ellipticTrace A b y = 2 * LinearMap.trace ℝ E (A y).toLinearMap := by
    simpa only [sub_zero] using ellipticTrace_norm_sq_sub A (0 : E) y
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply ellipticTrace_strict_maximum A hK (hf.add (hb.const_smul ε)) hA _ _ x hx
    · intro y hy
      rw [ellipticTrace_add_smul A hf hb, hbL]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (mul_pos (by norm_num) (htrace y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ => f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ => f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  exact sub_nonpos.mp (le_of_tendsto ht he)

theorem ellipticTrace_comparison
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, ellipticTrace A g x ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hh := ellipticTrace_maximum A hK (hf.add (hg.const_smul (-1 : ℝ)))
    (M := 0) hA htrace (fun x hx => ?_) (fun x hx hxi => ?_)
  · intro x hx
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hh x hx
  · rw [ellipticTrace_add_smul A hf hg]
    linarith [hL x hx]
  · simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_GaussianHopf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative Hopf barrier with an explicit bounded-forcing correction.
This is a real elliptic comparison argument, valid for variable coefficients. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_contDiff (a R l k : ℝ) : ContDiff ℝ 2 (hopfBarrier (E := E) a R l k) :=
  ((gaussianBarrier_contDiff a R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).const_smul (-l) |>.add
    (((quadraticBarrier_contDiff 0 R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).const_smul (-k))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_zero (a R l k : ℝ) {x : E} (hx : ‖x‖ = R) :
    hopfBarrier a R l k x = 0 := by
  simp [hopfBarrier, gaussianBarrier_zero a R hx, quadraticBarrier, hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_le_level {a R l k : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) {x : E} (hx : ‖x‖ ≤ R) : hopfBarrier a R l k x ≤ l := by
  have hg := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha R x) hl
  have hq := mul_nonneg hk (quadraticBarrier_nonneg hR
    (show x ∈ Metric.closedBall (0 : E) R by simpa using hx))
  dsimp only [hopfBarrier, smul_eq_mul]
  linarith

theorem ellipticTrace_hopfBarrier (A : E → E →L[ℝ] E) (a R l k : ℝ) (x : E) :
    ellipticTrace A (hopfBarrier a R l k) x =
      -l * ellipticTrace A (gaussianBarrier a R) x +
        2 * k * LinearMap.trace ℝ E (A x).toLinearMap := by
  unfold hopfBarrier
  rw [ellipticTrace_add_smul A
    (((gaussianBarrier_contDiff a R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).const_smul (-l))
    ((quadraticBarrier_contDiff 0 R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ellipticTrace_smul A ((gaussianBarrier_contDiff a R).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    ellipticTrace_quadraticBarrier]
  ring

theorem hopfBarrier_subsolution (A : E → E →L[ℝ] E)
    {a R l k lam L r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    2 * k * lam * Module.finrank ℝ E ≤ ellipticTrace A (hopfBarrier a R l k) x := by
  rw [ellipticTrace_hopfBarrier]
  have hg := ellipticTrace_gaussianBarrier_nonpos A R ha hlam hscale x hx hlo hhi
  have ht := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hlo)
    (show 0 ≤ 2 * k by positivity)
  have hp : 0 ≤ -l * ellipticTrace A (gaussianBarrier a R) x := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hl) hg
  nlinarith only [ht, hp]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_gap_lower {a R l k : ℝ} (hl : 0 ≤ l) (x : E) :
    (l * a * Real.exp (-a * R ^ 2) - k) * (R ^ 2 - ‖x‖ ^ 2) ≤ hopfBarrier a R l k x := by
  have he : Real.exp (-a * ‖x‖ ^ 2) =
      Real.exp (-a * R ^ 2) * Real.exp (a * (R ^ 2 - ‖x‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (R ^ 2 - ‖x‖ ^ 2)))
    (Real.exp_pos (-a * R ^ 2)).le
  rw [← he] at hh
  have hlh := mul_le_mul_of_nonneg_left hh hl
  dsimp only [hopfBarrier, gaussianBarrier, radialGaussian, quadraticBarrier, smul_eq_mul]
  simp only [sub_zero]
  nlinarith only [hlh]

omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_normal_lower {a R l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (v : E) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * t ≤
      hopfBarrier a R l k ((t - R) • v) := by
  have hn : ‖(t - R) • v‖ ^ 2 = (R - t) ^ 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg := hopfBarrier_gap_lower (a := a) (R := R) (k := k) hl ((t - R) • v)
  rw [hn] at hg
  have hc : 0 ≤ l * a * Real.exp (-a * R ^ 2) := by positivity
  have hgaplo : R * t ≤ R ^ 2 - (R - t) ^ 2 := by nlinarith
  have hgaphi : R ^ 2 - (R - t) ^ 2 ≤ 2 * R * t := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hgaplo hc
  have hq := mul_le_mul_of_nonneg_left hgaphi hk
  nlinarith only [hg, hp, hq]

theorem gaussian_hopf_annulus [Nontrivial E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hlo : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x, r ≤ ‖x‖ → ‖x‖ < R → ellipticTrace A u x ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ x, ‖x‖ = r → l ≤ u x) (houter : ∀ x, ‖x‖ = R → 0 ≤ u x) :
    ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → hopfBarrier a R l k x ≤ u x := by
  let K : Set E := {x | r ≤ ‖x‖} ∩ Metric.closedBall 0 R
  have hK : IsCompact K := by
    simpa only [K, inter_comm] using (isCompact_closedBall (0 : E) R).inter_right
      (isClosed_le (f := fun _ : E => r) continuous_const continuous_norm)
  have hmem (x : E) : x ∈ K ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by simp [K]
  have hi (x : E) (hx : x ∈ interior K) : ‖x‖ < R := by
    have hiBall : x ∈ interior (Metric.closedBall (0 : E) R) :=
      interior_mono (show K ⊆ Metric.closedBall 0 R from inter_subset_right) hx
    simpa only [interior_closedBall', Metric.mem_ball, dist_zero_right] using hiBall
  have hcompare := ellipticTrace_comparison A hK (hopfBarrier_contDiff a R l k) hu
    (fun x hx v => (mul_nonneg hlam.le (sq_nonneg ‖v‖)).trans
      (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2 v))
    (fun x hx => (mul_pos hlam (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))).trans_le
      (trace_ge_of_quadratic_lower (A x)
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx => (hLu x ((hmem x).mp (interior_subset hx)).1 (hi x hx)).trans
      (hopfBarrier_subsolution A ha hl hk hlam.le hscale x
        (by nlinarith [(hmem x).mp (interior_subset hx)])
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)
        (hhi x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx hxi => ?_)
  · intro x hrx hxR
    exact hcompare x ((hmem x).mpr ⟨hrx, hxR⟩)
  · have hx' := (hmem x).mp hx
    by_cases hxr : ‖x‖ = r
    · exact (hopfBarrier_le_level ha (hr.trans hrR.le) hl hk hx'.2).trans (hinner x hxr)
    by_cases hxR : ‖x‖ = R
    · rw [hopfBarrier_zero a R l k hxR]
      exact houter x hxR
    apply False.elim ∘ hxi
    have hU : IsOpen {y : E | r < ‖y‖ ∧ ‖y‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds
      (show r < ‖x‖ ∧ ‖x‖ < R from ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxr), lt_of_le_of_ne hx'.2 hxR⟩))
    intro y hy
    exact (hmem y).mpr ⟨hy.1.le, hy.2.le⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfBall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Propagation of a positive interior lower bound to the flat boundary.
The translated annuli and their containment are proved explicitly. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem norm_tangential_part_le (v x : E) (hv : ‖v‖ = 1) :
    ‖x - (inner ℝ v x) • v‖ ≤ ‖x‖ := by
  have he : ‖x - (inner ℝ v x) • v‖ ^ 2 = ‖x‖ ^ 2 - (inner ℝ v x) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm x v]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (x - (inner ℝ v x) • v), sq_nonneg (inner ℝ v x)]

theorem half_ball_hopf_lower
    (v : E) (hv : ‖v‖ = 1) (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRsmall : R ≤ 1 / 4)
    (hr : 0 < r) (hrsmall : r ≤ R / 4) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hpos : ∀ y ∈ closedHalfBall v, 0 ≤ u y)
    (hlo : ∀ y ∈ closedHalfBall v, ∀ w : E, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A y w))
    (hhi : ∀ y ∈ closedHalfBall v, ∀ w : E, inner ℝ w (A y w) ≤ L * ‖w‖ ^ 2)
    (hLu : ∀ y ∈ openHalfBall v, ellipticTrace A u y ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ y ∈ Metric.closedBall (R • v) (2 * r), l ≤ u y) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * inner ℝ v x ≤ u x := by
  intro x hxr ht
  let t := inner ℝ v x
  let w := x - t • v
  let z := w + R • v
  have ht_norm : t ≤ ‖x‖ := by
    simpa only [hv, one_mul] using real_inner_le_norm v x
  have ht_le : t ≤ r := ht_norm.trans hxr
  have hw : ‖w‖ ≤ r := (norm_tangential_part_le v x hv).trans hxr
  have hwv : inner ℝ v w = 0 := by simp [w, t, inner_sub_right, real_inner_smul_right,
    hv]
  have hzv : inner ℝ v z = R := by simp [z, inner_add_right, hwv, real_inner_smul_right,
    hv]
  have hznorm : ‖z‖ ≤ r + R := by
    exact (norm_add_le w (R • v)).trans (add_le_add hw (by simp [norm_smul, hv, abs_of_pos hR]))
  have hheight (y : E) : -‖y‖ ≤ inner ℝ v y := by
    have hh := abs_real_inner_le_norm v y
    rw [hv, one_mul, abs_le] at hh
    exact hh.1
  have hclosed (y : E) (hy : ‖y‖ ≤ R) : z + y ∈ closedHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hopen (y : E) (hy : ‖y‖ < R) : z + y ∈ openHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy.le)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hutrans : ContDiff ℝ 2 (fun y => u (z + y)) :=
    hu.comp (contDiff_const.add contDiff_id)
  have htrace (y : E) : ellipticTrace (fun q => A (z + q)) (fun q => u (z + q)) y =
      ellipticTrace A u (z + y) := by
    simpa only [rescalePoint, one_smul, one_pow, one_mul] using ellipticTrace_rescalePoint A hu z 1 y
  have hcomp := gaussian_hopf_annulus (fun y => A (z + y)) hutrans ha hr.le
    (by linarith : r < R) hl hk hlam hscale
    (fun y _ hy => hlo (z + y) (hclosed y hy))
    (fun y _ hy => hhi (z + y) (hclosed y hy))
    (fun y _ hy => by rw [htrace]; exact hLu (z + y) (hopen y hy))
    (fun y hy => hinner (z + y) (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : z + y - R • v = w + y := by dsimp [z]; module
      rw [he]
      exact (norm_add_le w y).trans (by linarith)))
    (fun y hy => hpos (z + y) (hclosed y hy.le))
  have hynorm : ‖(t - R) • v‖ = R - t := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - R ≤ 0)]
    ring
  have hylo : r ≤ ‖(t - R) • v‖ := by rw [hynorm]; linarith
  have hyhi : ‖(t - R) • v‖ ≤ R := by rw [hynorm]; linarith
  have hux := hcomp ((t - R) • v) hylo hyhi
  have he : z + (t - R) • v = x := by dsimp [z, w]; module
  rw [he] at hux
  exact (hopfBarrier_normal_lower ha hl hk v hv ht (by linarith : t ≤ R)).trans hux

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HarnackPair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative two-function alternative for boundary slope iteration,
deduced from the proved weak Harnack estimate, not assumed Harnack data. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal

theorem weak_harnack_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : Box ι) (R K s : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (v : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (v j)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ v j x) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace (A j) (v j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ euclideanBox B, s ≤ v 0 x + v 1 x) →
      ∃ j : Fin 2, ∀ x ∈ euclideanBox B,
        c * s - K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 ≤ v j x := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  obtain ⟨J, hJ, hj⟩ := finite_rpow_moments_common_point
    (X := EuclideanSpace ℝ ι) (I := Fin 2) hp hH
  let c := 1 / (4 * J)
  have hc : 0 < c := by dsimp [c] <;> positivity
  refine ⟨c, hc, ?_⟩
  intro B R K s hR hK hB A v hv hnonneg hlo hhi hLu hsum
  let D := 8 * (Fintype.card ι : ℝ) * R
  let t := c * s - K * D ^ 2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  by_cases ht : t ≤ 0
  · exact ⟨0, fun x hx => ht.trans (hnonneg 0 x (hQ hx))⟩
  have htpos : 0 < t := lt_of_not_ge ht
  have hcs : 0 < c * s := by
    have he : 0 ≤ K * D ^ 2 := mul_nonneg hK (sq_nonneg _)
    dsimp only [t] at htpos
    linarith
  have hs : 0 < s := (mul_pos_iff_of_pos_left hc).mp hcs
  by_contra! hn
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hmoment (j : Fin 2) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (c * s) ^ p) * volume (euclideanBox B) := by
    obtain ⟨x, hx, hvx⟩ := hn j
    have h := hh B R t K hR htpos hK hB (A j) (v j) (hv j)
      (hnonneg j) (hlo j) (hhi j) (hLu j) ⟨x, hx, hvx.le⟩
    have he : t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 = c * s := by dsimp [t, D] <;> ring
    simpa only [he] using h
  obtain ⟨x, hx, hpoint⟩ := hj volume (euclideanBox B) (measurableSet_euclideanBox B)
    hQ0 hQfin (c * s) hcs v (fun j => (hv j).continuous.measurable)
    (fun j x hx => hnonneg j x (hQ hx)) hmoment
  have hzero := hpoint 0
  have hone := hpoint 1
  have he : J * (c * s) = s / 4 := by dsimp [c]; field_simp
  rw [he] at hzero hone
  linarith [hsum x hx]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfBallPair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative boundary alternative obtained from actual weak Harnack
and actual annular barriers.  The constants precede the operators/functions. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace BoxIntegral

theorem half_ball_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r q C : ℝ, 0 < r ∧ r < 1 ∧ 0 < q ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K s : ℝ), 0 ≤ K → 0 ≤ s →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (u j)) →
      (∀ j, ∀ x ∈ closedHalfBall v, 0 ≤ u j x) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ openHalfBall v,
        ellipticTrace (A j) (u j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ closedHalfBall v, s * inner ℝ v x ≤ u 0 x + u 1 x) →
      ∃ j : Fin 2, ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        (q * s - C * K) * inner ℝ v x ≤ u j x := by
  classical
  obtain ⟨c, hc, hpair⟩ := weak_harnack_pair_lower (ι := ι) hlam hL
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let r : ℝ := 1 / (1024 * (d + 1))
  have hr : 0 < r := by dsimp [r] <;> positivity
  have hre : 1024 * (d + 1) * r = 1 := by dsimp [r]; field_simp
  have hrsmall : r ≤ 1 / 1024 := by nlinarith [mul_pos hd hr]
  let H := 32 * d * r
  have hH : 0 < H := by dsimp [H] <;> positivity
  have hHsmall : H ≤ 1 / 8 := by dsimp [H] <;> nlinarith
  let a := L * d / (lam * r ^ 2)
  have ha : 0 < a := by dsimp [a] <;> positivity
  have hae : a * (lam * r ^ 2) = L * d := div_mul_cancel₀ _ (by positivity)
  let P := a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2)
  have hP : 0 < P := by dsimp [P] <;> positivity
  let q := c / 8 * P
  let C := H ^ 2 * P + 1 / 2
  refine ⟨r, q, C, hr, by linarith, by dsimp [q] <;> positivity,
    by dsimp [C] <;> positivity, ?_⟩
  intro v hv K s hK hs A u hu hpos hlo hhi hLu hsum
  let z := (1 / 4 : ℝ) • v
  let B := centeredCube z (4 * r) (by positivity)
  have hz : ‖z‖ = 1 / 4 := by simp [z, norm_smul, hv]
  have hzv : inner ℝ v z = 1 / 4 := by simp [z, real_inner_smul_right, hv]
  have hcenter : cubeCenter B = z := centeredCube_center z (by positivity)
  have hheight (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      1 / 8 ≤ inner ℝ v x := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hinner := abs_real_inner_le_norm v (x - z)
    rw [hv, one_mul, inner_sub_right, hzv, abs_le] at hinner
    linarith [hinner.1]
  have hnorm (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) : ‖x‖ < 1 := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      x ∈ closedHalfBall v := ⟨(hnorm x hx).le, (by linarith [hheight x hx])⟩
  have hopen (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.ball z H) :
      x ∈ openHalfBall v :=
    ⟨hnorm x (Metric.ball_subset_closedBall hx), by linarith [hheight x (Metric.ball_subset_closedBall hx)]⟩
  have hrad : 8 * (Fintype.card ι : ℝ) * (4 * r) = H := by dsimp [H, d] <;> ring
  have hQ : euclideanBox B ⊆ Metric.closedBall z H := by
    have hh := euclideanBox_subset_closedBall B (by positivity : (0 : ℝ) ≤ 4 * r)
      (centeredCube_width z (by positivity))
    rw [hcenter] at hh
    apply hh.trans
    apply Metric.closedBall_subset_closedBall
    dsimp [H, d]
    nlinarith [mul_pos hd hr]
  obtain ⟨j, hj⟩ := hpair B (4 * r) K (s / 8) (by positivity) hK
    (centeredCube_width z (by positivity)) A u hu
    (fun j x hx => hpos j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hlo j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hhi j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hLu j x (hopen x (by simpa only [hcenter, hrad] using hx)))
    (fun x hx => (by
      have hh := mul_le_mul_of_nonneg_left (hheight x (hQ hx)) hs
      exact (by nlinarith : s / 8 ≤ s * inner ℝ v x).trans (hsum x (hclosed x (hQ hx)))))
  let l := max (c * (s / 8) - K * H ^ 2) 0
  have hl : 0 ≤ l := le_max_right _ _
  have hinner : ∀ x ∈ Metric.closedBall z (2 * r), l ≤ u j x := by
    intro x hx
    have hxQ : x ∈ euclideanBox B := by
      have hh := closedBall_subset_centeredCube z (by positivity : (0 : ℝ) < 2 * r) hx
      convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (simp only [B]; congr 2 ; ring)
    apply max_le
    · simpa only [hrad] using hj x hxQ
    · exact hpos j x (hclosed x (hQ hxQ))
  have hhopf := half_ball_hopf_lower v hv (A j) (hu j) ha.le
    (by norm_num : (0 : ℝ) < 1 / 4) (le_refl _) hr (by linarith)
    hl hK hlam (by simpa only [finrank_euclideanSpace] using (by nlinarith [hae] : L * d ≤ 2 * a * lam * r ^ 2))
    (hpos j) (hlo j) (hhi j)
    (by simpa only [finrank_euclideanSpace] using hLu j) hinner
  refine ⟨j, ?_⟩
  intro x hx ht
  have hcoeff : q * s - C * K ≤ l * a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2) - 2 * K * (1 / 4) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left (c * (s / 8) - K * H ^ 2) 0) hP.le
    dsimp only [q, C, l, P] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff ht).trans (hhopf x hx ht)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Slope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict boundary slope-interval contraction for an actual linear elliptic
equation with bounded forcing.  No Harnack or barrier estimate is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

section LinearHeight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem gradient_linear_height (v : E) : gradient (fun x => inner ℝ v x) = fun _ => v := by
  funext x
  change (toDual ℝ E).symm (fderiv ℝ (toDual ℝ E v) x) = v
  rw [(toDual ℝ E v).fderiv]
  exact (toDual ℝ E).symm_apply_apply v

theorem ellipticTrace_linear_height (A : E → E →L[ℝ] E) (v x : E) :
    ellipticTrace A (fun y => inner ℝ v y) x = 0 := by
  unfold ellipticTrace
  rw [gradient_linear_height]
  simp

theorem ellipticTrace_sub_linear_height (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => u y - m * inner ℝ v y) x = ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have he : (fun y => u y - m * inner ℝ v y) = fun y => u y + (-m) • inner ℝ v y := by
    funext y; simp [sub_eq_add_neg]
  rw [he, ellipticTrace_add_smul A hu hh, ellipticTrace_linear_height]
  ring

theorem ellipticTrace_linear_height_sub (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => m * inner ℝ v y - u y) x = -ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have hn : ContDiff ℝ 2 (fun y => (0 : ℝ) - u y) := contDiff_const.sub hu
  have he : (fun y => m * inner ℝ v y - u y) = fun y => (0 - u y) + m • inner ℝ v y := by
    funext y; simp only [smul_eq_mul] <;> ring
  rw [he, ellipticTrace_add_smul A hn hh, ellipticTrace_linear_height,
    ellipticTrace_const_sub A hu]
  ring
end LinearHeight

theorem boundary_slope_contraction
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r θ C : ℝ, 0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K m M : ℝ), 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K ∧
        ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  classical
  obtain ⟨r, q, C, hr, hr1, hq, hC, hpair⟩ := half_ball_pair_lower (ι := ι) hlam hL
  let θ := min q (1 / 2)
  have ht : 0 < θ := lt_min hq (by norm_num)
  have htq : θ ≤ q := min_le_left _ _
  have ht1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r, θ, C, hr, hr1, ht, ht1, hC, ?_⟩
  intro v hv K m M hK hmM A u hu hbound hlo hhi hLu
  let w : Fin 2 → EuclideanSpace ℝ ι → ℝ :=
    ![fun x => u x - m * inner ℝ v x, fun x => M * inner ℝ v x - u x]
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ (EuclideanSpace ℝ ι) v).contDiff
  have hw (j : Fin 2) : ContDiff ℝ 2 (w j) := by
    fin_cases j
    · exact hu.sub (contDiff_const.mul hh)
    · exact (contDiff_const.mul hh).sub hu
  have hwpos (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) : 0 ≤ w j x := by
    have hh := hbound x hx
    fin_cases j <;> dsimp [w] <;> linarith
  have hweq (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ openHalfBall v) :
      ellipticTrace A (w j) x ≤ 2 * K * lam * Fintype.card ι := by
    have hh := abs_le.mp (hLu x hx)
    fin_cases j
    · change ellipticTrace A (fun y => u y - m * inner ℝ v y) x ≤ _
      rw [ellipticTrace_sub_linear_height A hu]
      exact hh.2
    · change ellipticTrace A (fun y => M * inner ℝ v y - u y) x ≤ _
      rw [ellipticTrace_linear_height_sub A hu]
      linarith
  obtain ⟨j, hj⟩ := hpair v hv K (M - m) hK (sub_nonneg.mpr hmM)
    (fun _ => A) w hw hwpos (fun _ => hlo) (fun _ => hhi) hweq
    (fun x _ => by dsimp [w]; ring_nf; rfl)
  let δ := max (θ * (M - m) - C * K) 0
  have hd0 : 0 ≤ δ := le_max_right _ _
  have hdW : δ ≤ M - m := by
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right ht1.le (sub_nonneg.mpr hmM)
      nlinarith [mul_nonneg hC.le hK]
    · linarith
  have hdcore : θ * (M - m) - C * K ≤ δ := le_max_left _ _
  have hsmall (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      x ∈ closedHalfBall v := ⟨hx.trans hr1.le, htx⟩
  have hraise (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      δ * inner ℝ v x ≤ w j x := by
    by_cases hcore : 0 ≤ θ * (M - m) - C * K
    · have hd : δ = θ * (M - m) - C * K := max_eq_left hcore
      rw [hd]
      apply le_trans _ (hj x hx htx)
      apply mul_le_mul_of_nonneg_right _ htx
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right htq (sub_nonneg.mpr hmM)) _
    · have hd : δ = 0 := max_eq_right (le_of_not_ge hcore)
      rw [hd, zero_mul]
      exact hwpos j x (hsmall x hx htx)
  fin_cases j
  · refine ⟨m + δ, M, by linarith, by linarith, le_refl _, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
  · refine ⟨m, M - δ, le_refl _, by linarith, by linarith, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Quotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundaryQuotientSet_nonempty (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r : ℝ} (hr : 0 < r) : (boundaryQuotientSet v u r).Nonempty := by
  refine ⟨u (r • v) / inner ℝ v (r • v), r • v, ?_, rfl⟩
  constructor
  · simp [norm_smul, hv, abs_of_pos hr]
  · simpa [real_inner_smul_right, hv] using hr

theorem boundaryQuotientSet_mono (v : E) (u : E → ℝ) {r R : ℝ} (hrR : r ≤ R) :
    boundaryQuotientSet v u r ⊆ boundaryQuotientSet v u R := by
  rintro t ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx.1.trans hrR, hx.2⟩, rfl⟩

theorem boundaryQuotientSet_bounds (v : E) (u : E → ℝ) {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ t ∈ boundaryQuotientSet v u r, m ≤ t ∧ t ≤ M := by
  rintro t ⟨x, hx, rfl⟩
  have h := hb x hx.1 hx.2.le
  exact ⟨(le_div_iff₀ hx.2).mpr h.1, (div_le_iff₀ hx.2).mpr h.2⟩

theorem boundarySlope_extrema_bounds (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    m ≤ boundarySlopeInf v u r ∧ boundarySlopeInf v u r ≤ boundarySlopeSup v u r ∧
      boundarySlopeSup v u r ≤ M := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  refine ⟨le_csInf hne (fun t ht => (hs t ht).1), ?_, csSup_le hne (fun t ht => (hs t ht).2)⟩
  obtain ⟨t, ht⟩ := hne
  exact (csInf_le hbelow ht).trans (le_csSup habove ht)

theorem boundarySlope_pointwise_bounds (v : E) (u : E → ℝ)
    {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      boundarySlopeInf v u r * inner ℝ v x ≤ u x ∧
        u x ≤ boundarySlopeSup v u r * inner ℝ v x := by
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  intro x hx ht
  obtain he | he := ht.eq_or_lt
  · have hh := hb x hx ht
    simp only [← he, mul_zero] at hh ⊢
    exact hh
  · have hm : u x / inner ℝ v x ∈ boundaryQuotientSet v u r := ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨(le_div_iff₀ he).mp (csInf_le hbelow hm), (div_le_iff₀ he).mp (le_csSup habove hm)⟩

theorem boundarySlopeOsc_mono (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r R m M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeOsc v u r ≤ boundarySlopeOsc v u R := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u R) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u R) := ⟨M, fun t ht => (hs t ht).2⟩
  have hsub := boundaryQuotientSet_mono v u hrR
  have hsup : boundarySlopeSup v u r ≤ boundarySlopeSup v u R :=
    csSup_le hne (fun t ht => le_csSup habove (hsub ht))
  have hinf : boundarySlopeInf v u R ≤ boundarySlopeInf v u r :=
    le_csInf hne (fun t ht => csInf_le hbelow (hsub ht))
  exact sub_le_sub hsup hinf

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SlopeScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

theorem ellipticTrace_slope_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (R • y)) (fun y => R⁻¹ * u (R • y)) x =
      R * ellipticTrace A u (R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (R • y)) := hu.comp (contDiff_id.const_smul R)
  have hs := ellipticTrace_smul (fun y => A (R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu (0 : E) R x
  simp only [rescalePoint, zero_add] at he
  rw [he]
  field_simp

theorem boundary_slope_contraction_scaled
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ ρ θ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (R K m M : ℝ), 0 < R → 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x, ‖x‖ < R → 0 < inner ℝ v x → |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K * R ∧
        ∀ x, ‖x‖ ≤ ρ * R → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  obtain ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, hstep⟩ := boundary_slope_contraction (ι := ι) hlam hL
  refine ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, ?_⟩
  intro v hv R K m M hR hK hmM A u hu hbound hlo hhi hLu
  let ur := fun x : EuclideanSpace ℝ ι => R⁻¹ * u (R • x)
  have hur : ContDiff ℝ 2 ur := contDiff_const.mul (hu.comp (contDiff_id.const_smul R))
  have hnorm (x : EuclideanSpace ℝ ι) : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hheight (x : EuclideanSpace ℝ ι) : inner ℝ v (R • x) = R * inner ℝ v x :=
    real_inner_smul_right _ _ _
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) :
      ‖R • x‖ ≤ R ∧ 0 ≤ inner ℝ v (R • x) := by
    rw [hnorm, hheight]
    exact ⟨by nlinarith [hx.1], mul_nonneg hR.le hx.2⟩
  obtain ⟨m', M', hml, hmM', hMu, hwidth, hnew⟩ := hstep v hv (K * R) m M
    (mul_nonneg hK hR.le) hmM (fun x => A (R • x)) ur hur
    (fun x hx => by
      have hh := hbound (R • x) (hclosed x hx).1 (hclosed x hx).2
      rw [hheight] at hh
      dsimp [ur]
      constructor
      · have h := mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ m R, hR.ne'] using h
      · have h := mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ M R, hR.ne'] using h)
    (fun x hx => hlo (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => hhi (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => by
      have hh := hLu (R • x) (by rw [hnorm]; nlinarith [hx.1])
        (by rw [hheight]; exact mul_pos hR hx.2)
      rw [ellipticTrace_slope_rescale _ hu hR.ne', abs_mul, abs_of_pos hR]
      nlinarith)
  refine ⟨m', M', hml, hmM', hMu, by nlinarith [hwidth], ?_⟩
  intro x hx htx
  have hy : ‖R⁻¹ • x‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by nlinarith)
  have hty : 0 ≤ inner ℝ v (R⁻¹ • x) := by
    rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hR.le) htx
  have hh := hnew (R⁻¹ • x) hy hty
  dsimp [ur] at hh
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, real_inner_smul_right] at hh
  constructor
  · have h := mul_le_mul_of_nonneg_left hh.1 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R m'] using h
  · have h := mul_le_mul_of_nonneg_left hh.2 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R M'] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HolderOscillation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder decay of the actual quotient u(x)/height(x).
The estimate follows from the proved PDE slope contraction at every scale. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

theorem boundary_quotient_holder_oscillation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → boundarySlopeOsc v u r ≤ C * r ^ α := by
  obtain ⟨ρ, θ, D, hρ, hρ1, ht, ht1, hD, hstep⟩ := boundary_slope_contraction_scaled (ι := ι) hlam hL
  obtain ⟨α, hα, hα1, hholder⟩ := holder_decay_of_oscillation_contraction hρ hρ1
    (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ < 1)
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder (M - m) (D * K) (sub_nonneg.mpr hmM) (mul_nonneg hD.le hK)
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu
  have hb (r : ℝ) (hr1 : r ≤ 1) : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x :=
    fun x hx htx => hbound x ⟨hx.trans hr1, htx⟩
  apply hCbound (boundarySlopeOsc v u)
  · have hh := boundarySlope_extrema_bounds v hv u (by norm_num : (0 : ℝ) < 1) (hb 1 le_rfl)
    dsimp [boundarySlopeOsc]
    linarith [hh.1, hh.2.2]
  · intro r s hr hrs hs1
    exact boundarySlopeOsc_mono v hv u hr hrs (hb s hs1)
  · intro r hr hr1
    have hext := boundarySlope_extrema_bounds v hv u hr (hb r hr1)
    obtain ⟨m', M', _, _, _, hwidth, hnew⟩ := hstep v hv r K
      (boundarySlopeInf v u r) (boundarySlopeSup v u r) hr hK hext.2.1 A u hu
      (boundarySlope_pointwise_bounds v u (hb r hr1))
      (fun x hx ht => hlo x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hhi x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hLu x ⟨hx.trans_le hr1, ht⟩)
    have hext' := boundarySlope_extrema_bounds v hv u (mul_pos hρ hr) hnew
    dsimp [boundarySlopeOsc] at *
    nlinarith [hext'.1, hext'.2.2]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Holder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine quantitative boundary C¹,α expansion for classical elliptic
solutions on a flat half-ball.  The slope is the actual Fréchet derivative. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

theorem boundary_normal_derivative_between
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (u : E → ℝ) (hu : DifferentiableAt ℝ u 0)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeInf v u r ≤ fderiv ℝ u 0 v ∧ fderiv ℝ u 0 v ≤ boundarySlopeSup v u r := by
  have hb0 := hb 0 (by simpa using hr.le) (by simp)
  simp only [inner_zero_right, mul_zero] at hb0
  have hu0 : u 0 = 0 := le_antisymm hb0.2 hb0.1
  have hd : HasDerivAt (fun t : ℝ => u (t • v)) (fderiv ℝ u 0 v) 0 := by
    have hf : HasFDerivAt u (fderiv ℝ u 0) (id (0 : ℝ) • v) := by simpa using hu.hasFDerivAt
    simpa using! hf.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hlim : Tendsto (fun t : ℝ => u (t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u 0 v)) := by
    simpa [hu0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (t • v) / t ∈ Icc (boundarySlopeInf v u r) (boundarySlopeSup v u r) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
    have ht0 : 0 < t := ht
    have hn : ‖t • v‖ ≤ r := by simp [norm_smul, hv, abs_of_pos ht0]; exact htr.le
    have hh : inner ℝ v (t • v) = t := by simp [real_inner_smul_right, hv]
    have hpoint := boundarySlope_pointwise_bounds v u hb (t • v) hn (by rw [hh]; exact ht0.le)
    rw [hh] at hpoint
    exact ⟨(le_div_iff₀ ht0).mpr hpoint.1, (div_le_iff₀ ht0).mpr hpoint.2⟩
  exact isClosed_Icc.mem_of_tendsto hlim hev

theorem boundary_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_quotient_holder_oscillation (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu r hr hr1 x hx ht
  have hb : ∀ y, ‖y‖ ≤ r → 0 ≤ inner ℝ v y →
      m * inner ℝ v y ≤ u y ∧ u y ≤ M * inner ℝ v y :=
    fun y hy hty => hbound y ⟨hy.trans hr1, hty⟩
  have hpoint := boundarySlope_pointwise_bounds v u hb x hx ht
  have hderiv := boundary_normal_derivative_between v hv u
    (hu.differentiable (by norm_num) 0) hr hb
  have hlow := mul_le_mul_of_nonneg_right hderiv.1 ht
  have hhigh := mul_le_mul_of_nonneg_right hderiv.2 ht
  have herror : |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤
      boundarySlopeOsc v u r * inner ℝ v x := by
    rw [abs_le]
    dsimp [boundarySlopeOsc]
    constructor <;> nlinarith [hpoint.1, hpoint.2]
  exact herror.trans (mul_le_mul_of_nonneg_right (hCbound v hv A u hu hbound hlo hhi hLu r hr hr1) ht)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Translate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ellipticTrace_slope_rescale_center (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (z + R • y)) (fun y => R⁻¹ * u (z + R • y)) x =
      R * ellipticTrace A u (z + R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (z + R • y)) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hs := ellipticTrace_smul (fun y => A (z + R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu z R x
  change ellipticTrace (fun y => A (z + R • y)) (fun y => u (z + R • y)) x = _ at he
  rw [he]
  change R⁻¹ * (R ^ 2 * ellipticTrace A u (z + R • x)) = _
  field_simp

omit [FiniteDimensional ℝ E] in
theorem fderiv_slope_rescale_center {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x w : E) :
    fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x w = fderiv ℝ u (z + R • x) w := by
  have hd := (((hu.differentiable (by norm_num) (z + R • x)).hasFDerivAt.comp x
    (hasFDerivAt_rescalePoint z R x)).const_smul R⁻¹).fderiv
  change fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x = _ at hd
  rw [hd]
  simp [smul_smul, hR]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CenteredHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

theorem boundary_centered_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z hz hzv
  let w := fun y => (1 / 2 : ℝ)⁻¹ * u (z + (1 / 2 : ℝ) • y)
  let Az := fun y => A (z + (1 / 2 : ℝ) • y)
  have hw : ContDiff ℝ 2 w :=
    contDiff_const.mul (hu.comp (contDiff_const.add (contDiff_id.const_smul _)))
  have hh (y : EuclideanSpace ℝ ι) : inner ℝ v (z + (1 / 2 : ℝ) • y) = inner ℝ v y / 2 := by
    rw [inner_add_right, hzv, real_inner_smul_right]; ring
  have hn (y : EuclideanSpace ℝ ι) (hy : ‖y‖ ≤ 1) : ‖z + (1 / 2 : ℝ) • y‖ < 1 := by
    have hb := norm_add_le z ((1 / 2 : ℝ) • y)
    rw [norm_smul] at hb
    norm_num at hb
    linarith
  have hclosed (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ closedHalfBall v :=
    ⟨(hn y hy.1).le, by rw [hh]; exact div_nonneg hy.2 (by norm_num)⟩
  have hopen (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ openHalfBall v :=
    ⟨hn y hy.1.le, by rw [hh]; exact div_pos hy.2 (by norm_num)⟩
  have hwb (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      m * inner ℝ v y ≤ w y ∧ w y ≤ M * inner ℝ v y := by
    have hb := hbound _ (hclosed y hy)
    rw [hh] at hb
    dsimp [w]
    norm_num
    constructor <;> nlinarith [hb.1, hb.2]
  have hwL (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      |ellipticTrace Az w y| ≤ 2 * K * lam * Fintype.card ι := by
    have ht := ellipticTrace_slope_rescale_center A hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) y
    change ellipticTrace Az w y = _ at ht
    rw [ht, abs_mul]
    norm_num
    have hb := hLu _ (hopen y hy)
    nlinarith [abs_nonneg (ellipticTrace A u (z + (1 / 2 : ℝ) • y))]
  have hD : fderiv ℝ w 0 v = fderiv ℝ u z v := by
    simpa only [smul_zero, add_zero] using
      fderiv_slope_rescale_center hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 v
  have hresult := hCbound v hv Az w hw hwb
    (fun y hy => hlo _ (hclosed y hy)) (fun y hy => hhi _ (hclosed y hy)) hwL
  intro r hr hr1 x hx htx
  let y := (2 : ℝ) • (x - z)
  have hyn : ‖y‖ ≤ r := by dsimp [y]; rw [norm_smul]; norm_num <;> linarith
  have hyh : inner ℝ v y = 2 * inner ℝ v x := by
    dsimp [y]; rw [real_inner_smul_right, inner_sub_right, hzv]; ring
  have hypos : 0 ≤ inner ℝ v y := by rw [hyh]; positivity
  have hypoint : z + (1 / 2 : ℝ) • y = x := by dsimp [y]; module
  have hb := hresult r hr hr1 y hyn hypos
  rw [hD, hyh] at hb
  dsimp [w] at hb
  rw [hypoint] at hb
  norm_num at hb
  have he : 2 * u x - (fderiv ℝ u z) v * (2 * inner ℝ v x) =
      2 * (u x - (fderiv ℝ u z) v * inner ℝ v x) := by ring
  rw [he, abs_mul] at hb
  norm_num at hb
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

/-- Pairwise Hölder continuity of the actual normal derivative on the flat
boundary, with constants independent of the solution and coefficients. -/
theorem boundary_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨2 * C * (4 : ℝ) ^ α, by positivity, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z z' hz hz' hvz hvz'
  by_cases he : z = z'
  · subst z'
    simp [Real.zero_rpow hα.ne']
  let d := ‖z - z'‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdsmall : d ≤ 1 / 4 := (norm_sub_le z z').trans (by linarith)
  let x := z + d • v
  have hheight : inner ℝ v x = d := by simp [x, inner_add_right, hvz, real_inner_smul_right, hv]
  have hnorm : ‖x - z‖ ≤ (4 * d) / 2 := by
    have heq : x - z = d • v := by dsimp [x]; abel
    rw [heq, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd]
    linarith
  have hnorm' : ‖x - z'‖ ≤ (4 * d) / 2 := by
    have heq : x - z' = (z - z') + d • v := by dsimp [x]; abel
    rw [heq]
    have hn := norm_add_le (z - z') (d • v)
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd] at hn
    dsimp [d] at *
    linarith
  have hfirst := hCbound v hv A u hu hbound hlo hhi hLu z (by linarith) hvz
    (4 * d) (by positivity) (by linarith) x hnorm (by rw [hheight]; exact hd.le)
  have hsecond := hCbound v hv A u hu hbound hlo hhi hLu z' (by linarith) hvz'
    (4 * d) (by positivity) (by linarith) x hnorm' (by rw [hheight]; exact hd.le)
  rw [hheight] at hfirst hsecond
  have htriangle := abs_sub_le (u x - fderiv ℝ u z' v * d) 0 (u x - fderiv ℝ u z v * d)
  have hid : (u x - fderiv ℝ u z' v * d) - (u x - fderiv ℝ u z v * d) =
      (fderiv ℝ u z v - fderiv ℝ u z' v) * d := by ring
  rw [hid, abs_mul, abs_of_pos hd] at htriangle
  simp only [sub_zero, zero_sub, abs_neg] at htriangle
  have hdiv : |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith
  calc
    |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := hdiv
    _ = (2 * C * (4 : ℝ) ^ α) * ‖z - z'‖ ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hd.le]
      dsimp [d]
      ring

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

/-- The flat-boundary normal-derivative estimate requires smoothness only
near the closed half-ball. Its equation remains an interior assumption. -/
theorem boundary_normal_holder_local
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ closedHalfBall v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hbound⟩ := boundary_normal_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z z' hz hz' hvz hvz'
  have hc : IsCompact (closedHalfBall v) := by
    have he : closedHalfBall v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [closedHalfBall, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_near_compact hc hu
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  rw [← (hgu z hzmem).fderiv_eq (𝕜 := ℝ), ← (hgu z' hzmem').fderiv_eq (𝕜 := ℝ)]
  apply hbound v hv A g hg _ hlo hhi _ z z' hz hz' hvz hvz'
  · intro x hx
    rw [(hgu x hx).eq_of_nhds]
    exact hb x hx
  · intro x hx
    rw [ellipticTrace_congr_germ A (hgu x ⟨hx.1.le, hx.2.le⟩)]
    exact hLu x hx

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SlopeFromGradient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_closedHalfBall (v : E) : Convex ℝ (closedHalfBall v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- A gradient bound and zero flat-boundary data give the two-sided linear
slope bound required by the boundary oscillation theorem. -/
theorem boundary_slope_of_gradient (v : E) (hv : ‖v‖ = 1) {u : E → ℝ} {G : ℝ}
    (hu : ∀ x ∈ closedHalfBall v, DifferentiableAt ℝ u x)
    (hgrad : ∀ x ∈ closedHalfBall v, ‖fderiv ℝ u x‖ ≤ G)
    (hzero : ∀ x, ‖x‖ ≤ 1 → inner ℝ v x = 0 → u x = 0) :
    ∀ x ∈ closedHalfBall v, (-G) * inner ℝ v x ≤ u x ∧ u x ≤ G * inner ℝ v x := by
  intro x hx
  let z := x - (inner ℝ v x) • v
  have hz : ‖z‖ ≤ 1 := (norm_tangential_part_le v x hv).trans hx.1
  have hperp : inner ℝ v z = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hv]
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le hu hgrad (convex_closedHalfBall v)
    (show z ∈ closedHalfBall v from ⟨hz, by simp [hperp]⟩) hx
  have he : x - z = (inner ℝ v x) • v := by dsimp only [z]; abel
  rw [hzero z hz hperp, sub_zero, Real.norm_eq_abs, he, norm_smul, hv, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hx.2] at hb
  exact ⟨by linarith [(abs_le.mp hb).1], (abs_le.mp hb).2⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CurvedHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder estimate transported through an actual local chart.
All constants are uniform in the chart and solution subject to the displayed
first/second derivative and ellipticity bounds. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

theorem boundary_chart_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u (F z) (fderiv ℝ F z v) - fderiv ℝ u (F z') (fderiv ℝ F z' v)| ≤
          C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_normal_holder_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z z' hz hz' hvz hvz'
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z z' hz hz' hvz hvz'
  rw [hWD z hzmem, hWD z' hzmem'] at hh
  exact hh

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

theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl

theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hf v w x, hfirst]
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianOperator_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    fderiv ℝ (gradient (fieldDerivative u T)) x =
      fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := contDiff_fieldDerivative hu hT (m := 2) (by norm_num)
  have hd := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hl : ContDiff ℝ 2 (fun y => fderiv ℝ u x (T y)) := (fderiv ℝ u x).contDiff.comp hT
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hf.contDiffAt, hessian_fieldDerivative hu hT,
    inner_fderiv_gradient_at hd.contDiffAt, OAI.Analysis.PDE.Dirichlet.hessian_directionalDerivative hu,
    ContinuousLinearMap.adjoint_inner_left,
    inner_fderiv_gradient_at hu2.contDiffAt, inner_fderiv_gradient_at hu2.contDiffAt,
    inner_fderiv_gradient_at hl.contDiffAt, second_fderiv_linear_comp _ hT.contDiffAt]
  rw [(hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (fderiv ℝ T x v) w]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative commutator bounds for genuine variable tangent derivatives. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianOperator_field_error_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (gradient (fieldDerivative u T)) x -
        fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x‖ ≤
      2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
      ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖ := by
  rw [hessianOperator_fieldDerivative hu hT]
  have he : fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x -
      fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x =
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by abel
  rw [he]
  have h1 := (fderiv ℝ T x).adjoint.opNorm_comp_le (fderiv ℝ (gradient u) x)
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  have h2 := (fderiv ℝ (gradient u) x).opNorm_comp_le (fderiv ℝ T x)
  have h3 := hessian_linear_comp_norm (x := x) (fderiv ℝ u x) hT.contDiffAt
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by nlinarith)

theorem ellipticTrace_field_bound (A : E → E →L[ℝ] E) {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    |ellipticTrace A (fieldDerivative u T) x| ≤
      |ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x| +
      Module.finrank ℝ E * ‖A x‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  let D := fderiv ℝ (gradient (fieldDerivative u T)) x -
    fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x
  have he : ellipticTrace A (fieldDerivative u T) x -
      ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x =
      LinearMap.trace ℝ E ((A x).comp D).toLinearMap := by
    simp [ellipticTrace, D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub]
  have ht := (abs_trace_le_finrank_norm ((A x).comp D)).trans
    (mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le D) (Nat.cast_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (hessianOperator_field_error_bound hu hT x)
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (norm_nonneg (A x)))
  have htriangle := abs_sub_le (ellipticTrace A (fieldDerivative u T) x)
    (ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x) 0
  rw [sub_zero, sub_zero, he] at htriangle
  dsimp only [D] at ht
  nlinarith

theorem fderiv_fieldDerivative_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (x : E) :
    ‖fderiv ℝ (fieldDerivative u T) x‖ ≤
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient u) x‖ * ‖T x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := directionalDerivative_fieldDerivative hu hT v x
  change fderiv ℝ (fieldDerivative u T) x v = _ at he
  rw [he, ← inner_fderiv_gradient_at hu.contDiffAt]
  have h1 := (fderiv ℝ u x).le_opNorm (fderiv ℝ T x v)
  have h2 := (fderiv ℝ T x).le_opNorm v
  have h3 := abs_real_inner_le_norm (fderiv ℝ (gradient u) x v) (T x)
  have h4 := (fderiv ℝ (gradient u) x).le_opNorm v
  have hh := norm_add_le (fderiv ℝ u x (fderiv ℝ T x v))
    (inner ℝ (fderiv ℝ (gradient u) x v) (T x))
  calc
    _ ≤ ‖fderiv ℝ u x (fderiv ℝ T x v)‖ + |inner ℝ (fderiv ℝ (gradient u) x v) (T x)| := hh
    _ ≤ ‖fderiv ℝ u x‖ * (‖fderiv ℝ T x‖ * ‖v‖) +
        (‖fderiv ℝ (gradient u) x‖ * ‖v‖) * ‖T x‖ :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))
    _ = _ := by ring

theorem log_equation_fieldDerivative_bound {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      =ᶠ[nhds x] f) :
    |ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x| ≤
    ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  have hd := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hid : ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x) x / f x := by
    rw [OAI.Analysis.PDE.Dirichlet.logRealOperator_linearization _ hd, OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (T x) hf heq,
      heq.eq_of_nhds]
  have hb := ellipticTrace_field_bound
    (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) hu hT x
  rw [hid, abs_div] at hb
  exact hb.trans (add_le_add
    (div_le_div_of_nonneg_right (show |OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ from (fderiv ℝ f x).le_opNorm (T x)) (abs_nonneg _)) le_rfl)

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

theorem chartCurvature_lipschitz {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (by nlinarith [mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hV])
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (by positivity : 0 ≤ V ^ 2 * ‖z - z'‖)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hV
  nlinarith

attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions_1
theorem hessianOperator_lipschitz {f : E → ℝ} {S : Set E} {V : ℝ}
    (hf : ContDiff ℝ 3 f) (hS : Convex ℝ S)
    (h3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 f x‖ ≤ V)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ V * ‖x - y‖ := by
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2f : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hDf.fderiv_right (by norm_num)
  have hbound (z) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ V := by
    have hh := second_fderiv_norm_le_iterated (g := fderiv ℝ f) z
    have hh' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ ‖iteratedFDeriv ℝ 3 f z‖ := by
      simpa only [norm_iteratedFDeriv_fderiv] using hh
    exact hh'.trans (h3 z hz)
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => hD2f.differentiable (by norm_num) z) hbound hS hy hx
  apply le_trans _ hd
  apply operator_norm_le_of_inner_unit _ (norm_nonneg _)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left,
    inner_fderiv_gradient_at (hf.of_le (by norm_num)).contDiffAt]
  change ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) v w‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm₂ _ v w).trans
  nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y),
    mul_le_mul hv hw (norm_nonneg _) zero_le_one]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed nonzero boundary data contribute a fixed smooth forcing
term; they are subtracted explicitly from the differentiated equation. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem fieldDerivative_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : fieldDerivative (fun x => f x - g x) T =
      fun x => fieldDerivative f T x - fieldDerivative g T x := by
  funext x
  unfold fieldDerivative
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl

theorem ellipticTrace_sub (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ellipticTrace A (fun y => f y - g y) x = ellipticTrace A f x - ellipticTrace A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using ellipticTrace_add_smul A hf hg (-1) x

theorem ellipticTrace_abs_norm_bound (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) :
    |ellipticTrace A f x| ≤ Module.finrank ℝ E * ‖A x‖ * ‖fderiv ℝ (gradient f) x‖ := by
  have hb := mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le (fderiv ℝ (gradient f) x))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient f) x))).trans
    (by simpa only [mul_assoc] using hb)

theorem log_equation_field_remainder_bound {n : ℕ}
    {ψ B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 x] f) :
    |ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y))
      (fieldDerivative (fun y => ψ y - B y) T) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ *
        (2 * ‖fderiv ℝ (gradient ψ) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ ψ x‖ * ‖iteratedFDeriv ℝ 2 T x‖ +
          ‖fderiv ℝ (gradient (fieldDerivative B T)) x‖) := by
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    ellipticTrace_sub _ (contDiff_fieldDerivative hψ hT (by norm_num))
      (contDiff_fieldDerivative hB hT (by norm_num))]
  have hmain := log_equation_fieldDerivative_bound hψ hT hf heq
  have hback := ellipticTrace_abs_norm_bound
    (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative B T) x
  have ht := abs_sub_le
    (ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative ψ T) x)
    0 (ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative B T) x)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  nlinarith

theorem field_remainder_fderiv_bound {ψ B : E → ℝ} {T : E → E}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (fieldDerivative (fun y => ψ y - B y) T) x‖ ≤
      ‖fderiv ℝ ψ x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient ψ) x‖ * ‖T x‖ +
        ‖fderiv ℝ (fieldDerivative B T) x‖ := by
  have hp := (contDiff_fieldDerivative hψ hT (by norm_num)).differentiable (by norm_num) x
  have hb := (contDiff_fieldDerivative hB hT (by norm_num)).differentiable (by norm_num) x
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num))]
  rw [show fderiv ℝ (fun y => fieldDerivative ψ T y - fieldDerivative B T y) x =
    fderiv ℝ (fieldDerivative ψ T) x - fderiv ℝ (fieldDerivative B T) x from
      (hp.hasFDerivAt.sub hb.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (add_le_add
    (fderiv_fieldDerivative_bound (hψ.of_le (by norm_num)) (hT.differentiable (by norm_num)) x) le_rfl)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LogRemainderHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder estimate with the prescribed background explicitly subtracted. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

theorem log_equation_boundary_remainder_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (u B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (fieldDerivative B T) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative (fun y => u y - B y) T (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |chartFieldNormal (fun y => u y - B y) T F v z - chartFieldNormal (fun y => u y - B y) T F v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_normal_holder (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative (fun y => u y - B y) T) :=
    contDiff_fieldDerivative (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) P F
    (fieldDerivative (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (field_remainder_fderiv_bound hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_field_remainder_bound hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

omit [FiniteDimensional ℝ E] in
theorem inverse_lower_norm (T D : E →L[ℝ] E) {C : ℝ}
    (hDT : D.comp T = ContinuousLinearMap.id ℝ E) (hD : ‖D‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖T v‖ := by
  have h := D.le_opNorm (T v)
  have he : D (T v) = v := congrArg (fun L : E →L[ℝ] E => L v) hDT
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

theorem pullbackEllipticOperator_bounds_of_inverse (T D A : E →L[ℝ] E)
    {C lam L : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hTD : T.comp D = ContinuousLinearMap.id ℝ E) (hT : ‖T‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hlo : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    ∀ v, (lam / C ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (L * C ^ 2) * ‖v‖ ^ 2 := by
  intro v
  rw [pullbackEllipticOperator_form]
  have hda : D.adjoint.comp T.adjoint = ContinuousLinearMap.id ℝ E := by
    have h := congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) hTD
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h
  have hd : ‖v‖ ≤ C * ‖T.adjoint v‖ := inverse_lower_norm T.adjoint D.adjoint hda
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hD) v
  have ht : ‖T.adjoint v‖ ≤ C * ‖v‖ :=
    (T.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (norm_nonneg v))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖T.adjoint v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg v) hd]
  have hsq' : ‖T.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg (T.adjoint v)) ht]
  constructor
  · apply le_trans _ (hlo (T.adjoint v))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq hlam
    nlinarith
  · exact (hhi (T.adjoint v)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsq' hL])

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalizedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normalized globally smooth charts agreeing with the actual local IFT
chart near the closed unit ball, with image in any prescribed neighborhood. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ] <;> positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this <;> linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring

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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Vanishing boundary values annihilate the tangential first and second jets
in actual flat coordinates, not merely in a supplied boundary chart model. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_first_jet_of_local_zero {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)

theorem flat_boundary_first_jet {u : E → ℝ} (hu : Differentiable ℝ u)
    {v z e : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell (hu z).hasFDerivAt _ he
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
  intro hlevel
  apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
  change inner ℝ v y = inner ℝ v z at hlevel
  exact hlevel.trans hvz

theorem flat_boundary_second_jet {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {v z e f : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0) (hf : inner ℝ v f = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) z e f = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  have hl : ∀ᶠ y in 𝓝 z, ell y = ell z → u y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
    intro hlevel
    apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
    exact hlevel.trans hvz
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := z))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) z) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := OAI.Analysis.PDE.Dirichlet.level_set_tangent_hessian (x := z) (v := e) (z := f) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact he) (by rw [hder]; exact hf)
  simpa [hder] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_EllipticRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative recovery of the missing normal-normal Hessian entry from
the two supporting inequalities of a uniformly elliptic concave operator. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem traceRight_add_left (D R A : E →L[ℝ] E) :
    traceRight (D + R) A = traceRight D A + traceRight R A := by
  simp [traceRight, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]

omit [FiniteDimensional ℝ E] in
theorem traceRight_smul_left (t : ℝ) (D A : E →L[ℝ] E) :
    traceRight (t • D) A = t * traceRight D A := by
  simp [traceRight, ContinuousLinearMap.toLinearMap_smul]

omit [FiniteDimensional ℝ E] in
theorem traceRight_neg_left (D A : E →L[ℝ] E) : traceRight (-D) A = -traceRight D A := by
  simp [traceRight, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg]

theorem traceRight_rankOne_left (A : E →L[ℝ] E) (v : E) :
    traceRight (rankOne ℝ v v) A = inner ℝ v (A v) := by
  rw [← traceRight_rankOne A v v]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap (rankOne ℝ v v).toLinearMap

theorem abs_traceRight_bound (D A : E →L[ℝ] E) :
    |traceRight D A| ≤ Module.finrank ℝ E * ‖A‖ * ‖D‖ := by
  have hm := mul_le_mul_of_nonneg_left (A.opNorm_comp_le D) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm (A.comp D)).trans
    (by simpa only [mul_assoc] using hm)

theorem normal_entry_recovery (A B R : E →L[ℝ] E) (v : E) {t delta lam N : ℝ}
    (_ : 0 ≤ lam) (_ : 0 ≤ N)
    (hA : lam ≤ inner ℝ v (A v)) (hB : lam ≤ inner ℝ v (B v))
    (hAn : ‖A‖ ≤ N) (hBn : ‖B‖ ≤ N)
    (hupper : delta ≤ traceRight (t • rankOne ℝ v v + R) A)
    (hlower : -delta ≤ traceRight (-(t • rankOne ℝ v v + R)) B) :
    lam * |t| ≤ |delta| + Module.finrank ℝ E * N * ‖R‖ := by
  have hRA : |traceRight R A| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R A).trans (by gcongr)
  have hRB : |traceRight R B| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R B).trans (by gcongr)
  rw [traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hupper
  rw [traceRight_neg_left, traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hlower
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hmul := mul_le_mul_of_nonneg_left hB ht
    linarith [le_abs_self delta, neg_abs_le (traceRight R B)]
  · rw [abs_of_nonpos ht]
    have hmul := mul_le_mul_of_nonpos_left hA ht
    linarith [neg_abs_le delta, le_abs_self (traceRight R A)]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_RemainderNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Tangential and mixed bilinear bounds give an operator-norm bound for
the remainder after removing the unknown normal-normal coefficient. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem normal_remainder_operator_norm (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, inner ℝ ν v = 0 → inner ℝ ν w = 0 →
      |inner ℝ (H v) w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, inner ℝ ν v = 0 → |inner ℝ (H ν) v| ≤ M * ‖v‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 4 * T + 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearMap.comp H
  let R := H - inner ℝ (H ν) ν • rankOne ℝ ν ν
  have hB (v w : E) : B v w = inner ℝ (H v) w := rfl
  have hs (v w : E) : B v w = B w v := by
    rw [hB, hB]
    exact (hH v w).trans (real_inner_comm v (H w)).symm
  have he (v w : E) : inner ℝ (R v) w =
      B v w - B ν ν * inner ℝ ν v * inner ℝ ν w := by
    simp only [R, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
      real_inner_smul_left, hB]
    ring
  have hunit (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |inner ℝ (R v) w| ≤ 4 * T + 4 * M := by
    rw [he]
    exact OAI.Analysis.PDE.Dirichlet.normal_remainder_abs_bound B hν hv hw hs hT hM ht hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖R v‖ ≤ 4 * T + 4 * M
  by_cases hz : R v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖R v‖ := norm_pos_iff.mpr hz
  let w := (‖R v‖⁻¹ : ℝ) • R v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (R v) w = ‖R v‖ := by
    rw [show w = (‖R v‖⁻¹ : ℝ) • R v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hb := hunit v w hv.le hw.le
  rwa [hi, abs_of_nonneg (norm_nonneg _)] at hb

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem linear_form_tangent_bound (ell : E →L[ℝ] ℝ) (v : E) {M : ℝ}
    (hb : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 → |ell e| ≤ M) :
    ∀ e, inner ℝ v e = 0 → |ell e| ≤ M * ‖e‖ := by
  intro e he
  by_cases hz : e = 0
  · simp [hz]
  have hp : 0 < ‖e‖ := norm_pos_iff.mpr hz
  let q := ‖e‖⁻¹ • e
  have hq : ‖q‖ ≤ 1 := by simp [q, norm_smul, hp.ne']
  have hvq : inner ℝ v q = 0 := by simp [q, real_inner_smul_right, he]
  have h := hb q hq hvq
  have heq : ell q = ‖e‖⁻¹ * ell e := by simp [q]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp)] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  calc
    |ell e| = ‖e‖ * (‖e‖⁻¹ * |ell e|) := by field_simp
    _ ≤ ‖e‖ * M := hh
    _ = M * ‖e‖ := mul_comm _ _

theorem flat_hessian_remainder_bound {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → w y = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ w) z v e - fderiv ℝ (fderiv ℝ w) z' v e| ≤ M) :
    let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
    ‖H - inner ℝ (H v) v • rankOne ℝ v v‖ ≤ 4 * M := by
  dsimp only
  let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hw z).sub (fderiv_gradient_isSymmetric hw z')
  have heval (a b : E) : inner ℝ (H a) b =
      fderiv ℝ (fderiv ℝ w) z a b - fderiv ℝ (fderiv ℝ w) z' a b := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hw.contDiffAt]
  have ht (a b : E) (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) : inner ℝ (H a) b = 0 := by
    rw [heval, flat_boundary_second_jet hw hv hz hvz ha hb hzero,
      flat_boundary_second_jet hw hv hz' hvz' ha hb hzero, sub_self]
  have hm' : ∀ e, inner ℝ v e = 0 → |inner ℝ (H v) e| ≤ M * ‖e‖ := by
    apply linear_form_tangent_bound ((toDual ℝ E) (H v)) v
    intro e he hve
    change |inner ℝ (H v) e| ≤ M
    rw [heval]
    exact hm e he hve
  simpa [H] using normal_remainder_operator_norm H hv hH (le_refl 0) hM
    (fun a b ha hb => by rw [ht a b ha hb]; simp) hm'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_BackgroundRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianOperator_sub {u B : E → ℝ} (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (x : E) :
    fderiv ℝ (gradient (fun y => u y - B y)) x =
      fderiv ℝ (gradient u) x - fderiv ℝ (gradient B) x := by
  have hgrad : gradient (fun y => u y - B y) = fun y => gradient u y - gradient B y := by
    funext y
    simpa only [neg_one_smul, sub_eq_add_neg] using gradient_add_smul
      (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)) (-1) y
  rw [hgrad]
  exact ((differentiable_gradient hu x).hasFDerivAt.sub (differentiable_gradient hB x).hasFDerivAt).fderiv

theorem exists_compact_hessian_lipschitz {B : E → ℝ} (hB : ContDiff ℝ 3 B)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (gradient B) x - fderiv ℝ (gradient B) y‖ ≤ C * ‖x - y‖ := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ 3 B x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hB.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy
  apply hessianOperator_lipschitz hB hconv _ hx hy
  intro z hz
  exact (by simpa using hC z hz : ‖iteratedFDeriv ℝ 3 B z‖ ≤ C).trans (le_max_right _ _)

theorem flat_hessian_remainder_with_background {u B : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = B y)
    {M Err : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z' v e| ≤ M)
    (hBdiff : ‖fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z'‖ ≤ Err) :
    ∃ t : ℝ, ‖(fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') -
      t • rankOne ℝ v v‖ ≤ 4 * M + Err := by
  let H := fderiv ℝ (gradient (fun y => u y - B y)) z -
    fderiv ℝ (gradient (fun y => u y - B y)) z'
  let t := inner ℝ (H v) v
  have hrem : ‖H - t • rankOne ℝ v v‖ ≤ 4 * M :=
    flat_hessian_remainder_bound (hu.sub hB) hv hz hz' hvz hvz'
      (fun y hy hyv => sub_eq_zero.mpr (hzero y hy hyv)) hM hm
  have hid : (fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') - t • rankOne ℝ v v =
      (H - t • rankOne ℝ v v) + (fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z') := by
    dsimp only [H]
    rw [hessianOperator_sub hu hB, hessianOperator_sub hu hB]
    abel
  refine ⟨t, ?_⟩
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hrem hBdiff)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LogRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normal-normal recovery inequality for the actual Moore determinant. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore InnerProductSpace
open scoped Matrix ComplexOrder

theorem log_hessian_support {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef) :
    Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) ≤
      traceRight (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) := by
  have hsym : (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hg y).sub (fderiv_gradient_isSymmetric hf x)
  change _ ≤ traceRight _ (symmetricTraceDual _ _)
  rw [symmetricTraceDual_represents _ _ _ hsym, OAI.Analysis.PDE.Dirichlet.logOperatorFunctional_apply]
  have he : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y - OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
    rw [map_sub, OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix_fderiv_gradient hg,
      OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix_fderiv_gradient hf]
    exact (OAI.Analysis.PDE.Dirichlet.hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).map_sub (OAI.Analysis.PDE.Dirichlet.realHessian g y) (OAI.Analysis.PDE.Dirichlet.realHessian f x)
  rw [he]
  exact OAI.Analysis.PDE.Dirichlet.log_mooreDet_support _ _ hfx hgy

theorem log_hessian_normal_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (R : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    (hB : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) v))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R) :
    |t| ≤ (|Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * ‖R‖) / lam := by
  apply (le_div_iff₀ hlam).mpr
  have ha := log_hessian_support hf hg x y hfx hgy
  have hb := log_hessian_support hg hf y x hgy hfx
  rw [hdecomp] at ha
  have hreverse : fderiv ℝ (gradient f) x - fderiv ℝ (gradient g) y =
      -(t • rankOne ℝ v v + R) := by rw [← hdecomp]; abel
  rw [hreverse] at hb
  have hb' : -(Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) ≤
      traceRight (-(t • rankOne ℝ v v + R))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) := by linarith
  have hh := normal_entry_recovery _ _ R v hlam.le hN hA hB hAn hBn ha hb'
  nlinarith

end OAI.Analysis.PDE.Elliptic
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

theorem hessianCongruence_rankOne (Q : E →L[ℝ] E) (v : E) :
    hessianCongruence Q (rankOne ℝ v v) = rankOne ℝ (Q.adjoint v) (Q.adjoint v) := by
  ext x
  simp only [hessianCongruence, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith

theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

theorem hessianCongruence_smul (Q H : E →L[ℝ] E) (t : ℝ) :
    hessianCongruence Q (t • H) = t • hessianCongruence Q H := by
  ext x; simp [hessianCongruence]

theorem chart_rankOne_remainder_bound (D H Q : E →L[ℝ] E) (v : E) (t : ℝ)
    {C Err Rem : ℝ} (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ C)
    (hErr : ‖D - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem) :
    ‖D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v)‖ ≤ Err + C ^ 2 * Rem := by
  have hid : D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v) =
      (D - hessianCongruence Q H) + hessianCongruence Q (H - t • rankOne ℝ v v) := by
    rw [hessianCongruence_sub, hessianCongruence_smul, hessianCongruence_rankOne]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add hErr
  apply (hessianCongruence_norm Q _).trans
  exact mul_le_mul (by nlinarith [norm_nonneg Q]) hRem (norm_nonneg _) (sq_nonneg C)

theorem log_hessian_chart_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (Q J H : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N C Err Rem F : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hC : 0 < C) (hv : ‖v‖ = 1)
    (hQJ : Q.comp J = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQ : ‖Q‖ ≤ C) (hJ : ‖J‖ ≤ C)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) w))
    (hB : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) w))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hErr : ‖(fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| ≤ F) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      C ^ 2 * ((F + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
        (lam / C ^ 2)) + (Err + C ^ 2 * Rem) := by
  let ξ := Q.adjoint v
  let R := (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - t • rankOne ℝ ξ ξ
  have hR : ‖R‖ ≤ Err + C ^ 2 * Rem := chart_rankOne_remainder_bound _ H Q v t hC.le hQ hErr hRem
  have hadj : J.adjoint.comp Q.adjoint = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := by
    have hh := congrArg (ContinuousLinearMap.adjoint :
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → _) hQJ
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using hh
  have hlo : 1 ≤ C * ‖ξ‖ := by
    simpa only [hv] using inverse_lower_norm Q.adjoint J.adjoint hadj
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ) v
  have hhi : ‖ξ‖ ≤ C := by
    have hh := (Q.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hQ) (norm_nonneg v))
    simpa only [hv, mul_one] using hh
  have hc : lam / C ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh : 1 ≤ C ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (C * ‖ξ‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hh hlam.le]
  have ht := log_hessian_normal_recovery hf hg x y ξ R (div_pos hlam (sq_pos_of_pos hC)) hN
    hfx hgy (hc.trans (hA ξ)) (hc.trans (hB ξ)) hAn hBn (by dsimp [R]; abel)
  have ht' : |t| ≤ (F + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
      (lam / C ^ 2) := ht.trans (div_le_div_of_nonneg_right
        (add_le_add hlog (mul_le_mul_of_nonneg_left hR (by positivity))) (by positivity))
  have hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ ξ ξ + R := by
    dsimp [R]; abel
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hR
  rw [norm_smul, norm_rankOne]
  have hs : ‖ξ‖ * ‖ξ‖ ≤ C ^ 2 := by nlinarith [norm_nonneg ξ]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg t)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ht' (sq_nonneg C))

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

theorem hessianCongruence_add (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H + K) = hessianCongruence Q H + hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

theorem hessianCongruence_inverse (Q J A : E →L[ℝ] E)
    (hJQ : J.comp Q = ContinuousLinearMap.id ℝ E) :
    hessianCongruence Q (hessianCongruence J A) = A := by
  have hadj : Q.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → _) hJQ
  have ha : Q.adjoint * J.adjoint = 1 := hadj
  have hj : J * Q = 1 := hJQ
  change Q.adjoint * ((J.adjoint * (A * J)) * Q) = A
  calc
    _ = (Q.adjoint * J.adjoint) * A * (J * Q) := by noncomm_ring
    _ = A := by rw [ha, hj, one_mul, mul_one]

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

theorem chart_hessian_change_error_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ V) (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ E) :
    ‖(fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z')‖ ≤
      (3 * V ^ 5 + V ^ 4) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : (A - B) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z') =
      hessianCongruence Q ((hessianCongruence K B - hessianCongruence J B) -
        (chartCurvature u G z - chartCurvature u G z')) := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (A - B) - hessianCongruence Q
      ((hessianCongruence J A + chartCurvature u G z) -
        (hessianCongruence K B + chartCurvature u G z')) = _
    simp only [hessianCongruence_sub, hessianCongruence_add,
      hessianCongruence_inverse Q J A hJQ, hessianCongruence_inverse Q J B hJQ]
    abel
  change ‖(A - B) - _‖ ≤ _
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence K B - hessianCongruence J B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    rw [norm_sub_rev]
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hinner := (norm_sub_le _ _).trans (add_le_add hvar hcur)
  apply (hessianCongruence_norm Q _).trans
  have hq2 : ‖Q‖ ^ 2 ≤ V ^ 2 := by nlinarith [norm_nonneg Q]
  have hh := mul_le_mul hq2 hinner (norm_nonneg _) (sq_nonneg V)
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_UniformFields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform bounds over all unit coordinate tangent fields.  These constants
depend on the chart and prescribed background, not on a solution. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_apply_unit {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {e : E} (he : ‖e‖ ≤ 1) (x : E) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => Q y e) x‖ ≤ ‖iteratedFDeriv ℝ k Q x‖ := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f e‖ ≤ 1 * ‖f‖
    calc
      ‖f e‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = 1 * ‖f‖ := by ring
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (L ∘ Q) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hQ.contDiffAt hk']
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem exists_C2_unit_apply_bounds {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖Q x e‖ ≤ C ∧ ‖fderiv ℝ (fun y => Q y e) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (fun y => Q y e) x‖ ≤ C := by
  have hc1 : Continuous (fun x => ‖iteratedFDeriv ℝ 1 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun x => ‖iteratedFDeriv ℝ 2 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let C := max 1 (max C0 (max C1 C2))
  have h0 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro e he x hx
  refine ⟨?_, ?_, ?_⟩
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 0) (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact hb.trans ((hC0 x hx).trans h0)
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 1) (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hb
    exact hb.trans ((by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ Q x‖ ≤ C1).trans h1)
  · have hc : ‖iteratedFDeriv ℝ 2 Q x‖ ≤ C2 := by simpa using hC2 x hx
    exact (norm_iteratedFDeriv_apply_unit hQ he x (by norm_num)).trans (hc.trans h2)

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_uniform_chart_field_bounds
    {G P : E → E} {B : E → ℝ} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hB : ContDiff ℝ 3 B) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖chartTangentField G P e x‖ ≤ C ∧
      ‖fderiv ℝ (chartTangentField G P e) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (chartTangentField G P e) x‖ ≤ C ∧
      ‖fderiv ℝ (fieldDerivative B (chartTangentField G P e)) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (fieldDerivative B (chartTangentField G P e))) x‖ ≤ C := by
  let Q : E → E →L[ℝ] E := fun y => fderiv ℝ G (P y)
  have hQ : ContDiff ℝ 2 Q := (hG.fderiv_right (by norm_num)).comp (hP.of_le (by norm_num))
  let R : E → E →L[ℝ] ℝ := fun y => (fderiv ℝ B y).comp (Q y)
  have hR : ContDiff ℝ 2 R := (hB.fderiv_right (by norm_num)).clm_comp hQ
  obtain ⟨C1, hC1, hb1⟩ := exists_C2_unit_apply_bounds hQ hK
  obtain ⟨C2, hC2, hb2⟩ := exists_C2_unit_apply_bounds hR hK
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro e he x hx
  have h1 := hb1 e he x hx
  have h2 := hb2 e he x hx
  refine ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.2.1.trans (le_max_right _ _), ?_⟩
  have hW : ContDiff ℝ 2 (fieldDerivative B (chartTangentField G P e)) :=
    contDiff_fieldDerivative hB (contDiff_chartTangentField hG hP e) (by norm_num)
  rw [norm_fderiv_gradient hW]
  exact (second_fderiv_norm_le_iterated x).trans (h2.2.2.trans (le_max_right _ _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Mixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! All mixed flat-coordinate Hessian components obey one boundary Hölder
estimate.  The tangent-field and prescribed-data constants are derived by
compactness from the fixed chart, uniformly over the unit tangent ball. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

theorem log_equation_chart_mixed_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_holder (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_normal_eq hG hP (hu.sub hB) e v z' (hinv z' hz'c)] using hn z z' hz hz' hvz hvz'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Hessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovery of the full physical Hessian from the proved mixed boundary
estimate.  The change-of-coordinate and background terms are lower order. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem chart_hessian_holder_from_mixed {n : ℕ} [Nonempty (Fin n)]
    {u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {V lam α M K D : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ 1 / 8) (hz' : ‖z'‖ ≤ 1 / 8)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u (G y) = B (G y))
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ M * ‖z - z'‖ ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef)
    (hpos' : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')) w))
    (hA : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        ‖z - z'‖ ^ α := by
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hdist : ‖z - z'‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg (z - z')) hdist hα
  let s := ‖z - z'‖ ^ α
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hdist_s : ‖z - z'‖ ≤ s := hpow
  have hbackground : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * s :=
    hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := flat_hessian_remainder_with_background
    (u := fun y => u (G y)) (B := fun y => B (G y))
    (hu.comp (hG.of_le (by norm_num))) (hB.comp (hG.of_le (by norm_num))) hv
    (by linarith) (by linarith) hvz hvz' hzero (mul_nonneg hM hs) hm hbackground
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (4 * M + K) * s := by
    convert ht using 1 <;> first | (with_reducible_and_instances rfl) | (dsimp [s] <;> ring)
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hzc hz'c Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hzc) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 <;> first | (with_reducible_and_instances rfl) | (dsimp [s] <;> ring)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative derivative interpolation estimate. Small values together
with a Hölder modulus for the derivative force a small actual derivative. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem fderiv_norm_le_of_holder_remainder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {t A K b : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ^ b) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t ^ b := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x + t • v
  have hzx : z - x = t • v := by dsimp [z]; abel
  have hn : ‖z - x‖ = t := by rw [hzx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ closedBall x t := by
    simpa only [mem_closedBall, dist_eq_norm, hn] using (le_rfl : t ≤ t)
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le' hf
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_closedBall, dist_eq_norm] using hy) hb) hK))
    (convex_closedBall x t) hx hz
  rw [hn] at hr
  have hvv : ‖f z - f x‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans (by linarith [hval z hz, hval x hx])
  have hd : ‖fderiv ℝ f x (z - x)‖ ≤ 2 * A + K * t ^ b * t := by
    have he : fderiv ℝ f x (z - x) = (f z - f x) - (f z - f x - fderiv ℝ f x (z - x)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hvv hr)
  rw [hzx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
  calc
    ‖fderiv ℝ f x v‖ ≤ (2 * A + K * t ^ b * t) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    _ = 2 * A / t + K * t ^ b := by field_simp

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ScaledInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary-scale interpolation: a first-order boundary expansion and a
scale-invariant interior derivative estimate yield an actual derivative
approach rate. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem fderiv_boundary_decay_of_scaled_holder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A + B) * h ^ (a * b / (1 + b)) := by
  let k := a / (1 + b)
  let γ := a * b / (1 + b)
  have hden : 0 < 1 + b := by linarith
  have hk : 0 < k := div_pos ha hden
  have hkγ : k + γ = a := by dsimp [k, γ]; field_simp
  have hbγ : (1 + k) * b = b + γ := by dsimp [k, γ]; field_simp
  let t := h ^ (1 + k) / 2
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
  have hth : t ≤ h / 2 := by
    have hp : h ^ (1 + k) ≤ h ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    simpa only [Real.rpow_one] using div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
  have hsub : closedBall x t ⊆ closedBall x (h / 2) := closedBall_subset_closedBall hth
  have hp := fderiv_norm_le_of_holder_remainder ht
    (show 0 ≤ A * h ^ (1 + a) by positivity)
    (show 0 ≤ B / h ^ b by positivity) hb.le
    (fun y hy => hf y (hsub hy)) (fun y hy => hval y (hsub hy))
    (fun y hy => by
      have hd := hder y (hsub hy)
      rw [Real.div_rpow (norm_nonneg _) hh.le] at hd
      exact hd.trans_eq (by ring))
  have hpower : h ^ (1 + a) = h ^ (1 + k) * h ^ γ := by
    rw [← Real.rpow_add hh]
    congr 1
    linarith [hkγ]
  have hfirst : 2 * (A * h ^ (1 + a)) / t = 4 * A * h ^ γ := by
    rw [hpower]
    dsimp [t]
    field_simp
    ring
  have hsecond : (B / h ^ b) * t ^ b ≤ B * h ^ γ := by
    have htbase : t ≤ h ^ (1 + k) := by
      dsimp [t]
      linarith [Real.rpow_pos_of_pos hh (1 + k)]
    have hpow := Real.rpow_le_rpow ht.le htbase hb.le
    have he : (h ^ (1 + k)) ^ b = h ^ b * h ^ γ := by
      rw [← Real.rpow_mul hh.le, hbγ, Real.rpow_add hh]
    rw [he] at hpow
    calc
      (B / h ^ b) * t ^ b ≤ (B / h ^ b) * (h ^ b * h ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * h ^ γ := by field_simp
  rw [hfirst] at hp
  dsimp only [γ] at *
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_RestrictedInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary interpolation remains uniform when the available interior
ball is only a fixed fraction of the boundary depth. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem fderiv_boundary_decay_on_smaller_ball
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h κ A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (κ * h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (κ * h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (κ * h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  have hscale : 0 < κ * h := mul_pos hκ hh
  have hscaleh : κ * h ≤ h := mul_le_of_le_one_left hh.le hκ1
  have hscale1 : κ * h ≤ 1 := hscaleh.trans hh1
  have hkpow : 0 < κ ^ (1 + a) := Real.rpow_pos_of_pos hκ _
  have hp := fderiv_boundary_decay_of_scaled_holder hscale hscale1
    (show 0 ≤ A / κ ^ (1 + a) by positivity) hB ha hb hf
    (fun y hy => by
      have he : (A / κ ^ (1 + a)) * (κ * h) ^ (1 + a) = A * h ^ (1 + a) := by
        rw [Real.mul_rpow hκ.le hh.le]
        field_simp
      rw [he]
      exact hval y hy)
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) hscale hscaleh) hb.le) hB))
  have hγ : 0 ≤ a * b / (1 + b) := by positivity
  have hpow := Real.rpow_le_rpow hscale.le hscaleh hγ
  have hcoef : 0 ≤ 4 * (A / κ ^ (1 + a)) + B := by positivity
  apply hp.trans
  convert mul_le_mul_of_nonneg_left hpow hcoef using 1 <;> first | rfl | ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_GradientRestricted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Turning a boundary first-order expansion into a quantitative approach
of the actual gradient, using only an interior derivative Hölder estimate. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace

theorem fderiv_approaches_boundary_slope_on_smaller_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {v z : E} {h κ A B a b s : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ y ∈ closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - s * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - s • innerSL ℝ v‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  let x := z + h • v
  let L : E →L[ℝ] ℝ := s • innerSL ℝ v
  let f := fun y => u y - L y
  have hx : x ∈ closedBall x (κ * h / 2) := mem_closedBall_self (by positivity)
  have hfx (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      HasFDerivAt f (fderiv ℝ u y - L) y :=
    (hu y hy).hasFDerivAt.sub L.hasFDerivAt
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hheight : inner ℝ v x = h := by
    dsimp [x]
    rw [inner_add_right, hz, real_inner_smul_right, hvv]
    ring
  have hval (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      ‖f y‖ ≤ (2 * A) * h ^ (1 + a) := by
    have hdist : ‖y - x‖ ≤ h / 2 := by
      have hd : ‖y - x‖ ≤ κ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hκ1) (by norm_num))
    have hheightdiff : |inner ℝ v y - h| ≤ h / 2 := by
      calc
        |inner ℝ v y - h| = |inner ℝ v (y - x)| := by rw [inner_sub_right, hheight]
        _ ≤ h / 2 := (abs_real_inner_le_norm v (y - x)).trans
          (by simpa only [hv, one_mul] using hdist)
    have hypos : 0 ≤ inner ℝ v y := by linarith [(abs_le.mp hheightdiff).1]
    have hyupper : inner ℝ v y ≤ 2 * h := by linarith [(abs_le.mp hheightdiff).2]
    have hxz : ‖x - z‖ = h := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hynorm : ‖y - z‖ ≤ 2 * h := by
      have hn := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, hxz] at hn
      linarith
    have he := hexp y hynorm hypos
    change |u y - s * inner ℝ v y| ≤ _
    calc
      _ ≤ A * h ^ a * inner ℝ v y := he
      _ ≤ A * h ^ a * (2 * h) := mul_le_mul_of_nonneg_left hyupper (by positivity)
      _ = (2 * A) * h ^ (1 + a) := by rw [Real.rpow_add hh, Real.rpow_one]; ring
  have hp := fderiv_boundary_decay_on_smaller_ball hh hh1 hκ hκ1 (show 0 ≤ 2 * A by positivity)
    hB ha hb (fun y hy => (hfx y hy).differentiableAt) hval (fun y hy => by
      rw [(hfx y hy).fderiv, (hfx x hx).fderiv]
      simpa only [sub_sub_sub_cancel_right] using hder y hy)
  rw [(hfx x hx).fderiv] at hp
  convert hp using 1 <;> first | rfl | ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary slope is the actual full differential of a function with
zero trace. Thus the interpolation estimate controls the difference of
actual differentials, not merely an independently supplied normal slope. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_fderiv_eq_normal {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := flat_boundary_first_jet_of_local_zero hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith

theorem fderiv_approaches_zero_trace
    {u : E → ℝ} {v z : E} {h κ A B a b : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (huz : DifferentiableAt ℝ u z)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0)
    (hu : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - (fderiv ℝ u z v) * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - fderiv ℝ u z‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  rw [flat_boundary_fderiv_eq_normal huz hv hz hzero]
  exact fderiv_approaches_boundary_slope_on_smaller_ball hv hz hh hh1 hκ hκ1
    hA hB ha hb hu hexp hder

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_TangentRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Controlling every tangential row of a symmetric Hessian controls all
but its normal-normal coefficient, also for interior-to-boundary pairs. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace
open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem directional_fderiv_oscillation {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (x z e : E) :
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x - fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z‖ * ‖e‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
      fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z) w =
      (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z) w e := by
    simp only [sub_apply]
    rw [show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e x,
      show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e z]
  rw [he]
  exact (ContinuousLinearMap.le_opNorm₂ _ w e).trans_eq (by ring)

theorem normal_remainder_of_tangent_rows (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 → ∀ w,
      |inner ℝ (H w) e| ≤ M * ‖w‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  have hall (w e : E) (he : inner ℝ ν e = 0) :
      |inner ℝ (H w) e| ≤ (M * ‖w‖) * ‖e‖ := by
    exact linear_form_tangent_bound (innerSL ℝ (H w)) ν (hrow · · · w) e he
  have hh := normal_remainder_operator_norm H hν hH hM hM
    (fun w e _ he => hall w e he)
    (fun e he => by simpa only [hν, mul_one] using hall ν e he)
  nlinarith

theorem hessian_normal_remainder_of_tangent_differentials
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) {ν x z : E} (hν : ‖ν‖ = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z‖ ≤ M) :
    let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 8 * M := by
  dsimp only
  let H := fderiv ℝ (gradient u) x - fderiv ℝ (gradient u) z
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hu x).sub (fderiv_gradient_isSymmetric hu z)
  apply normal_remainder_of_tangent_rows H hν hH hM
  intro e he hνe w
  have hid : inner ℝ (H w) e =
      (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x -
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z) w := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hu.contDiffAt]
    rw [show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) x w =
      fderiv ℝ (fderiv ℝ u) x w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e x,
      show fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z w =
      fderiv ℝ (fderiv ℝ u) z w e from OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu w e z]
  rw [hid]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (hrow e he hνe) (norm_nonneg _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatApproach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual tangential expansion and interior Hessian oscillation imply
an interior-to-boundary estimate for all but the normal-normal Hessian
coefficient. No mixed-derivative approach estimate is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_hessian_approach_remainder {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    {ν z : E} (hν : ‖ν‖ = 1) (hz : ‖z‖ < 1) (hνz : inner ℝ ν z = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ ν y = 0 → u y = 0)
    {h κ A B a b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hexp : ∀ e, ‖e‖ ≤ 1 → inner ℝ ν e = 0 →
      ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ ν y →
        |fderiv ℝ u y e - fderiv ℝ (fderiv ℝ u) z ν e * inner ℝ ν y| ≤
          A * h ^ a * inner ℝ ν y)
    (hint : ∀ y ∈ Metric.closedBall (z + h • ν) (κ * h / 2),
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) (z + h • ν)‖ ≤
        B * (‖y - (z + h • ν)‖ / h) ^ b) :
    let H := fderiv ℝ (gradient u) (z + h • ν) - fderiv ℝ (gradient u) z
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤
      8 * ((8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b))) := by
  apply hessian_normal_remainder_of_tangent_differentials (hu.of_le (by norm_num)) hν
    (by positivity)
  intro e he hνe
  have hφ : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) e
  have hφzero : ∀ᶠ y in 𝓝 z, inner ℝ ν y = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u e y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)]
      with y hy hflat
    change fderiv ℝ u y e = 0
    exact flat_boundary_first_jet (hu.differentiable (by norm_num)) hν
      (by simpa using hy) hflat hνe hzero
  apply fderiv_approaches_zero_trace hν hνz hh hh1 hκ hκ1 hA hB ha hb
    (hφ.differentiable (by norm_num) z) hφzero
    (fun y _ => hφ.differentiable (by norm_num) y)
  · intro y hy hyν
    have hd : fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e) z ν =
        fderiv ℝ (fderiv ℝ u) z ν e := OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) ν e z
    simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative, hd] using hexp e he hνe y hy hyν
  · intro y hy
    apply (directional_fderiv_oscillation (hu.of_le (by norm_num)) y (z + h • ν) e).trans
    exact (mul_le_mul_of_nonneg_right (hint y hy) (norm_nonneg e)).trans
      (mul_le_of_le_one_right (by positivity) he)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Approach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal-component recovery for interior-to-boundary approach estimates.
The points need not both lie on the boundary. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem chart_hessian_approach_from_remainder {n : ℕ} [Nonempty (Fin n)]
    {u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {V lam α M K D h : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (_ : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : z ∈ closedHalfBall v) (hz' : z' ∈ closedHalfBall v)
    (hh : 0 < h) (hh1 : h ≤ 1) (hdist : ‖z - z'‖ ≤ h)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hrem : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') -
          t • rankOne ℝ v v‖ ≤ M * h ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef)
    (hpos' : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')) w))
    (hA : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        h ^ α := by
  have hdist_s : ‖z - z'‖ ≤ h ^ α :=
    hdist.trans (Real.self_le_rpow_of_le_one hh.le hh1 hα)
  have hbackground := hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := hrem
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hid : (fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v =
      ((fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') - t • rankOne ℝ v v) +
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by
    rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
    abel
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (M + K) * h ^ α := by
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add ht hbackground).trans_eq (by ring))
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hz hz' Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hz) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 <;> first | rfl | ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Constants
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Coverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized IFT charts cover genuine physical neighborhoods, and
their inverse coordinates are Lipschitz there. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LocalExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Local form of the boundary first-order expansion. Only smoothness near
the closed half-ball is needed, and the equation is only used inside it. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

theorem boundary_centered_expansion_local
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ closedHalfBall v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hbound⟩ := boundary_centered_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z hz hzv r hr hr1 x hx hxv
  have hc : IsCompact (closedHalfBall v) := by
    have he : closedHalfBall v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [closedHalfBall, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_near_compact hc hu
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hzv]⟩
  have hxmem : x ∈ closedHalfBall v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hh := hbound v hv A g hg (fun y hy => by
    rw [(hgu y hy).eq_of_nhds]; exact hb y hy) hlo hhi
    (fun y hy => by
      rw [ellipticTrace_congr_germ A (hgu y ⟨hy.1.le, hy.2.le⟩)]
      exact hLu y hy) z hz hzv r hr hr1 x hx hxv
  rwa [(hgu x hxmem).eq_of_nhds, (hgu z hzmem).fderiv_eq (𝕜 := ℝ)] at hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Expansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder estimate transported through an actual local chart.
All constants are uniform in the chart and solution subject to the displayed
first/second derivative and ellipticity bounds. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

theorem boundary_chart_first_order_expansion
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u (F x) - (fderiv ℝ u (F z) (fderiv ℝ F z v)) * inner ℝ v x| ≤
          C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_expansion_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z hz hvz r hr hr1 x hx hxv
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z hz hvz r hr hr1 x hx hxv
  rw [hWD z hzmem] at hh
  exact hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InteriorBall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed-data interior balls at depth h. The radius is proportional to h,
uniformly over a compact set of centers, and follows from the actual C¹
defining function rather than an assumed geometric ball condition. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem exists_uniform_sublevel_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
        closedBall x (κ * h) ⊆ U ∩ {y | r y < 0} := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  have hDr : Continuous (fderiv ℝ r) := (hr.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨D₀, hD₀⟩ := hKδ.exists_bound_of_continuousOn hDr.continuousOn
  let D := max D₀ 0 + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hD₀D : D₀ ≤ D := by dsimp [D] <;> linarith [le_max_left D₀ 0]
  let κ := min 1 (min δ (c / (2 * D)))
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hδ (div_pos hc (by positivity)))
  have hκδ : κ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ ≤ c / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hDκ : D * κ ≤ c / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hκc
    nlinarith
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro x hx h hh hh1 hrx y hy
  have hradius : κ * h ≤ δ := (mul_le_of_le_one_right hκ.le hh1).trans hκδ
  have hyδ : y ∈ closedBall x δ := closedBall_subset_closedBall hradius hy
  have hsubset : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  refine ⟨hδU (hsubset hyδ), ?_⟩
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ closedBall x δ) => hr.differentiable (by norm_num) z)
    (fun z hz => (hD₀ z (hsubset hz)).trans hD₀D) (convex_closedBall x δ)
    (mem_closedBall_self hδ.le) hyδ
  have hxy : ‖y - x‖ ≤ κ * h := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hybound : r y - r x ≤ D * (κ * h) :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hxy hD.le))
  have hprod := mul_le_mul_of_nonneg_right hDκ hh.le
  rw [hrx] at hybound
  change r y < 0
  nlinarith [mul_pos hc hh]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InteriorScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interior Evans--Krylov with constants chosen before the radius.  Scaling
the potential by R⁻² preserves its actual Hessian, while both logarithmic
density bounds improve when 0 < R ≤ 1. -/

open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem log_equation_uniform_interior_scale {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C * (r / R) ^ α := by
  let E := OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.log_equation_interior_holder (n := n)
    hlam hL hL₁ hL₂ hV
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro R hR hR1 ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := OAI.Analysis.PDE.Dirichlet.rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := OAI.Analysis.PDE.Dirichlet.contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ₀ x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (rescalePoint z R x) :=
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_rescalePotential OAI.Analysis.Calculus.Quaternion.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (rescalePoint z R x) :=
    OAI.Analysis.PDE.Dirichlet.second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (rescalePoint z R x) (rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from _root_.dist_eq_norm x y]
    simp only [_root_.dist_eq_norm, rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : rescalePoint z R (x + t • v) =
      rescalePoint z R x + t • (R • v) := by
    simp only [rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans (by nlinarith [mul_nonneg hL₁ (dist_nonneg (x := x) (y := y))]))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      apply le_trans _ h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hsq : R ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hL₂ (sq_nonneg ‖v‖)])
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := _root_.dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    rescalePoint_inverse z x hR.ne', rescalePoint_inverse z y hR.ne'] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InteriorDepth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual interior Hessian oscillation at a fixed fraction of the boundary
depth. Both the interior ball and its Evans--Krylov bound are derived. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceHAddNatOfNat
theorem log_equation_hessian_at_depth {n : ℕ}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 1 r)
    {K U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ κ β C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
      ∀ y ∈ closedBall x (κ * h), y ∈ U ∩ {y | r y < 0} ∧
        ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) x‖ ≤
          C * (dist y x / (κ * h)) ^ β := by
  obtain ⟨κ, hκ, hκ1, hball⟩ := exists_uniform_sublevel_balls hr hK hU hKU hc
  obtain ⟨β, C, hβ, hβ1, hC, hholder⟩ :=
    log_equation_uniform_interior_scale hlam hL hL₁ hL₂ hV
  refine ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ x hx h hh hh1 hrx y hy
  have hkh : 0 < κ * h := mul_pos hκ hh
  have hkh1 : κ * h ≤ 1 := (mul_le_of_le_one_left hh.le hκ1).trans hh1
  have hsubset := hball x hx h hh hh1 hrx
  refine ⟨hsubset hy, ?_⟩
  have hb := hholder (κ * h) hkh hkh1 ψ F x hψ
    (fun z hz => hpos z (hsubset hz)) (fun z hz => heq z (hsubset hz))
    (fun z hz => hell z (hsubset hz)) (fun z hz => hnorm z (hsubset hz))
    (fun z hz w hw => hlog z (hsubset hz) w (hsubset hw))
    (fun z hz => hlog₂ z (hsubset (ball_subset_closedBall hz)))
  by_cases hxy : y = x
  · subst y
    simp [hβ.ne']
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    exact hb (dist y x) hd (mem_closedBall.mp hy) y (by simp only [mem_closedBall, le_refl])
      x (mem_closedBall_self hd.le)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackOscillation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Oscillation of the actual pulled-back Hessian. The lower-order chart
error only uses two derivatives of u and three of the fixed chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_hessian_oscillation_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      V ^ 2 * ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ +
        (3 * V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z' =
      hessianCongruence J (A - B) +
        (hessianCongruence J B - hessianCongruence K B) +
        (chartCurvature u G z - chartCurvature u G z') := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (hessianCongruence J A + chartCurvature u G z) -
      (hessianCongruence K B + chartCurvature u G z') = _
    rw [hessianCongruence_sub]
    abel
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence J B - hessianCongruence K B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hmain : ‖hessianCongruence J (A - B)‖ ≤ V ^ 2 * ‖A - B‖ := by
    apply (hessianCongruence_norm J (A - B)).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [hG1 z hz, norm_nonneg J]) (norm_nonneg _)
  have hn := (norm_add_le (hessianCongruence J (A - B) +
    (hessianCongruence J B - hessianCongruence K B)) (chartCurvature u G z - chartCurvature u G z')).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  dsimp [A, B] at *
  nlinarith

theorem chart_hessian_scaled_oscillation {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (_ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β) :
    ‖fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2) * (‖z - z'‖ / h) ^ β := by
  have hratio : 0 ≤ ‖z - z'‖ / h := div_nonneg (norm_nonneg _) hh.le
  have hratio1 : ‖z - z'‖ / h ≤ 1 := (div_le_one hh).2 hd
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    calc
      ‖z - z'‖ ≤ ‖z - z'‖ / h := le_div_self (norm_nonneg _) hh hh1
      _ ≤ (‖z - z'‖ / h) ^ β := Real.self_le_rpow_of_le_one hratio hratio1 hβ1
  have hb := chart_hessian_oscillation_bound hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have h1 := mul_le_mul_of_nonneg_left hphys (sq_nonneg V)
  have h2 := mul_le_mul_of_nonneg_left hdp (show 0 ≤ 3 * V ^ 3 + V ^ 2 by positivity)
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_RemainderOscillation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interior scaled Hessian oscillation for the chart remainder after the
prescribed smooth background is subtracted. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_remainder_scaled_oscillation {u B : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S)
    {h β C K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hd : ‖z - z'‖ ≤ h)
    (hphys : ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      C * (‖z - z'‖ / h) ^ β)
    (hback : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖) :
    ‖fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z'‖ ≤
      (V ^ 2 * C + 3 * V ^ 3 + V ^ 2 + K) * (‖z - z'‖ / h) ^ β := by
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hbase := chart_hessian_scaled_oscillation hu hG hS hV hu1 hu2 hG1 hG2 hG3
    hz hz' hh hh1 hβ hβ1 hd hphys
  have hdp : ‖z - z'‖ ≤ (‖z - z'‖ / h) ^ β := by
    exact (le_div_self (norm_nonneg _) hh hh1).trans
      (Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hh).2 hd) hβ1)
  have hback' := hback.trans (mul_le_mul_of_nonneg_left hdp hK)
  rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
  have hid :
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z) -
      (fderiv ℝ (gradient (fun y => u (G y))) z' - fderiv ℝ (gradient (fun y => B (G y))) z') =
      (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z') -
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by abel
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hbase hback').trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Interior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interior scaled Hölder control of the actual flattened Dirichlet
remainder, with constants uniform down to the boundary. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem log_equation_chart_interior_oscillation {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) y -
          fderiv ℝ (fderiv ℝ (fun z => ψ (G z) - B (G z))) x‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun z => B (G z)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := V ^ 2 * C' + 3 * V ^ 3 + V ^ 2 + K
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := by dsimp [D] <;> positivity
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C'] <;> ring))
  have hrem : ContDiff ℝ 2 (fun z => ψ (G z) - B (G z)) :=
    ((hψ.of_le (by norm_num)).comp (hG.of_le (by norm_num))).sub
      ((hB.of_le (by norm_num)).comp (hG.of_le (by norm_num)))
  rw [← norm_fderiv_gradient_sub hrem]
  exact chart_remainder_scaled_oscillation (hψ.of_le (by norm_num)) (hB.of_le (by norm_num))
    hG (convex_closedHalfBall ν) hV.le hψ1 hψ2 hG1 hG2 hG3 hyc hxc
    hh hh1 hβ.le hβ1.le hK.le (by linarith) hphys (hback y hyc x hxc)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_PhysicalInterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interior scaled Hölder control of the actual physical Hessian, written
in boundary coordinates, with constants uniform down to the boundary. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem log_equation_chart_physical_interior_oscillation {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (_ : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (_ : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ σ β D : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < D ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      ∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
      ∀ y ∈ closedBall x (σ * inner ℝ ν x / 2),
        ‖fderiv ℝ (gradient ψ) (G y) -
          fderiv ℝ (gradient ψ) (G x)‖ ≤
            D * (‖y - x‖ / inner ℝ ν x) ^ β := by
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, hdepth⟩ :=
    log_equation_hessian_at_depth hr (hS.image hG.continuous) hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hGU x hx) hc hlam hL hL₁ hL₂ hV.le
  let σ := min 1 (κ / (V + 1))
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos hκ (by linarith))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hVσ : V * σ ≤ κ := by
    have ht := (le_div_iff₀ (show 0 < V + 1 by linarith)).mp (min_le_right 1 (κ / (V + 1)))
    change σ * (V + 1) ≤ κ at ht
    nlinarith
  let C' := C * (V / κ) ^ β
  let D := C'
  have hC' : 0 < C' := mul_pos hC (Real.rpow_pos_of_pos (div_pos hV hκ) _)
  have hD : 0 < D := hC'
  refine ⟨σ, β, D, hσ, hσ1, hβ, hβ1, hD, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 x hx hxν y hy
  let h := inner ℝ ν x
  have hh : 0 < h := hxν
  have hhx : h ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ν x).trans_eq (by rw [hν, one_mul]))
  have hh1 : h ≤ 1 := by linarith
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, hxν.le⟩
  have hdist : ‖y - x‖ ≤ σ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hdist_half : ‖y - x‖ ≤ h / 2 := hdist.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hσ1) (by norm_num))
  have hyc : y ∈ closedHalfBall ν := by
    constructor
    · have hn := norm_add_le (y - x) x
      rw [sub_add_cancel] at hn
      linarith
    · have hi := abs_real_inner_le_norm ν (y - x)
      rw [hν, one_mul, inner_sub_right] at hi
      have hl := (abs_le.mp hi).1
      change -‖y - x‖ ≤ inner ℝ ν y - h at hl
      linarith
  have hGdiff : ‖G y - G x‖ ≤ V * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ closedHalfBall ν) => hG.differentiable (by norm_num) z)
      hG1 (convex_closedHalfBall ν) hxc hyc
  have hGball : G y ∈ closedBall (G x) (κ * h) := by
    rw [mem_closedBall, _root_.dist_eq_norm]
    have ht := mul_le_mul_of_nonneg_left hdist hV.le
    have ht' := mul_le_mul_of_nonneg_right hVσ hh.le
    nlinarith
  have hb := (hdepth ψ F hψ hpos heq hell hnorm hlog hlog₂ (G x)
    ⟨x, hxc, rfl⟩ h hh hh1 (hrG x hxc) (G y) hGball).2
  have hfrac : dist (G y) (G x) / (κ * h) ≤ (V / κ) * (‖y - x‖ / h) := by
    rw [_root_.dist_eq_norm]
    calc
      ‖G y - G x‖ / (κ * h) ≤ (V * ‖y - x‖) / (κ * h) :=
        div_le_div_of_nonneg_right hGdiff (mul_pos hκ hh).le
      _ = (V / κ) * (‖y - x‖ / h) := by field_simp
  have hpow := Real.rpow_le_rpow (show 0 ≤ dist (G y) (G x) / (κ * h) by positivity) hfrac hβ.le
  rw [Real.mul_rpow (div_pos hV hκ).le (div_nonneg (norm_nonneg _) hh.le)] at hpow
  have hphys : ‖fderiv ℝ (gradient ψ) (G y) - fderiv ℝ (gradient ψ) (G x)‖ ≤
      C' * (‖y - x‖ / h) ^ β := by
    rw [norm_fderiv_gradient_sub (hψ.of_le (by norm_num))]
    exact hb.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp [C'] <;> ring))
  exact hphys

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HolderGluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A quantitative gluing lemma: a boundary approach estimate together with
scale-invariant interior Hölder control gives ordinary Hölder control,
including pairs whose distance to the boundary tends to zero. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem holder_of_boundary_and_interior_bound
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {f : X → Y} {height : X → ℝ}
    {a b κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight_nonneg : ∀ x ∈ K, 0 ≤ height x)
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ V)
    (hboundary : ∀ x ∈ K, ∀ y ∈ K,
      ‖f x - f y‖ ≤ A * (height x + dist x y) ^ a + C * dist x y ^ a)
    (hinterior : ∀ x ∈ K, ∀ y ∈ K, 0 < height x →
      dist x y ≤ κ * height x / 2 →
      ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) :
    let γ := min a b / 2
    let q := min 1 ((κ / 2) ^ 2)
    let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let γ := min a b / 2
  let q := min 1 ((κ / 2) ^ 2)
  have hγ : 0 < γ := half_pos (lt_min ha hb)
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hqpow : 0 < q ^ γ := Real.rpow_pos_of_pos hq _
  let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hterm : 0 ≤ 2 * V / q ^ γ := by positivity
  have htermA : 0 ≤ A * 2 ^ a := by positivity
  change ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let d := dist x y
  have hd' : 0 < d := hd
  by_cases hsmall : d < q
  · have hd1 : d ≤ 1 := hsmall.le.trans (min_le_left _ _)
    have hdκ : d ≤ (κ / 2) ^ 2 := hsmall.le.trans (min_le_right _ _)
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
    have hs2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd'.le
    have hs1 : Real.sqrt d ≤ 1 := by nlinarith
    have hds : d ≤ Real.sqrt d := by nlinarith
    have hsκ : Real.sqrt d ≤ κ / 2 := by nlinarith
    have hpowa : d ^ (a / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hpowb : d ^ (b / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hsa : (Real.sqrt d) ^ a = d ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    have hsb : (Real.sqrt d) ^ b = d ^ (b / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    by_cases hheight : height x ≤ Real.sqrt d
    · have hbase : height x + d ≤ 2 * Real.sqrt d := by linarith
      have hpow : (height x + d) ^ a ≤ (2 * Real.sqrt d) ^ a := by
        exact Real.rpow_le_rpow (add_nonneg (hheight_nonneg x hx) hd'.le) hbase ha.le
      have hpa : d ^ a ≤ d ^ (a / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 (half_pos ha).le (by linarith)
      have hrough := hboundary x hx y hy
      have ht : ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := by
        calc
          ‖f x - f y‖ ≤ A * (height x + d) ^ a + C * d ^ a := hrough
          _ ≤ A * (2 * Real.sqrt d) ^ a + C * d ^ (a / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow hA) (mul_le_mul_of_nonneg_left hpa hC)
          _ = (A * 2 ^ a + C) * d ^ (a / 2) := by
            rw [Real.mul_rpow (by norm_num) hs.le, hsa]
            ring
      calc
        ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := ht
        _ ≤ (A * 2 ^ a + C) * d ^ γ := mul_le_mul_of_nonneg_left hpowa (by positivity)
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
    · have hh : Real.sqrt d < height x := lt_of_not_ge hheight
      have hhpos : 0 < height x := hs.trans hh
      have hclose : d ≤ κ * height x / 2 := by nlinarith
      have hratio : d / height x ≤ Real.sqrt d := by
        apply (div_le_iff₀ hhpos).2
        nlinarith
      have hpow := Real.rpow_le_rpow (div_pos hd' hhpos).le hratio hb.le
      rw [hsb] at hpow
      calc
        ‖f x - f y‖ ≤ B * (d / height x) ^ b := hinterior x hx y hy hhpos hclose
        _ ≤ B * d ^ (b / 2) := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ B * d ^ γ := mul_le_mul_of_nonneg_left hpowb hB
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
  · have hlarge : q ≤ d := le_of_not_gt hsmall
    have hpow : q ^ γ ≤ d ^ γ := Real.rpow_le_rpow hq.le hlarge hγ.le
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * V := by linarith [hbound x hx, hbound y hy]
      _ = (2 * V / q ^ γ) * q ^ γ := by field_simp
      _ ≤ (2 * V / q ^ γ) * d ^ γ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ D * d ^ γ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
        dsimp [D]
        linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ProjectionGluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary trace, boundary approach, and relative interior Hölder
estimates combine uniformly, with no assumed closed-domain Hölder bound. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem exists_holder_constant_of_boundary_projection
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {height : X → ℝ} {proj : X → X}
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight : ∀ x ∈ K, 0 ≤ height x ∧ height x ≤ 1)
    (hheight_lip : ∀ x ∈ K, ∀ y ∈ K, height y ≤ height x + dist x y)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : X → Y,
      (∀ x ∈ K, ‖f x‖ ≤ V) →
      (∀ x ∈ K, ‖f x - f (proj x)‖ ≤ A * height x ^ a) →
      (∀ x ∈ K, ∀ y ∈ K, ‖f (proj x) - f (proj y)‖ ≤ C * dist x y ^ c) →
      (∀ x ∈ K, ∀ y ∈ K, 0 < height x → dist x y ≤ κ * height x / 2 →
        ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) →
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let a₀ := min a c
  let γ := min a₀ b / 2
  let q := min 1 ((κ / 2) ^ 2)
  let D := (2 * A) * 2 ^ a₀ + C + B + 2 * V / q ^ γ + 1
  have ha₀ : 0 < a₀ := lt_min ha hc
  have hγ : 0 < γ := half_pos (lt_min ha₀ hb)
  have hγ1 : γ < 1 := by
    have ht : min a₀ b ≤ b := min_le_right _ _
    dsimp [γ]
    linarith
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hD : 0 < D := by dsimp [D] <;> positivity
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  apply holder_of_boundary_and_interior_bound ha₀ hb hκ (by positivity) hB hC hV
    (fun x hx => (hheight x hx).1) hbound _ hint
  intro x hx y hy
  have hd : 0 ≤ dist x y := dist_nonneg
  have hd1 := hdiam x hx y hy
  have hp (z : X) (hz : z ∈ K) : height z ^ a ≤ height z ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' (hheight z hz).1 (hheight z hz).2 ha₀.le (min_le_left _ _)
  have hxpow : height x ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight x hx).1 (by linarith) ha₀.le
  have hypow : height y ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight y hy).1 (hheight_lip x hx y hy) ha₀.le
  have hd_pow : dist x y ^ c ≤ dist x y ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' hd hd1 ha₀.le (min_le_right _ _)
  have hleft := (happ x hx).trans (mul_le_mul_of_nonneg_left ((hp x hx).trans hxpow) hA)
  have hright := (happ y hy).trans (mul_le_mul_of_nonneg_left ((hp y hy).trans hypow) hA)
  have hmiddle := (htrace x hx y hy).trans (mul_le_mul_of_nonneg_left hd_pow hC)
  have htri : ‖f x - f y‖ ≤ ‖f x - f (proj x)‖ +
      ‖f (proj x) - f (proj y)‖ + ‖f (proj y) - f y‖ := by
    have he : f x - f y = (f x - f (proj x)) +
        (f (proj x) - f (proj y)) + (f (proj y) - f y) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (f (proj y)) (f y)] at htri
  linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatGluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full closed-half-ball Hölder control from boundary traces, normal
approach, and relative interior estimates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace

theorem exists_flat_boundary_holder_constant
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup Y] {ν : E} (hν : ‖ν‖ = 1)
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : E → Y,
      (∀ x ∈ closedHalfBall ν, ‖f x‖ ≤ V) →
      (∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 → ∀ h : ℝ,
        0 < h → h ≤ 1 / 8 → ‖f (z + h • ν) - f z‖ ≤ A * h ^ a) →
      (∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 →
        inner ℝ ν z = 0 → inner ℝ ν z' = 0 →
        ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ c) →
      (∀ x, ‖x‖ ≤ 1 / 4 → 0 < inner ℝ ν x →
        ∀ y ∈ closedBall x (κ * inner ℝ ν x / 2),
        ‖f y - f x‖ ≤ B * (‖y - x‖ / inner ℝ ν x) ^ b) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y → ‖f x - f y‖ ≤ D * ‖x - y‖ ^ γ := by
  let K := {x : E | ‖x‖ ≤ 1 / 8 ∧ 0 ≤ inner ℝ ν x}
  let height := fun x : E => inner ℝ ν x
  let proj := fun x : E => x - height x • ν
  have hheight (x : E) : |height x| ≤ ‖x‖ := by
    simpa [height, hν] using abs_real_inner_le_norm ν x
  have hproj (x : E) : ‖proj x‖ ≤ ‖x‖ := norm_tangential_part_le ν x hν
  have hproj0 (x : E) : inner ℝ ν (proj x) = 0 := by
    simp [proj, height, inner_sub_right, real_inner_smul_right, hν]
  have hhlip (x y : E) : height y ≤ height x + dist x y := by
    have ht := abs_real_inner_le_norm ν (y - x)
    rw [hν, one_mul, inner_sub_right] at ht
    rw [dist_eq_norm, norm_sub_rev x y]
    dsimp [height]
    linarith [(abs_le.mp ht).2]
  have hplip (x y : E) : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    have he : proj x - proj y = (x - y) - (inner ℝ ν (x - y)) • ν := by
      simp only [proj, height, inner_sub_right, sub_smul]
      abel
    rw [he]
    exact norm_tangential_part_le ν (x - y) hν
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_holder_constant_of_boundary_projection (Y := Y) (K := K)
      (height := height) (proj := proj) ha hb hb1 hc hκ hA hB hC hV
      (fun x hx => ⟨hx.2, (le_abs_self _).trans ((hheight x).trans (by linarith [hx.1]))⟩)
      (fun x _ y _ => hhlip x y)
      (fun x hx y hy => by
        rw [dist_eq_norm]
        exact (norm_sub_le x y).trans (by linarith [hx.1, hy.1]))
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  have hresult := hglue f
    (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => ?_)
    (fun x hx y hy => ?_)
    (fun x hx y hy hh hxy => ?_)
  · intro x y hx hy hxν hyν
    simpa only [dist_eq_norm] using hresult x ⟨hx, hxν⟩ y ⟨hy, hyν⟩
  · by_cases hh : height x = 0
    · have he : proj x = x := by simp [proj, hh]
      rw [he, sub_self, norm_zero]
      positivity
    · have hhpos : 0 < height x := lt_of_le_of_ne hx.2 (Ne.symm hh)
      have hh8 : height x ≤ 1 / 8 := (le_abs_self _).trans ((hheight x).trans hx.1)
      have he : proj x + height x • ν = x := sub_add_cancel _ _
      have ht := happ (proj x) ((hproj x).trans hx.1) (hproj0 x) (height x) hhpos hh8
      rwa [he] at ht
  · have ht := htrace (proj x) (proj y) ((hproj x).trans hx.1)
      ((hproj y).trans hy.1) (hproj0 x) (hproj0 y)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((hplip x y).trans_eq (dist_eq_norm x y).symm) hc.le) hC)
  · rw [norm_sub_rev (f x) (f y)]
    have hyball : y ∈ closedBall x (κ * inner ℝ ν x / 2) := by
      rw [mem_closedBall, dist_comm y x]
      exact hxy
    have ht := hint x (by linarith [hx.1]) hh y hyball
    simpa only [norm_sub_rev y x, dist_eq_norm] using ht

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Density
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The equation extends to the flat boundary by continuity.  Its prescribed
log density has a genuine Lipschitz bound in chart coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem flat_boundary_mem_closure_halfBall {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (openHalfBall v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))

omit [FiniteDimensional ℝ E] in
theorem log_density_chart_lipschitz {f : E → ℝ} {G : E → E} {S : Set E} {V W : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f (G z))
    (hG : ∀ z ∈ S, DifferentiableAt ℝ G z)
    (hne : ∀ z ∈ S, f (G z) ≠ 0)
    (hV : 0 ≤ V) (_ : 0 ≤ W)
    (hdf : ∀ z ∈ S, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V)
    (hdG : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ W)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |Real.log (f (G z)) - Real.log (f (G z'))| ≤ V * W * ‖z - z'‖ := by
  have hd (y) (hy : y ∈ S) := ((hf y hy).hasFDerivAt.log (hne y hy)).comp y (hG y hy).hasFDerivAt
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hd y hy).differentiableAt) _ hS hz' hz
  intro y hy
  rw [(hd y hy).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hm := mul_le_mul (hdf y hy) (hdG y hy) (norm_nonneg _) hV
  simpa only [div_eq_mul_inv, mul_comm (|f (G y)|⁻¹)] using hm

theorem moore_equation_chart_boundary {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hG : Continuous G)
    {v z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (heq : ∀ y ∈ openHalfBall v, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y)) :
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) = f (G z) :=
  (Set.EqOn.closure heq ((OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu).comp hG) (hf.comp hG))
    (flat_boundary_mem_closure_halfBall hv hz hvz)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LogExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary Hölder estimate with the prescribed background explicitly subtracted. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

theorem log_equation_boundary_remainder_expansion {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (u B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (fieldDerivative B T) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative (fun y => u y - B y) T (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fieldDerivative (fun y => u y - B y) T (F x) -
          chartFieldNormal (fun y => u y - B y) T F v z * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_first_order_expansion (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative (fun y => u y - B y) T) :=
    contDiff_fieldDerivative (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) P F
    (fieldDerivative (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (field_remainder_fderiv_bound hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_field_remainder_bound hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_TangentExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! All mixed flat-coordinate Hessian components obey one boundary Hölder
estimate.  The tangent-field and prescribed-data constants are derived by
compactness from the fixed chart, uniformly over the unit tangent ball. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

theorem log_equation_chart_tangent_expansion {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |fderiv ℝ (fun y => u (G y) - B (G y)) x e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e * inner ℝ v x| ≤
            C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_expansion (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z hz hvz r hr hr1 x hx hxv
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hxc : x ∈ closedHalfBall v := by
    refine ⟨?_, hxv⟩
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e x ((hinv x hxc).eq_of_nhds)]
    using hn z hz hvz r hr hr1 x hx hxv

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NonNormalPDE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual nonlinear PDE estimates imply quantitative approach to the
boundary for every non-normal Hessian component in flattened coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem log_equation_nonnormal_boundary_approach {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ openHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      let H := fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) (z + h • ν) -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z
      ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
  obtain ⟨a, ha, ha1, hexp⟩ := log_equation_chart_tangent_expansion (n := n + 1) hlamp hLp
  obtain ⟨A, hA, hexp⟩ := hexp P G B hP hG hB V hV.le
  obtain ⟨σ, b, D, hσ, hσ1, hb, hb1, hD, hint⟩ :=
    log_equation_chart_interior_oscillation hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  let γ := a * b / (1 + b)
  have hγ : 0 < γ := div_pos (mul_pos ha hb) (by linarith)
  have hγ1 : γ < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + b)).2
    have hm := mul_lt_mul_of_pos_right ha1 hb
    nlinarith
  let A' := A * (4 : ℝ) ^ a
  let M := 8 * (8 * A' / σ ^ (1 + a) + D)
  have hA' : 0 < A' := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  have hM : 0 < M := by dsimp [M] <;> positivity
  refine ⟨γ, M, hγ, hγ1, hM, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP hF hF1 hzero z hz hzν h hh hh8
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  have hex := hexp ν hν hinv ψ F hψ3 hψ1 hψ2 hAop hAA hloP hhiP hF hF1 heqg hzero
  have hi := hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2
  have hw : ContDiff ℝ 3 (fun y => ψ (G y) - B (G y)) := (hψ3.comp hG).sub (hB.comp hG)
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hrem := flat_hessian_approach_remainder hw hν (by linarith) hzν
    (fun y hy hyv => sub_eq_zero.mpr (hzero y (by linarith) hyv))
    hh (by linarith) hσ hσ1 hA'.le hD.le ha hb
    (fun e he hνe y hy hyν => by
      have he' := hex e he hνe z (by linarith) hzν (4 * h) (by positivity) (by linarith) y
        (by linarith) hyν
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le] at he'
      exact he'.trans_eq (by dsimp [A'] <;> ring))
    (fun y hy => by
      have hy' : y ∈ closedBall x (σ * inner ℝ ν x / 2) := by simpa only [hheight] using hy
      simpa only [hheight] using hi x hxnorm (by rwa [hheight]) y hy')
  dsimp only
  convert hrem using 1 <;> first | (with_reducible_and_instances rfl) | (dsimp [γ, M] <;> ring)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FullApproach
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual nonlinear PDE estimates imply quantitative approach of the full
physical Hessian to the boundary along flattened normal segments. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem log_equation_full_boundary_approach {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      ‖fderiv ℝ (gradient ψ) (G (z + h • ν)) - fderiv ℝ (gradient ψ) (G z)‖ ≤ M * h ^ γ := by
  obtain ⟨γ, M, hγ, hγ1, hM, hnon⟩ := log_equation_nonnormal_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hG1 hG2 hG3
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) * V * R) /
    (lam / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R] <;> positivity
  have hC : 0 < C := by dsimp [C] <;> positivity
  refine ⟨γ, C, hγ, hγ1, hC, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero z hz hzν h hh hh8
  have hψ2c : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hrem := hnon ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP
    (fun y hy => hF y ⟨hy.1.le, hy.2.le⟩)
    (fun y hy => hF1 y ⟨hy.1.le, hy.2.le⟩) hzero z hz hzν h hh hh8
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, by rw [hheight]; exact hh.le⟩
  have hzc : z ∈ closedHalfBall ν := ⟨by linarith, hzν.ge⟩
  have hxopen : x ∈ openHalfBall ν := ⟨by linarith, by rwa [hheight]⟩
  have hdist : ‖x - z‖ = h := by
    dsimp [x]
    rw [add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  have hpde (y) (hy : y ∈ openHalfBall ν) :
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G y)) = F (G y) := by
    have hyc : y ∈ closedHalfBall ν := ⟨hy.1.le, hy.2.le⟩
    apply heq (G y) ⟨hGU y hyc, ?_⟩
    change r (G y) < 0
    rw [hrG y hyc]
    nlinarith [mul_pos hc hy.2]
  have heqz := moore_equation_chart_boundary hψ2c hFc hG.continuous hν (by linarith) hzν hpde
  have hlogxz : |Real.log (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))| ≤ V ^ 2 * ‖x - z‖ := by
    rw [hpde x hxopen, heqz]
    have ht := log_density_chart_lipschitz (convex_closedHalfBall ν) hF
      (fun y _ => hG.differentiable (by norm_num) y) hFne hV.le hV.le hF1 hG1 hxc hzc
    convert ht using 1 <;> first | rfl | ring
  have hinverses := chart_jacobians_inverse (hP.differentiable (by norm_num) (G x))
    (hG.differentiable (by norm_num) x) (hinv x hxc)
  have hrank : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) x -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z) -
          t • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
    exact ⟨_, hrem⟩
  exact chart_hessian_approach_from_remainder hψ2c (hB.of_le (by norm_num)) hG
    hν hV hlam hγ1.le hM.le hK.le (sq_nonneg V) hxc hzc hh (by linarith) hdist.le
    hψ1 hψ2 hG1 hG2 hG3 (fderiv ℝ P (G x)) (hP1 x hxc)
    hinverses.2 hinverses.1 hrank (hback x hxc z hzc) (hposS x hxc) (hposS z hzc)
    (hloS x hxc) (hloS z hzc) (hAop x hxc) (hAop z hzc) hlogxz

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LocalHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual nonlinear equation implies full boundary C²,α control in a
fixed C³ chart.  No mixed, normal, or log-density estimate is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem log_equation_boundary_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V)
    (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hmixed⟩ := log_equation_chart_mixed_holder (n := n) hlam hL
  obtain ⟨M, hM, hmixed⟩ := hmixed P G B hP hG hB V hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) (isCompact_closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1)
    (convex_closedBall _ _)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (mu / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R] <;> positivity
  have hC : 0 < C := by dsimp [C] <;> positivity
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro v hv hinv hP1 hG1 hG2 hG3 u f hu hf hDu hD2u hpos hA hAA hraw hlo hhi hdf hfne hf1 heq hzero
  have hopen (y) (hy : y ∈ openHalfBall v) : y ∈ closedHalfBall v := ⟨hy.1.le, hy.2.le⟩
  have hm := hmixed v hv hinv u f hu hDu hD2u hA hAA hlo hhi
    (fun y hy => hdf y (hopen y hy)) (fun y hy => hf1 y (hopen y hy)) heq hzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hJ := chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
    (hG.differentiable (by norm_num) z) (hinv z hzc)
  have hlog := log_density_chart_lipschitz (convex_closedHalfBall v) hdf
    (fun y _ => hG.differentiable (by norm_num) y) hfne hV.le hV.le hf1 hG1 hzc hz'c
  have heqpoint (y) (hy : ‖y‖ < 1) (hvy : inner ℝ v y = 0) :
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y) :=
    moore_equation_chart_boundary (hu.of_le (by norm_num)) hf hG.continuous hv hy hvy
      (fun a ha => (heq a ha).eq_of_nhds)
  have hlog' : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ V ^ 2 * ‖z - z'‖ := by
    rw [heqpoint z (by linarith) hvz, heqpoint z' (by linarith) hvz']
    simpa only [pow_two] using hlog
  exact chart_hessian_holder_from_mixed (hu.of_le (by norm_num)) (hB.of_le (by norm_num)) hG
    hv hV hmu hα1.le hM.le hK.le (sq_nonneg V) hz hz' hvz hvz' hDu hD2u hG1 hG2 hG3
    (fderiv ℝ P (G z)) (hP1 z hzc) hJ.2 hJ.1
    (fun y hy hyv => hzero y (by linarith) hyv)
    (fun e he hve => hm e he hve z z' hz hz' hvz hvz')
    (hback z (by simpa using hzc.1) z' (by simpa using hz'c.1))
    (hpos z hzc) (hpos z' hz'c) (hraw z hzc) (hraw z' hz'c) (hA z hzc) (hA z' hz'c) hlog'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ClosedChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual nonlinear equation yields full Hessian Hölder control on a
closed boundary chart, including arbitrary interior and boundary pairs. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem log_equation_closed_chart_holder {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  obtain ⟨a, A, ha, ha1, hA, happ⟩ := log_equation_full_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hP1 hG1 hG2 hG3
  obtain ⟨κ, b, Cint, hκ, hκ1, hb, hb1, hCint, hint⟩ :=
    log_equation_chart_physical_interior_oscillation
      hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  obtain ⟨d, Ctrace, hd, hd1, hCtrace, htrace⟩ :=
    log_equation_boundary_chart_holder hlamp hLp hlam hV P G B hP hG hB
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_flat_boundary_holder_constant
      (Y := OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)
      hν ha hb hb1 hd hκ hA.le hCint.le hCtrace.le hV.le
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  exact hglue (fun x => fderiv ℝ (gradient ψ) (G x)) hψ2
    (happ ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS
      hAop hAA hloP hhiP hF hFne hF1 hzero)
    (htrace ν hν hinv hP1 hG1 hG2 hG3 ψ F (hψ.of_le (by norm_num)) hFc
      hψ1 hψ2 hposS hAop hAA hloS hloP hhiP hF hFne hF1 heqg hzero)
    (hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2)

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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ClosedFixed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full closed-chart Hölder control using only physical operator bounds;
the transformed ellipticity constants are derived from inverse Jacobians. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem log_equation_closed_fixed_chart_holder {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V C0 : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hC0 : 0 < C0)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ C0)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ C0)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ C0)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ C0) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W] <;> positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W] <;> linarith
  have hCW : C0 ≤ W := by dsimp [W] <;> linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W] <;> linarith
  obtain ⟨γ, D, hγ, hγ1, hD, hholder⟩ := log_equation_closed_chart_holder
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hW
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0))
    hrG hinv (fun x hx => (hP1 x hx).trans hCW)
    (fun x hx => (hG1 x hx).trans hCW)
    (fun x hx => (hG2 x hx).trans hCW)
    (fun x hx => (hG3 x hx).trans hCW)
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hF hFne hF1 hzero
  have hupper (z) (hz : z ∈ closedHalfBall ν) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hAop z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ closedHalfBall ν) := pullbackEllipticOperator_bounds_of_inverse
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))
    hC0 hlam.le hV.le
    (chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hloS z hz) (hupper z hz)
  have hAA (z) (hz : z ∈ closedHalfBall ν) :
      ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))‖ ≤ W := by
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hAop z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder ψ F hψ hFc hpos heq hell
    (fun x hx => (hnorm x hx).trans hVW) hlog hlog₂
    (fun x hx => (hψ1 x hx).trans hVW) (fun x hx => (hψ2 x hx).trans hVW) hposS hloS
    (fun x hx => (hAop x hx).trans hVW) hAA (fun x hx w => (hb x hx w).1)
    (fun x hx w => (hb x hx w).2) hF hFne (fun x hx => (hF1 x hx).trans hVW) hzero

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ClosedPhysical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full C²,α control on the closed sublevel set near a regular boundary
point. The chart, its bounds, and all approach estimates are derived. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem closed_hessian_holder_near_regular_level {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hxU : x ∈ U)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ ρ α C : ℝ, 0 < ρ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 u → Continuous f →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ u y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ (gradient u) y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)).PosDef) →
      (∀ y ∈ U, r y ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) w)) →
      (∀ y ∈ U, r y ≤ 0 → DifferentiableAt ℝ f y) →
      (∀ y ∈ U, r y ≤ 0 → f y ≠ 0) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ f y‖ / |f y| ≤ V) →
      (∀ y ∈ U, r y < 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ z ∈ U ∩ {z | r z < 0},
        |Real.log (f y) - Real.log (f z)| ≤ L₁ * dist y z) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f (y + t • v)))) 0) →
      (∀ y ∈ U, r y = 0 → u y = B y) →
      ∀ y ∈ Metric.closedBall x ρ, r y ≤ 0 →
      ∀ y' ∈ Metric.closedBall x ρ, r y' ≤ 0 →
        ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) y'‖ ≤ C * ‖y - y'‖ ^ α := by
  obtain ⟨v, c, C0, G, P, hv, hc, hC0, hG, hP, hG0, hchart⟩ :=
    exists_bounded_normalized_chart hr x hreg hU hxU
  have hC0p : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  have hmem (z) (hz : z ∈ closedHalfBall v) : z ∈ Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) 2 := by
    have hh : ‖z‖ ≤ 2 := by linarith [hz.1]
    simpa using hh
  have hinv (z) (hz : z ∈ closedHalfBall v) := (hchart z (hmem z hz)).2.1
  have hrG (z) (hz : z ∈ closedHalfBall v) : r (G z) = -c * inner ℝ v z := by
    simpa only [hrx, sub_zero] using (hchart z (hmem z hz)).2.2.1
  obtain ⟨α, Cb, hα, hα1, hCb, hholder⟩ := log_equation_closed_fixed_chart_holder
    (hr.of_le (by norm_num)) hB hG hP hv hU
    (fun z hz => (hchart z (hmem z hz)).1)
    hc hlam hLV hL₁ hL₂ hV hC0p hrG hinv
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.2)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.1)
  obtain ⟨ρ, Lp, hρ, hLp, hcover, hLip⟩ := exists_chart_coverage hP hG hG0
    ((hchart 0 (by simp)).2.1)
  refine ⟨ρ, α, Cb * Lp ^ α, hρ, hα, hα1, mul_pos hCb (Real.rpow_pos_of_pos hLp _), ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hlog hlog₂ hzero
  have hactive (z) (hz : z ∈ closedHalfBall v) : G z ∈ U ∧ r (G z) ≤ 0 := by
    have hh := hchart z (hmem z hz)
    refine ⟨hh.1, ?_⟩
    have hl := hh.2.2.1
    rw [hrx, sub_zero] at hl
    rw [hl]
    nlinarith [hz.2]
  have hgz (z) (hz : ‖z‖ ≤ 2) (hvz : inner ℝ v z = 0) : u (G z) = B (G z) := by
    have hh := hchart z (by simpa using hz)
    apply hzero (G z) hh.1
    have hl := hh.2.2.1
    simpa [hrx, hvz] using hl
  have hupper (y) (hy : y ∈ U) (hry : r y ≤ 0) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA y hy hry) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hest := hholder u f hu hf
    (fun y hy => hpos y hy.1 hy.2.le)
    (fun y hy => heq y hy.1 hy.2)
    (fun y hy w => by
      rw [← OAI.Analysis.PDE.Dirichlet.logRealOperator_symbol]
      exact ⟨hlo y hy.1 hy.2.le w, hupper y hy.1 hy.2.le w⟩)
    (fun y hy => by
      simpa only [norm_fderiv_gradient (hu.of_le (by norm_num))] using hD2u y hy.1 hy.2.le)
    hlog hlog₂
    (fun z hz => hDu _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hD2u _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hpos _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hlo _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hA _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hdf _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hfne _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hf1 _ (hactive z hz).1 (hactive z hz).2) hgz
  intro y hy hry y' hy' hry'
  have hcy := hcover y hy
  have hcy' := hcover y' hy'
  have hflat (a) (ha : a ∈ Metric.closedBall x ρ) (hra : r a ≤ 0) : 0 ≤ inner ℝ v (P a) := by
    have hca := hcover a ha
    have hh := (hchart (P a) (by have := hca.2; simpa using (show ‖P a‖ ≤ 2 by linarith))).2.2.1
    rw [hca.1, hrx, sub_zero] at hh
    nlinarith
  have hh := hest (P y) (P y') hcy.2 hcy'.2 (hflat y hy hry) (hflat y' hy' hry')
  rw [hcy.1, hcy'.1] at hh
  calc
    _ ≤ Cb * ‖P y - P y'‖ ^ α := hh
    _ ≤ Cb * (Lp * ‖y - y'‖) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hLip y hy y' hy') hα.le) hCb.le
    _ = (Cb * Lp ^ α) * ‖y - y'‖ ^ α := by rw [Real.mul_rpow hLp.le (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CompactHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform local Hölder estimates on a compact set imply a uniform global
Hölder estimate.  The local radii and exponents may vary with the center,
but not with the member of the bounded family. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

theorem compact_family_holder_of_local
    {X V P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) (F : P → X → V)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ p x, x ∈ K → ‖F p x‖ ≤ M)
    (hlocal : ∀ x ∈ K, ∃ r a C : ℝ,
      0 < r ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r → ∀ z, z ∈ K → dist z x ≤ r →
        ‖F p y - F p z‖ ≤ C * dist y z ^ a) :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K → ‖F p y - F p z‖ ≤ C * dist y z ^ a := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  choose r a C hr ha ha1 hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let α := min (1 / 2 : ℝ) (t.inf' htn a)
  let δ := min (1 : ℝ) (t.inf' htn (fun i => r i / 2))
  let C₀ := t.sup' htn C
  have hα : 0 < α := lt_min (by norm_num) ((Finset.lt_inf'_iff htn).2 (fun i _ => ha i))
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i)))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hterm : 0 ≤ 2 * M / δ ^ α := div_nonneg (by positivity) hδα.le
  refine ⟨α, C₀ + 2 * M / δ ^ α + 1, hα, hα1, by positivity, ?_⟩
  intro p y hy z hz
  have hdist : 0 ≤ dist y z := dist_nonneg
  by_cases hclose : dist y z < δ
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hδi : δ ≤ r i / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    have hzi : dist z (i : X) ≤ r i := by
      have ht' := dist_triangle z y (i : X)
      rw [dist_comm z y] at ht'
      linarith
    have hh := hloc i p y hy (by linarith) z hz hzi
    have hαi : α ≤ a i := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hd1 : dist y z ≤ 1 := hclose.le.trans (min_le_left _ _)
    have hp : dist y z ^ a i ≤ dist y z ^ α := by
      exact Real.rpow_le_rpow_of_exponent_ge' hdist hd1 hα.le hαi
    calc
      ‖F p y - F p z‖ ≤ C i * dist y z ^ a i := hh
      _ ≤ C₀ * dist y z ^ α := mul_le_mul (Finset.le_sup' C hi) hp
        (Real.rpow_nonneg hdist _) hC₀.le
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
  · have hfar : δ ≤ dist y z := le_of_not_gt hclose
    have hp : δ ^ α ≤ dist y z ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
    calc
      ‖F p y - F p z‖ ≤ ‖F p y‖ + ‖F p z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hbound p y hy, hbound p z hz]
      _ = (2 * M / δ ^ α) * δ ^ α := by field_simp
      _ ≤ (2 * M / δ ^ α) * dist y z ^ α := mul_le_mul_of_nonneg_left hp hterm
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InteriorNeighborhood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform pairwise interior Hölder control on a neighborhood, formulated
for the same physical Hessian as the closed-boundary estimate. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem interior_hessian_holder_near_point {n : ℕ}
    {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hΩ : IsOpen Ω)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) (hx : x ∈ Ω)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ ρ a C : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 ψ →
      (∀ y ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)).PosDef) →
      (∀ y ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) = F y) →
      (∀ y ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) v ≤ L * ‖v‖ ^ 2) →
      (∀ y ∈ Ω, ‖fderiv ℝ (gradient ψ) y‖ ≤ V) →
      (∀ y ∈ Ω, ∀ z ∈ Ω, |Real.log (F y) - Real.log (F z)| ≤ L₁ * dist y z) →
      (∀ y ∈ Ω, ∀ v, -L₂ * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ => Real.log (F (y + t • v)))) 0) →
      ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ,
        ‖fderiv ℝ (gradient ψ) y - fderiv ℝ (gradient ψ) z‖ ≤ C * dist y z ^ a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨a, C, ha, ha1, hC, hholder⟩ := OAI.Analysis.PDE.Dirichlet.log_equation_uniform_interior_ball
    hlam hL hL₁ hL₂ hV (half_pos hε)
  refine ⟨ε / 8, a, C, by positivity, ha, ha1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ y hy z hz
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  by_cases hyz : y = z
  · subst z
    simp [Real.zero_rpow ha.ne']
  have hd : 0 < dist y z := dist_pos.mpr hyz
  have hdist : dist y z ≤ ε / 2 := by
    have ht := dist_triangle y x z
    have hy' : dist y x ≤ ε / 8 := hy
    have hz' : dist z x ≤ ε / 8 := hz
    rw [dist_comm x z] at ht
    linarith
  have hsub : closedBall y (ε / 2) ⊆ Ω := by
    intro w hw
    apply hball
    have hw' : dist w y ≤ ε / 2 := hw
    have hy' : dist y x ≤ ε / 8 := hy
    have ht := dist_triangle w y x
    change dist w x < ε
    linarith
  have ht := hholder ψ F y hψ
    (fun w hw => hpos w (hsub hw)) (fun w hw => heq w (hsub hw))
    (fun w hw => hell w (hsub hw))
    (fun w hw => by simpa only [norm_fderiv_gradient hψ2] using hnorm w (hsub hw))
    (fun w hw v hv => hlog w (hsub hw) v (hsub hv))
    (fun w hw => hlog₂ w (hsub (ball_subset_closedBall hw)))
    (dist y z) hd hdist y (by simp [hd.le]) z (by simp [dist_comm])
  rwa [← norm_fderiv_gradient_sub hψ2] at ht

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ClosedCompact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform full Hessian Hölder control on arbitrary compact portions of
the closed domain, for families of actual nonlinear Dirichlet solutions. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem closed_hessian_holder_on_compact_oai {n : ℕ}
    {P : Type*} {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    {U K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKr : ∀ x ∈ K, r x ≤ 0)
    (hreg : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (u f : P → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ)
    (hu : ∀ p, ContDiff ℝ 4 (u p)) (hf : ∀ p, Continuous (f p))
    (hDu : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (u p) y‖ ≤ V)
    (hD2u : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (gradient (u p)) y‖ ≤ V)
    (hpos : ∀ p y, y ∈ U → r y ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)).PosDef)
    (hA : ∀ p y, y ∈ U → r y ≤ 0 →
      ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)‖ ≤ V)
    (hlo : ∀ p y, y ∈ U → r y ≤ 0 → ∀ w,
      lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w))
    (hdf : ∀ p y, y ∈ U → r y ≤ 0 → DifferentiableAt ℝ (f p) y)
    (hfne : ∀ p y, y ∈ U → r y ≤ 0 → f p y ≠ 0)
    (hf1 : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (f p) y‖ / |f p y| ≤ V)
    (heq : ∀ p y, y ∈ U → r y < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) = f p y)
    (hlog : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ z, z ∈ U ∩ {z | r z < 0} →
      |Real.log (f p y) - Real.log (f p z)| ≤ L₁ * dist y z)
    (hlog₂ : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ v,
      -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f p (y + t • v)))) 0)
    (hzero : ∀ p y, y ∈ U → r y = 0 → u p y = B y) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K →
        ‖fderiv ℝ (gradient (u p)) y - fderiv ℝ (gradient (u p)) z‖ ≤
          C * ‖y - z‖ ^ α := by
  have hell (p) (y) (hy : y ∈ U ∩ {z | r z < 0}) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      lam * ‖w‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w ∧
      OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w ≤ V * ‖w‖ ^ 2 := by
    rw [← OAI.Analysis.PDE.Dirichlet.logRealOperator_symbol]
    refine ⟨hlo p y hy.1 hy.2.le w, ?_⟩
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA p y hy.1 hy.2.le) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  obtain ⟨α, C, hα, hα1, hC, hh⟩ := compact_family_holder_of_local hK
    (fun p y => fderiv ℝ (gradient (u p)) y) hV.le
    (fun p y hy => hD2u p y (hKU hy) (hKr y hy)) (by
      intro x hx
      by_cases hrx : r x = 0
      · obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          closed_hessian_holder_near_regular_level hr hB x hrx (hreg x hx hrx)
            hU (hKU hx) hlam hV hLV hL₁ hL₂
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        simpa only [dist_eq_norm] using hh (u p) (f p) (hu p) (hf p)
          (hDu p) (hD2u p) (hpos p) (hA p) (hlo p) (hdf p) (hfne p) (hf1 p)
          (heq p) (hlog p) (hlog₂ p) (hzero p) y hxy (hKr y hy) z hxz (hKr z hz)
      · have hrx' : r x < 0 := lt_of_le_of_ne (hKr x hx) hrx
        obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          interior_hessian_holder_near_point
            (hU.inter (isOpen_lt hr.continuous continuous_const)) x ⟨hKU hx, hrx'⟩
            hlam hLV hL₁ hL₂ hV.le
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        exact hh (u p) (f p) (hu p)
          (fun y hy => hpos p y hy.1 hy.2.le)
          (fun y hy => heq p y hy.1 hy.2)
          (hell p) (fun y hy => hD2u p y hy.1 hy.2.le)
          (hlog p) (hlog₂ p) y hxy z hxz)
  exact ⟨α, C, hα, hα1, hC, fun p y hy z hz => by
    simpa only [dist_eq_norm] using hh p y hy z hz⟩

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact_oai.{u_1} := @OAI.Analysis.PDE.Elliptic.closed_hessian_holder_on_compact_oai.{u_1}
